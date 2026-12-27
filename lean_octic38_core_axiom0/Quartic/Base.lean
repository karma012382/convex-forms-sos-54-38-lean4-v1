import ExactArithmetic.Arith
import Quartic.Defs
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (E env ringE zadd_zero zzero_add zadd_neg zmul_comm zmul_zero zzero_mul zmul_one
  zadd_comm zadd_assoc zmul_add zadd_mul zeq_of_sub zsub_self)

class LkZ (ρ : List Int) (x : Int) (i : outParam Nat) : Prop where
  eq : env ρ i = x
instance (priority := high) lkzHead {x : Int} {ρ : List Int} : LkZ (x :: ρ) x 0 := ⟨rfl⟩
instance lkzTail {x y : Int} {i : Nat} {ρ : List Int} [h : LkZ ρ x i] :
    LkZ (y :: ρ) x (i+1) := ⟨h.eq⟩

class RfZ (ρ : List Int) (x : Int) (e : outParam E) : Prop where
  eq : e.ev (env ρ) = x
instance (priority := low) rfzAtom {ρ : List Int} {x : Int} {i : Nat} [h : LkZ ρ x i] :
    RfZ ρ x (.v i) := ⟨h.eq⟩
instance rfzAdd {ρ : List Int} {a b : Int} {A B : E} [ha : RfZ ρ a A] [hb : RfZ ρ b B] :
    RfZ ρ (a + b) (.add A B) := ⟨by show A.ev _ + B.ev _ = a + b; rw [ha.eq, hb.eq]⟩
instance rfzMul {ρ : List Int} {a b : Int} {A B : E} [ha : RfZ ρ a A] [hb : RfZ ρ b B] :
    RfZ ρ (a * b) (.mul A B) := ⟨by show A.ev _ * B.ev _ = a * b; rw [ha.eq, hb.eq]⟩
instance rfzSub {ρ : List Int} {a b : Int} {A B : E} [ha : RfZ ρ a A] [hb : RfZ ρ b B] :
    RfZ ρ (a - b) (.sub A B) := ⟨by show A.ev _ - B.ev _ = a - b; rw [ha.eq, hb.eq]⟩
instance rfzNeg {ρ : List Int} {a : Int} {A : E} [ha : RfZ ρ a A] :
    RfZ ρ (-a) (.neg A) := ⟨by show -A.ev _ = -a; rw [ha.eq]⟩

syntax "zr_lits" num* : command
macro_rules
  | `(zr_lits) => `(section end)
  | `(zr_lits $n $ns*) => `(instance {ρ : List Int} : RfZ ρ $n (.c $n) := ⟨rfl⟩
                            zr_lits $ns*)
zr_lits 0 1 2 3 4 5 6 20 28 29 32 49 118

theorem zr_core (ρ : List Int) {a b : Int} {A B : E} [ra : RfZ ρ a A] [rb : RfZ ρ b B]
    (h : ExactArithmetic.zeroP (E.sub A B).norm = true) : a = b := by
  have := ringE (env ρ) A B h
  rw [ra.eq, rb.eq] at this
  exact this

syntax "zr" "[" term,* "]" : tactic
macro_rules
  | `(tactic| zr [$ts,*]) => `(tactic|
      set_option synthInstance.maxSize 4096 in
      set_option synthInstance.maxHeartbeats 400000 in
      exact zr_core [$ts,*] (by exact rfl))

example (a b c : Int) : (a - b) * (a + b) * c + 2 * (b * b * c) = c * (a * a + b * b) := by
  zr [a, b, c]

theorem npow2 (m : Nat) : m ^ 2 = m * m := by
  show 1 * m * m = m * m
  rw [Nat.one_mul]
theorem npow4 (m : Nat) : m ^ 4 = m * m * (m * m) := by
  show 1 * m * m * m * m = m * m * (m * m)
  rw [Nat.one_mul, ExactArithmetic.nmul_assoc (m * m) m m]

theorem p2 (x : Int) : x ^ 2 = x * x := by
  cases x with
  | ofNat m => show Int.ofNat (m ^ 2) = Int.ofNat (m * m); rw [npow2]
  | negSucc m => show Int.ofNat ((m+1) ^ 2) = Int.ofNat ((m+1) * (m+1)); rw [npow2]
theorem p4 (x : Int) : x ^ 4 = x * x * (x * x) := by
  cases x with
  | ofNat m => show Int.ofNat (m ^ 4) = Int.ofNat (m * m * (m * m)); rw [npow4]
  | negSucc m =>
    show Int.ofNat ((m+1) ^ 4) = Int.ofNat ((m+1) * (m+1) * ((m+1) * (m+1))); rw [npow4]

theorem zsub_zero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]; exact zadd_zero a
theorem nn_nat (n : Nat) : 0 ≤ Int.ofNat n := by
  show Int.NonNeg (Int.ofNat n - 0)
  rw [zsub_zero]; exact Int.NonNeg.mk n
theorem nn_ex {a : Int} (h : 0 ≤ a) : ∃ n : Nat, a = Int.ofNat n := by
  have h' : Int.NonNeg (a - 0) := h
  rw [zsub_zero] at h'
  cases h' with
  | mk n => exact ⟨n, rfl⟩
theorem nn_zero : (0 : Int) ≤ 0 := nn_nat 0
theorem nn_eq {a b : Int} (h : 0 ≤ a) (e : a = b) : 0 ≤ b := by rw [← e]; exact h
theorem nn_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨m, rfl⟩ := nn_ex ha
  obtain ⟨n, rfl⟩ := nn_ex hb
  exact nn_nat (m + n)
theorem nn_mul {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨m, rfl⟩ := nn_ex ha
  obtain ⟨n, rfl⟩ := nn_ex hb
  exact nn_nat (m * n)
theorem nn_sq (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat m => exact nn_nat (m * m)
  | negSucc m => exact nn_nat ((m+1) * (m+1))
theorem nn_cancel (c : Nat) {a : Int} (h : 0 ≤ Int.ofNat (c+1) * a) : 0 ≤ a := by
  cases a with
  | ofNat m => exact nn_nat m
  | negSucc m =>
    obtain ⟨n, hn⟩ := nn_ex h
    have h' : Int.negSucc ((c+1) * m + c) = Int.ofNat n := hn
    exact Int.noConfusion h'
theorem le_of_nn {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have h' : Int.NonNeg (b - a - 0) := h
  rw [zsub_zero] at h'; exact h'
theorem nn_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  show Int.NonNeg (b - a - 0)
  rw [zsub_zero]; exact h
theorem eq_of_two_mul {a b : Int} (h : 2 * a = 2 * b) : a = b :=
  ExactArithmetic.zmul_left_cancel (by decide) h
theorem ge_one {p : Int} (h : 1 ≤ p) : ∃ c : Nat, p = Int.ofNat (c+1) := by
  obtain ⟨c, hc⟩ := nn_ex (nn_of_le h)
  refine ⟨c, ?_⟩
  have : p = (p - 1) + 1 := by zr [p]
  rw [this, hc]; rfl

theorem sum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) : sumF n f = sumF n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f _ + sumF n _ = g _ + sumF n _
    rw [h, ih (fun i => h i.succ)]
theorem sum_zero (n : Nat) : sumF n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show 0 + sumF n (fun _ => 0) = 0; rw [ih]; rfl
theorem sum_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) : sumF n f = 0 := by
  rw [sum_congr h, sum_zero]
theorem sum_add {n : Nat} (f g : Fin n → Int) :
    sumF n (fun i => f i + g i) = sumF n f + sumF n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f _ + g _ + sumF n (fun i => f i.succ + g i.succ) = f _ + sumF n _ + (g _ + sumF n _)
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    exact ExactArithmetic.zadd_add_add_comm _ _ _ _
theorem sum_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    sumF n (fun i => c * f i) = c * sumF n f := by
  induction n with
  | zero => exact (zmul_zero c).symm
  | succ n ih =>
    show c * f _ + sumF n (fun i => c * f i.succ) = c * (f _ + sumF n _)
    rw [ih (fun i => f i.succ), zmul_add]
theorem sum_mul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    sumF n (fun i => f i * c) = sumF n f * c := by
  rw [zmul_comm, ← sum_mul]; exact sum_congr (fun i => zmul_comm _ _)
theorem sum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumF m (fun i => sumF n (fun j => f i j)) = sumF n (fun j => sumF m (fun i => f i j)) := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih =>
    show sumF n (fun j => f _ j) + sumF m (fun i => sumF n (fun j => f i.succ j)) = _
    rw [ih (fun i j => f i.succ j), ← sum_add]; rfl
theorem sum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumF n f := by
  induction n with
  | zero => exact nn_zero
  | succ n ih => exact nn_add (h _) (ih (fun i => h i.succ))
theorem sum_prod {n : Nat} (f g : Fin n → Int) :
    sumF n (fun i => sumF n (fun j => f i * g j)) = sumF n f * sumF n g := by
  rw [← sum_mul_right]; exact sum_congr (fun i => sum_mul (f i) g)
theorem sum_congr2 {n : Nat} {f g : Fin n → Fin n → Int} (h : ∀ i j, f i j = g i j) :
    sumF n (fun i => sumF n (fun j => f i j)) = sumF n (fun i => sumF n (fun j => g i j)) :=
  sum_congr (fun i => sum_congr (h i))
theorem sum_add2 {n : Nat} (f g : Fin n → Fin n → Int) :
    sumF n (fun i => sumF n (fun j => f i j + g i j))
      = sumF n (fun i => sumF n (fun j => f i j)) + sumF n (fun i => sumF n (fun j => g i j)) := by
  rw [← sum_add]; exact sum_congr (fun i => sum_add _ _)
theorem sum_mul2 {n : Nat} (c : Int) (f : Fin n → Fin n → Int) :
    sumF n (fun i => sumF n (fun j => c * f i j)) = c * sumF n (fun i => sumF n (fun j => f i j)) := by
  rw [← sum_mul]; exact sum_congr (fun i => sum_mul _ _)

noncomputable def dl {n : Nat} (i j : Fin n) : Int := if i.val = j.val then 1 else 0

theorem dl_self {n : Nat} (i : Fin n) : dl i i = 1 := ite_eq_left rfl
theorem dl_ne {n : Nat} {i j : Fin n} (h : i.val ≠ j.val) : dl i j = 0 := ite_eq_right h
theorem dl_comm {n : Nat} (i j : Fin n) : dl i j = dl j i := by
  by_cases h : i.val = j.val
  · rw [Fin.eq_of_val_eq h]
  · rw [dl_ne h, dl_ne (fun e => h e.symm)]
theorem dl_succ {n : Nat} (i j : Fin n) : dl i.succ j.succ = dl i j := by
  by_cases h : i.val = j.val
  · rw [Fin.eq_of_val_eq h, dl_self, dl_self]
  · rw [dl_ne h, dl_ne (fun e => h (Nat.succ.inj e))]
theorem dl_zero_succ {n : Nat} (h : 0 < n+1) (j : Fin n) : dl ⟨0, h⟩ j.succ = 0 :=
  dl_ne (fun e => Nat.noConfusion (show 0 = j.val + 1 from e))
theorem dl_succ_zero {n : Nat} (h : 0 < n+1) (j : Fin n) : dl j.succ ⟨0, h⟩ = 0 :=
  dl_ne (fun e => Nat.noConfusion (show j.val + 1 = 0 from e))

theorem sum_dl {n : Nat} (i : Fin n) (f : Fin n → Int) : sumF n (fun k => dl i k * f k) = f i := by
  induction n with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    show dl i ⟨0, _⟩ * f _ + sumF n (fun k => dl i k.succ * f k.succ) = f i
    cases i with
    | mk v hv =>
      cases v with
      | zero =>
        rw [sum_eq_zero (fun k => by rw [dl_zero_succ, zzero_mul]), dl_self, Int.one_mul, zadd_zero]
      | succ v =>
        have hv' := Nat.lt_of_succ_lt_succ hv
        rw [show (⟨v+1, hv⟩ : Fin (n+1)) = Fin.succ ⟨v, hv'⟩ from rfl, dl_succ_zero, zzero_mul,
          zzero_add, sum_congr (fun k => by rw [dl_succ]), ih ⟨v, hv'⟩ (fun k => f k.succ)]

theorem sum_sym {n : Nat} (f : Fin n → Fin n → Int) (hf : ∀ i j, f i j = f j i) :
    sumF n (fun i => sumF n (fun j => f i j))
      = sumF n (fun i => f i i)
        + 2 * sumF n (fun i => sumF n (fun j => if i.val < j.val then f i j else 0)) := by
  have hp : ∀ i j : Fin n, f i j = dl i j * f i j
      + ((if i.val < j.val then f i j else 0) + (if j.val < i.val then f j i else 0)) := by
    intro i j
    by_cases h : i.val = j.val
    · rw [Fin.eq_of_val_eq h, dl_self, ite_eq_right (Nat.lt_irrefl _)]
      generalize f j j = z; zr [z]
    · rw [dl_ne h, zzero_mul, zzero_add]
      by_cases h1 : i.val < j.val
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => Nat.lt_irrefl _ (Nat.lt_trans h1 h2)), zadd_zero]
      · have h2 : j.val < i.val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun e => h e.symm)
        rw [ite_eq_right h1, ite_eq_left h2, zzero_add, hf]
  rw [sum_congr2 hp, sum_add2, sum_add2, sum_congr (fun i => sum_dl i (fun j => f i j)),
    sum_swap (fun i j => if j.val < i.val then f j i else 0)]
  generalize sumF n (fun i => f i i) = x
  generalize sumF n (fun i => sumF n (fun j => if i.val < j.val then f i j else 0)) = y
  zr [x, y]

end Quartic
