import Quartic.Base
import Octic.Defs
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic
open ExactArithmetic (zadd_zero zzero_add zadd_neg zmul_comm zmul_zero zzero_mul zmul_one
  zadd_comm zadd_assoc zmul_add zadd_mul zmul_assoc zeq_of_sub zsub_self)

zr_lits 7 8 9 10 11 12 14 15 16 21 24 30 35 36 42 48 56 70 140
zr_lits 18 996 2000 2001 3000 6000 36000000 7408000000000000 10000000000000000

theorem half (n : Nat) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k, h⟩ := ih
    cases h with
    | inl h => exact ⟨k, Or.inr (by rw [h])⟩
    | inr h => exact ⟨k+1, Or.inl (by rw [h]; rfl)⟩
theorem even_mod (k : Nat) : (2 * k) % 2 = 0 := ExactArithmetic.mod_eq_of (q := k) rfl (by decide)
theorem odd_mod (k : Nat) : (2 * k + 1) % 2 = 1 := ExactArithmetic.mod_eq_of (q := k) rfl (by decide)
theorem neg_even (m : Nat) {n : Nat} (h : n % 2 = 0) :
    (Int.negSucc m) ^ n = Int.ofNat ((m+1) ^ n) := by
  show (if n % 2 = 0 then Int.ofNat ((m+1) ^ n) else - Int.ofNat ((m+1) ^ n)) = _
  exact ite_eq_left h
theorem neg_odd (m : Nat) {n : Nat} (h : n % 2 = 1) :
    (Int.negSucc m) ^ n = - Int.ofNat ((m+1) ^ n) := by
  show (if n % 2 = 0 then Int.ofNat ((m+1) ^ n) else - Int.ofNat ((m+1) ^ n)) = _
  exact ite_eq_right (fun e => absurd (h.symm.trans e) (by decide))
theorem pow_z (x : Int) : x ^ 0 = 1 := by
  cases x with
  | ofNat m => rfl
  | negSucc m => rfl
theorem pow_s (x : Int) (n : Nat) : x ^ (n+1) = x ^ n * x := by
  cases x with
  | ofNat m => rfl
  | negSucc m =>
    obtain ⟨k, h⟩ := half n
    cases h with
    | inl h =>
      subst h
      rw [neg_odd m (odd_mod k), neg_even m (even_mod k)]
      show - Int.ofNat ((m+1) ^ (2*k) * (m+1)) = Int.ofNat ((m+1) ^ (2*k)) * -(Int.ofNat (m+1))
      rw [ExactArithmetic.zmul_neg]; rfl
    | inr h =>
      subst h
      rw [neg_even m (show (2*k+1+1) % 2 = 0 from even_mod (k+1)), neg_odd m (odd_mod k)]
      show Int.ofNat ((m+1) ^ (2*k+1) * (m+1)) = - Int.ofNat ((m+1) ^ (2*k+1)) * -(Int.ofNat (m+1))
      rw [ExactArithmetic.zmul_neg, ExactArithmetic.zneg_mul, zneg_neg]; rfl
where zneg_neg (a : Int) : - - a = a := by zr [a]

theorem pow1 (x : Int) : x ^ 1 = x := by rw [pow_s, pow_z, Int.one_mul]
theorem pow2 (x : Int) : x ^ 2 = x * x := by rw [pow_s, pow1]
theorem pow3 (x : Int) : x ^ 3 = x * x * x := by rw [pow_s, pow2]
theorem pow4 (x : Int) : x ^ 4 = x * x * x * x := by rw [pow_s, pow3]
theorem pow5 (x : Int) : x ^ 5 = x * x * x * x * x := by rw [pow_s, pow4]
theorem pow6 (x : Int) : x ^ 6 = x * x * x * x * x * x := by rw [pow_s, pow5]
theorem pow7 (x : Int) : x ^ 7 = x * x * x * x * x * x * x := by rw [pow_s, pow6]
theorem pow8 (x : Int) : x ^ 8 = x * x * x * x * x * x * x * x := by rw [pow_s, pow7]

theorem nn_antisymm {a : Int} (h : 0 ≤ a) (h' : 0 ≤ -a) : a = 0 := by
  obtain ⟨n, rfl⟩ := nn_ex h
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨k, hk⟩ := nn_ex h'
    exact Int.noConfusion (show Int.negSucc n = Int.ofNat k from hk)
theorem no_neg_one : ¬ (0 : Int) ≤ -1 := by
  intro h
  obtain ⟨n, hn⟩ := nn_ex h
  exact Int.noConfusion (show Int.negSucc 0 = Int.ofNat n from hn)

theorem nn_or (a : Int) : 0 ≤ a ∨ ∃ k : Nat, a = Int.negSucc k := by
  cases a with
  | ofNat m => exact Or.inl (nn_nat m)
  | negSucc m => exact Or.inr ⟨m, rfl⟩
theorem negs (k : Nat) : Int.negSucc k = -(Int.ofNat k) - 1 := by
  cases k with
  | zero => rfl
  | succ k => rfl
theorem nn_absurd {a : Int} {P : Prop} (h : 0 ≤ a) (h' : 0 ≤ -1 - a) : P := by
  refine absurd (nn_eq (nn_add h h') ?_) no_neg_one
  zr [a]

theorem nn_split {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have e : b = -a := by
    have : b = (a + b) + -a := by zr [a, b]
    rw [this, h]; exact zzero_add _
  have ea := nn_antisymm ha (by rw [← e]; exact hb)
  exact ⟨ea, by rw [e, ea]; rfl⟩

theorem nn_of_sq {A Y : Int} (hA : 0 ≤ A) (h : 0 ≤ A * A - Y * Y) : 0 ≤ A + Y := by
  cases nn_or (A + Y) with
  | inl h => exact h
  | inr hk =>
    obtain ⟨k, hk⟩ := hk
    rw [negs] at hk
    have hK := nn_nat k
    generalize Int.ofNat k = K at hk hK
    have hY : Y = - A - K - 1 := by
      have : Y = (A + Y) - A := by zr [A, Y]
      rw [this, hk]; zr [A, K]
    subst hY
    refine nn_absurd h (nn_eq (nn_add (nn_mul (nn_mul (nn_nat 2) hA) (nn_add hK (nn_nat 1)))
      (nn_add (nn_mul hK hK) (nn_mul (nn_nat 2) hK))) ?_)
    show 2 * A * (K + 1) + (K * K + 2 * K) = _
    zr [A, K]
theorem eq_zero_of_cancel (c : Nat) {a : Int} (h : Int.ofNat (c+1) * a = 0) : a = 0 :=
  ExactArithmetic.zeq_zero_of_mul (fun e => Nat.noConfusion (Int.ofNat.inj e)) h
theorem sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases ExactArithmetic.zmul_eq_zero h with
  | inl h => exact h
  | inr h => exact h

noncomputable def hv : List Int → Int → Int → Int
  | [], l, _ => l
  | c :: cs, l, a => c + a * hv cs l a

theorem natAbs_ge (c : Int) : 0 ≤ Int.ofNat c.natAbs - c := by
  cases c with
  | ofNat m => exact nn_eq nn_zero (zsub_self _).symm
  | negSucc m =>
    refine nn_eq (nn_add (nn_nat (m+1)) (nn_nat (m+1))) ?_
    show Int.ofNat (m+1) + Int.ofNat (m+1) = Int.ofNat (m+1) - -(Int.ofNat (m+1))
    generalize Int.ofNat (m+1) = x; zr [x]

theorem neg_lead (k : Nat) : ∀ cs : List Int, ∃ N : Nat, ∀ a : Int, 0 ≤ a - Int.ofNat N →
    0 ≤ -1 - hv cs (Int.negSucc k) a
  | [] => ⟨0, fun a _ => by
      show 0 ≤ -1 - Int.negSucc k
      rw [negs]; refine nn_eq (nn_nat k) ?_
      generalize Int.ofNat k = x; zr [x]⟩
  | c :: cs => by
      obtain ⟨N, hN⟩ := neg_lead k cs
      refine ⟨N + c.natAbs + 1, fun a ha => ?_⟩
      have e : Int.ofNat (N + c.natAbs + 1) = Int.ofNat N + Int.ofNat c.natAbs + 1 := rfl
      rw [e] at ha
      have h1 : 0 ≤ a - Int.ofNat N := by
        refine nn_eq (nn_add ha (nn_add (nn_nat c.natAbs) (nn_nat 1))) ?_
        show a - (Int.ofNat N + Int.ofNat c.natAbs + 1) + (Int.ofNat c.natAbs + 1) = a - Int.ofNat N
        generalize Int.ofNat N = n; generalize Int.ofNat c.natAbs = u; zr [a, n, u]
      have h2 := hN a h1
      have h3 : 0 ≤ a := by
        refine nn_eq (nn_add h1 (nn_nat N)) ?_
        generalize Int.ofNat N = n; zr [a, n]
      show 0 ≤ -1 - (c + a * hv cs (Int.negSucc k) a)
      refine nn_eq (nn_add (nn_mul h3 h2) (nn_add ha (nn_add (nn_nat N) (natAbs_ge c)))) ?_
      generalize Int.ofNat N = n; generalize Int.ofNat c.natAbs = u
      generalize hv cs (Int.negSucc k) a = q
      zr [a, n, u, c, q]

theorem lead_nn (cs : List Int) {l : Int} (h : ∀ a : Int, 0 ≤ hv cs l a) : 0 ≤ l := by
  cases nn_or l with
  | inl h => exact h
  | inr hk =>
    obtain ⟨k, rfl⟩ := hk
    obtain ⟨N, hN⟩ := neg_lead k cs
    exact nn_absurd (h (Int.ofNat N)) (hN _ (nn_eq nn_zero (zsub_self _).symm))

theorem lead3_zero {c0 c1 c2 c3 : Int}
    (h : ∀ a : Int, 0 ≤ c3 * (a * a * a) + c2 * (a * a) + c1 * a + c0) : c3 = 0 := by
  refine nn_antisymm (lead_nn [c0, c1, c2] (fun a => nn_eq (h a) ?_))
    (lead_nn [c0, -c1, c2] (fun a => nn_eq (h (-a)) ?_))
  · show _ = c0 + a * (c1 + a * (c2 + a * c3)); zr [a, c0, c1, c2, c3]
  · show _ = c0 + a * (-c1 + a * (c2 + a * -c3)); zr [a, c0, c1, c2, c3]

theorem lead1_zero {c0 c1 : Int} (h : ∀ a : Int, 0 ≤ c1 * a + c0) : c1 = 0 := by
  refine nn_antisymm (lead_nn [c0] (fun a => nn_eq (h a) ?_)) (lead_nn [c0] (fun a => nn_eq (h (-a)) ?_))
  · show _ = c0 + a * c1; zr [a, c0, c1]
  · show _ = c0 + a * -c1; zr [a, c0, c1]

theorem lead6_nn {c0 c1 c2 c3 : Int}
    (h : ∀ a : Int, 0 ≤ c3 * (a*a*a*a*a*a) + c2 * (a*a*a*a) + c1 * (a*a) + c0) : 0 ≤ c3 := by
  refine lead_nn [c0, 0, c1, 0, c2, 0] (fun a => nn_eq (h a) ?_)
  show _ = c0 + a * (0 + a * (c1 + a * (0 + a * (c2 + a * (0 + a * c3)))))
  zr [a, c0, c1, c2, c3]

theorem quad_psd {A B C : Int} (h : ∀ x y : Int, 0 ≤ A * x * x + 2 * B * x * y + C * y * y) :
    0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ A * C - B * B := by
  have hA : 0 ≤ A := nn_eq (h 1 0) (by zr [A, B, C])
  have hC : 0 ≤ C := nn_eq (h 0 1) (by zr [A, B, C])
  refine ⟨hA, hC, ?_⟩
  obtain ⟨n, rfl⟩ := nn_ex hA
  cases n with
  | zero =>

    have hB : 2 * B = 0 := lead1_zero (c0 := C) (fun x => nn_eq (h x 1) (by
      show 0 * x * x + 2 * B * x * 1 + C * 1 * 1 = 2 * B * x + C; zr [x, B, C]))
    have hB : B = 0 := eq_zero_of_cancel 1 hB
    subst hB
    exact nn_eq nn_zero (by show 0 = 0 * C - 0 * 0; zr [C])
  | succ n =>
    refine nn_cancel n (nn_eq (h (-B) (Int.ofNat (n+1))) ?_)
    generalize Int.ofNat (n+1) = a
    zr [a, B, C]

end Octic
