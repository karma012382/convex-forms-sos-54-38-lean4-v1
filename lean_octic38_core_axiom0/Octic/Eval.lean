import Octic.Curl
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem sN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumN n f + f n = sumN n g + g n
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
theorem sN_congr' {n : Nat} {f g : Nat → Int} (h : ∀ i, f i = g i) : sumN n f = sumN n g :=
  sN_congr (fun i _ => h i)
theorem sN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sumN n (fun _ => 0) + 0 = 0; rw [ih]; rfl
theorem sN_add (n : Nat) (f g : Nat → Int) : sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumN n (fun i => f i + g i) + (f n + g n) = sumN n f + f n + (sumN n g + g n)
    rw [ih]; exact ExactArithmetic.zadd_add_add_comm _ _ _ _
theorem sN_mul (n : Nat) (c : Int) (f : Nat → Int) : sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => exact (ExactArithmetic.zmul_zero c).symm
  | succ n ih =>
    show sumN n (fun i => c * f i) + c * f n = c * (sumN n f + f n); rw [ih, ExactArithmetic.zmul_add]
theorem sN_mulr (n : Nat) (c : Int) (f : Nat → Int) : sumN n (fun i => f i * c) = sumN n f * c := by
  rw [ExactArithmetic.zmul_comm, ← sN_mul]; exact sN_congr' (fun i => ExactArithmetic.zmul_comm _ _)
theorem sN_shift (n : Nat) (f : Nat → Int) : sumN (n+1) f = f 0 + sumN n (fun i => f (i+1)) := by
  induction n with
  | zero => show 0 + f 0 = f 0 + 0; rw [ExactArithmetic.zzero_add, ExactArithmetic.zadd_zero]
  | succ n ih =>
    show sumN (n+1) f + f (n+1) = f 0 + (sumN n (fun i => f (i+1)) + f (n+1))
    rw [ih, ExactArithmetic.zadd_assoc]
theorem sN_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) = sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero => exact (sN_zero n).symm
  | succ m ih =>
    show sumN m (fun i => sumN n (fun j => f i j)) + sumN n (fun j => f m j) = _
    rw [ih, ← sN_add]; rfl

noncomputable def pv (n : Nat) (c : Nat → Int) (a : Int) : Int := sumN n fun i => c i * a^i

theorem pv_shift (n : Nat) (c : Nat → Int) (a : Int) :
    pv (n+1) c a = c 0 + a * pv n (fun i => c (i+1)) a := by
  show sumN (n+1) (fun i => c i * a^i) = _
  rw [sN_shift, pow_z, ExactArithmetic.zmul_one]
  show _ = c 0 + a * sumN n (fun i => c (i+1) * a^i)
  rw [← sN_mul]
  refine congrArg (c 0 + ·) (sN_congr' (fun i => ?_))
  rw [pow_s]; generalize a^i = p; generalize c (i+1) = q; zr [a, p, q]

theorem pv_neg (k : Nat) : ∀ (n : Nat) (c : Nat → Int), c n = Int.negSucc k →
    ∃ N : Nat, ∀ a : Int, 0 ≤ a - Int.ofNat N → 0 ≤ -1 - pv (n+1) c a
  | 0, c, h => ⟨0, fun a _ => by
      show 0 ≤ -1 - (0 + c 0 * a^0)
      rw [h, pow_z, negs]; refine nn_eq (nn_nat k) ?_
      generalize Int.ofNat k = x; zr [x]⟩
  | n+1, c, h => by
      obtain ⟨N, hN⟩ := pv_neg k n (fun i => c (i+1)) h
      refine ⟨N + (c 0).natAbs + 1, fun a ha => ?_⟩
      have e : Int.ofNat (N + (c 0).natAbs + 1) = Int.ofNat N + Int.ofNat (c 0).natAbs + 1 := rfl
      rw [e] at ha
      have hu := nn_nat (c 0).natAbs
      have hn := nn_nat N
      have hc := natAbs_ge (c 0)
      have h2 := hN a
      rw [pv_shift]
      generalize pv (n+1) (fun i => c (i+1)) a = q at h2 ⊢
      generalize Int.ofNat (c 0).natAbs = u at ha hu hc
      generalize Int.ofNat N = N at ha hn h2
      generalize c 0 = c at hc ⊢
      have h1 : 0 ≤ a - N := nn_eq (nn_add ha (nn_add hu (nn_nat 1))) (by
        show a - (N + u + 1) + (u + 1) = a - N; zr [a, N, u])
      have h3 : 0 ≤ a := nn_eq (nn_add h1 hn) (by zr [a, N])
      refine nn_eq (nn_add (nn_mul h3 (h2 h1)) (nn_add ha (nn_add hn hc))) ?_
      zr [a, N, u, c, q]

theorem pv_zero : ∀ (n : Nat) (c : Nat → Int), (∀ a, pv n c a = 0) → ∀ i, i < n → c i = 0
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n+1, c, h, i, hi => by
    have hz : ∀ N : Nat, (0:Int) ≤ Int.ofNat N - Int.ofNat N := fun N => nn_eq nn_zero (ExactArithmetic.zsub_self _).symm
    have hn : c n = 0 := by
      refine nn_antisymm ?_ ?_
      · cases nn_or (c n) with
        | inl h => exact h
        | inr hk =>
          obtain ⟨k, hk⟩ := hk
          obtain ⟨N, hN⟩ := pv_neg k n c hk
          have := hN _ (hz N); rw [h] at this; exact absurd this (by decide)
      · cases nn_or (-(c n)) with
        | inl h => exact h
        | inr hk =>
          obtain ⟨k, hk⟩ := hk
          obtain ⟨N, hN⟩ := pv_neg k n (fun i => -1 * c i) (by
            show -1 * c n = _; rw [← hk]; generalize c n = x; zr [x])
          have := hN _ (hz N)
          have e : pv (n+1) (fun i => -1 * c i) (Int.ofNat N) = -1 * pv (n+1) c (Int.ofNat N) := by
            show sumN (n+1) (fun i => -1 * c i * (Int.ofNat N)^i) = -1 * sumN (n+1) _
            rw [← sN_mul]; exact sN_congr' (fun i => ExactArithmetic.zmul_assoc _ _ _)
          rw [e, h] at this; exact absurd this (by decide)
    have hl : ∀ a, pv n c a = 0 := fun a => by
      have := h a
      have e : pv (n+1) c a = pv n c a + c n * a^n := rfl
      rw [e, hn, ExactArithmetic.zzero_mul, ExactArithmetic.zadd_zero] at this; exact this
    cases Nat.lt_or_ge i n with
    | inl h' => exact pv_zero n c hl i h'
    | inr h' => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) h']; exact hn

theorem ev_X (N : Nat) (p : Tri) (x y z : Int) :
    ev N p x y z = pv N (fun i => pv N (fun j => pv N (fun k => p i j k) z) y) x := by
  refine sN_congr' (fun i => ?_)
  show _ = sumN N (fun j => sumN N (fun k => p i j k * z^k) * y^j) * x^i
  rw [← sN_mulr]
  refine sN_congr' (fun j => ?_)
  rw [← sN_mulr, ← sN_mulr]
  refine sN_congr' (fun k => ?_)
  generalize p i j k = a; generalize x^i = b; generalize y^j = c; generalize z^k = e
  zr [a, b, c, e]

theorem ev_zero {N : Nat} {p : Tri} (h : ∀ x y z, ev N p x y z = 0) (i j k : Nat)
    (hi : i < N) (hj : j < N) (hk : k < N) : p i j k = 0 := by
  have h1 : ∀ y z, pv N (fun j => pv N (fun k => p i j k) z) y = 0 := fun y z =>
    pv_zero N (fun i => pv N (fun j => pv N (fun k => p i j k) z) y)
      (fun x => by rw [← ev_X]; exact h x y z) i hi
  have h2 : ∀ z, pv N (fun k => p i j k) z = 0 := fun z =>
    pv_zero N (fun j => pv N (fun k => p i j k) z) (fun y => h1 y z) j hj
  exact pv_zero N (fun k => p i j k) h2 k hk

noncomputable def sXY (p : Tri) : Tri := fun i j k => p j i k
noncomputable def sXZ (p : Tri) : Tri := fun i j k => p k j i
theorem ev_sXY (N : Nat) (p : Tri) (x y z : Int) : ev N (sXY p) x y z = ev N p y x z := by
  show sumN N (fun i => sumN N (fun j => sumN N (fun k => p j i k * x^i * y^j * z^k))) = _
  rw [sN_swap]
  refine sN_congr' (fun j => sN_congr' (fun i => sN_congr' (fun k => ?_)))
  generalize p j i k = a; generalize x^i = b; generalize y^j = c; generalize z^k = e
  zr [a, b, c, e]
theorem ev_sXZ (N : Nat) (p : Tri) (x y z : Int) : ev N (sXZ p) x y z = ev N p z y x := by
  show sumN N (fun i => sumN N (fun j => sumN N (fun k => p k j i * x^i * y^j * z^k))) = _
  have h1 : sumN N (fun i => sumN N (fun j => sumN N (fun k => p k j i * x^i * y^j * z^k)))
      = sumN N (fun i => sumN N (fun k => sumN N (fun j => p k j i * x^i * y^j * z^k))) :=
    sN_congr' (fun i => sN_swap N N _)
  rw [h1, sN_swap]
  refine sN_congr' (fun k => ?_)
  rw [sN_swap]
  refine sN_congr' (fun j => sN_congr' (fun i => ?_))
  generalize p k j i = a; generalize x^i = b; generalize y^j = c; generalize z^k = e
  zr [a, b, c, e]

theorem ge_ne {d i j k : Nat} (h : d < i) : i + j + k ≠ d := fun e =>
  Nat.lt_irrefl d (Nat.lt_of_lt_of_le h (by
    rw [← e, Nat.add_assoc]; exact Nat.le_add_right _ _))
theorem Hom_sXY {d : Nat} {p : Tri} (h : Hom d p) : Hom d (sXY p) := fun i j k e =>
  h j i k (fun e' => e (by rw [Nat.add_comm i j]; exact e'))
theorem Hom_sXZ {d : Nat} {p : Tri} (h : Hom d p) : Hom d (sXZ p) := fun i j k e =>
  h k j i (fun e' => e (by rw [Nat.add_comm i j, Nat.add_comm (j+i) k, ← Nat.add_assoc]; exact e'))

theorem pv_zero_fun (n : Nat) (a : Int) {c : Nat → Int} (h : ∀ i, c i = 0) : pv n c a = 0 := by
  show sumN n (fun i => c i * a^i) = 0
  rw [sN_congr' (fun i => by rw [h i, ExactArithmetic.zzero_mul]), sN_zero]

theorem topX {d N : Nat} {p : Tri} (h : Hom d p) (hN : d < N) (y z : Int) :
    pv N (fun j => pv N (fun k => p N j k) z) y = 0 :=
  pv_zero_fun N y (fun _ => pv_zero_fun N z (fun _ => h _ _ _ (ge_ne hN)))

theorem ev_mX {d N : Nat} {p : Tri} (h : Hom d p) (hN : d < N) (x y z : Int) :
    ev (N+1) (mX p) x y z = x * ev (N+1) p x y z := by
  rw [ev_X, ev_X, pv_shift]
  have e0 : pv (N+1) (fun j => pv (N+1) (fun k => mX p 0 j k) z) y = 0 :=
    pv_zero_fun _ _ (fun _ => pv_zero_fun _ _ (fun _ => rfl))
  rw [e0, ExactArithmetic.zzero_add]
  refine congrArg (x * ·) ?_
  show pv N (fun i => pv (N+1) (fun j => pv (N+1) (fun k => p i j k) z) y) x
    = pv N _ x + pv (N+1) (fun j => pv (N+1) (fun k => p N j k) z) y * x^N
  have e1 : pv (N+1) (fun j => pv (N+1) (fun k => p N j k) z) y = 0 :=
    pv_zero_fun _ _ (fun _ => pv_zero_fun _ _ (fun _ => h _ _ _ (ge_ne hN)))
  rw [e1, ExactArithmetic.zzero_mul, ExactArithmetic.zadd_zero]
theorem ev_mY {d N : Nat} {p : Tri} (h : Hom d p) (hN : d < N) (x y z : Int) :
    ev (N+1) (mY p) x y z = y * ev (N+1) p x y z := by
  have e : ev (N+1) (sXY (mY p)) y x z = ev (N+1) (mX (sXY p)) y x z :=
    sN_congr' (fun i => by cases i with | zero => rfl | succ i => rfl)
  rw [← ev_sXY, e, ev_mX (Hom_sXY h) hN, ev_sXY]
theorem ev_mZ {d N : Nat} {p : Tri} (h : Hom d p) (hN : d < N) (x y z : Int) :
    ev (N+1) (mZ p) x y z = z * ev (N+1) p x y z := by
  have e : ev (N+1) (sXZ (mZ p)) z y x = ev (N+1) (mX (sXZ p)) z y x :=
    sN_congr' (fun i => by cases i with | zero => rfl | succ i => rfl)
  rw [← ev_sXZ, e, ev_mX (Hom_sXZ h) hN, ev_sXZ]

theorem ev_add (N : Nat) (p q : Tri) (x y z : Int) :
    ev N (fun i j k => p i j k + q i j k) x y z = ev N p x y z + ev N q x y z := by
  show sumN N (fun i => sumN N (fun j => sumN N (fun k => (p i j k + q i j k) * x^i * y^j * z^k))) = _
  show _ = sumN N _ + sumN N _
  rw [← sN_add]; refine sN_congr' (fun i => ?_)
  rw [← sN_add]; refine sN_congr' (fun j => ?_)
  rw [← sN_add]; refine sN_congr' (fun k => ?_)
  generalize p i j k = a; generalize q i j k = a'; generalize x^i = b; generalize y^j = c; generalize z^k = e
  zr [a, a', b, c, e]
theorem ev_smul (N : Nat) (c : Int) (p : Tri) (x y z : Int) :
    ev N (fun i j k => c * p i j k) x y z = c * ev N p x y z := by
  show sumN N (fun i => sumN N (fun j => sumN N (fun k => c * p i j k * x^i * y^j * z^k))) = c * sumN N _
  rw [← sN_mul]; refine sN_congr' (fun i => ?_)
  rw [← sN_mul]; refine sN_congr' (fun j => ?_)
  rw [← sN_mul]; refine sN_congr' (fun k => ?_)
  generalize p i j k = a; generalize x^i = b; generalize y^j = u; generalize z^k = e
  zr [a, b, c, u, e]
theorem ev_sub (N : Nat) (p q : Tri) (x y z : Int) :
    ev N (tsub p q) x y z = ev N p x y z - ev N q x y z := by
  have e : ev N (tsub p q) x y z = ev N (fun i j k => p i j k + -1 * q i j k) x y z :=
    sN_congr' (fun i => sN_congr' (fun j => sN_congr' (fun k => by
      have : tsub p q i j k = p i j k + -1 * q i j k := by
        show p i j k - q i j k = _; generalize p i j k = a; generalize q i j k = b; zr [a, b]
      rw [this])))
  rw [e, ev_add, ev_smul]
  generalize ev N p x y z = a; generalize ev N q x y z = b; zr [a, b]

noncomputable def dp : Nat → Int → Int
  | 0, _ => 0
  | i+1, a => Int.ofNat (i+1) * a^i

noncomputable def rp : Nat → Int → Int → Int
  | 0, _, _ => 0
  | i+1, a, h => dp i a + rp i a h * a + h * rp i a h
theorem dp_mul (i : Nat) (a : Int) : dp i a * a = Int.ofNat i * a^i := by
  cases i with
  | zero => show 0 * a = 0 * a^0; rw [ExactArithmetic.zzero_mul, ExactArithmetic.zzero_mul]
  | succ i => show Int.ofNat (i+1) * a^i * a = _; rw [pow_s, ExactArithmetic.zmul_assoc]
theorem pow_taylor (a h : Int) : ∀ i, (a + h)^i = a^i + h * dp i a + h * h * rp i a h
  | 0 => by rw [pow_z, pow_z]; show 1 = 1 + h * 0 + h * h * 0; zr [h]
  | i+1 => by
    rw [pow_s, pow_taylor a h i, pow_s]
    show _ = a^i * a + h * (Int.ofNat (i+1) * a^i) + h * h * (dp i a + rp i a h * a + h * rp i a h)
    have := dp_mul i a
    rw [cast_s]
    have e : (Int.ofNat i + 1) * a^i = dp i a * a + a^i := by rw [this]; generalize Int.ofNat i = n; generalize a^i = p; zr [n, p]
    rw [e]
    generalize a^i = p; generalize dp i a = q; generalize rp i a h = r
    zr [a, h, p, q, r]

theorem pv_taylor (n : Nat) (c : Nat → Int) (a h : Int) :
    pv n c (a + h) = pv n c a + h * sumN n (fun i => c i * dp i a) + h * h * sumN n (fun i => c i * rp i a h) := by
  show sumN n (fun i => c i * (a+h)^i) = sumN n (fun i => c i * a^i) + _ + _
  rw [← sN_mul, ← sN_mul, ← sN_add, ← sN_add]
  refine sN_congr' (fun i => ?_)
  rw [pow_taylor]
  generalize a^i = p; generalize dp i a = q; generalize rp i a h = r; generalize c i = c
  zr [h, p, q, r, c]
theorem pv_dp (n : Nat) (c : Nat → Int) (a : Int) (hn : c n = 0) :
    sumN n (fun i => c i * dp i a) = pv n (fun i => Int.ofNat (i+1) * c (i+1)) a := by
  have e : sumN n (fun i => c i * dp i a) = sumN (n+1) (fun i => c i * dp i a) := by
    show _ = _ + c n * dp n a; rw [hn, ExactArithmetic.zzero_mul, ExactArithmetic.zadd_zero]
  rw [e, sN_shift]
  show c 0 * 0 + _ = _
  rw [ExactArithmetic.zmul_zero, ExactArithmetic.zzero_add]
  refine sN_congr' (fun i => ?_)
  show c (i+1) * (Int.ofNat (i+1) * a^i) = Int.ofNat (i+1) * c (i+1) * a^i
  rw [← ExactArithmetic.zmul_assoc, ExactArithmetic.zmul_comm (c (i+1))]

theorem dX_value {d N : Nat} {p : Tri} (hp : Hom d p) (hN : d < N) (x y z : Int) :
    ∃ R : Int → Int, ∀ h, ev N p (x + h) y z = ev N p x y z + h * ev N (dX p) x y z + h * h * R h := by
  let c : Nat → Int := fun i => pv N (fun j => pv N (fun k => p i j k) z) y
  refine ⟨fun h => sumN N (fun i => c i * rp i x h), fun h => ?_⟩
  have hd : ev N (dX p) x y z = sumN N (fun i => c i * dp i x) := by
    rw [pv_dp N c x (topX hp hN y z), ev_X]
    refine sN_congr' (fun i => congrArg (· * x^i) ?_)
    show sumN N (fun j => sumN N (fun k => Int.ofNat (i+1) * p (i+1) j k * z^k) * y^j)
      = Int.ofNat (i+1) * sumN N (fun j => sumN N (fun k => p (i+1) j k * z^k) * y^j)
    rw [← sN_mul]; refine sN_congr' (fun j => ?_)
    rw [← ExactArithmetic.zmul_assoc, ← sN_mul]
    refine congrArg (· * y^j) (sN_congr' (fun k => ExactArithmetic.zmul_assoc _ _ _))
  rw [hd, ev_X, ev_X]; exact pv_taylor N c x h
theorem dY_value {d N : Nat} {p : Tri} (hp : Hom d p) (hN : d < N) (x y z : Int) :
    ∃ R : Int → Int, ∀ h, ev N p x (y + h) z = ev N p x y z + h * ev N (dY p) x y z + h * h * R h := by
  obtain ⟨R, hR⟩ := dX_value (Hom_sXY hp) hN y x z
  refine ⟨R, fun h => ?_⟩
  have := hR h
  rw [ev_sXY, ev_sXY] at this
  have e : ev N (dX (sXY p)) y x z = ev N (dY p) x y z := ev_sXY N (dY p) y x z
  rw [e] at this; exact this
theorem dZ_value {d N : Nat} {p : Tri} (hp : Hom d p) (hN : d < N) (x y z : Int) :
    ∃ R : Int → Int, ∀ h, ev N p x y (z + h) = ev N p x y z + h * ev N (dZ p) x y z + h * h * R h := by
  obtain ⟨R, hR⟩ := dX_value (Hom_sXZ hp) hN z y x
  refine ⟨R, fun h => ?_⟩
  have := hR h
  rw [ev_sXZ, ev_sXZ] at this
  have e : ev N (dX (sXZ p)) z y x = ev N (dZ p) x y z := ev_sXZ N (dZ p) z y x
  rw [e] at this; exact this

theorem Hom_dX {d : Nat} {p : Tri} (h : Hom (d+1) p) : Hom d (dX p) := fun i j k e => by
  show Int.ofNat (i+1) * p (i+1) j k = 0
  rw [h _ _ _ (fun e' => e (by
    rw [Nat.succ_add, Nat.succ_add] at e'; exact Nat.succ.inj e')), ExactArithmetic.zmul_zero]
theorem Hom_dY {d : Nat} {p : Tri} (h : Hom (d+1) p) : Hom d (dY p) := fun i j k e => by
  show Int.ofNat (j+1) * p i (j+1) k = 0
  rw [h _ _ _ (fun e' => e (by
    rw [Nat.add_succ, Nat.succ_add] at e'; exact Nat.succ.inj e')), ExactArithmetic.zmul_zero]
theorem Hom_dZ {d : Nat} {p : Tri} (h : Hom (d+1) p) : Hom d (dZ p) := fun i j k e => by
  show Int.ofNat (k+1) * p i j (k+1) = 0
  rw [h _ _ _ (fun e' => e (Nat.succ.inj e')), ExactArithmetic.zmul_zero]
theorem Hom_tneg_tsub {d : Nat} {p q : Tri} (hp : Hom d p) (hq : Hom d q) : Hom d (tneg (tsub p q)) :=
  fun i j k e => by show -(p i j k - q i j k) = 0; rw [hp _ _ _ e, hq _ _ _ e]; rfl

theorem curl_value (d : Nat) (g : Vec3) (hg : Hom3 (d+1) g)
    (h0 : ∀ x y z, x * ev (d+4) g.c1 x y z + y * ev (d+4) g.c2 x y z + z * ev (d+4) g.c3 x y z = 0)
    (x y z : Int) :
    y * ev (d+4) (vneg (curl g)).c3 x y z - z * ev (d+4) (vneg (curl g)).c2 x y z
        = Int.ofNat (d+2) * ev (d+4) g.c1 x y z ∧
    z * ev (d+4) (vneg (curl g)).c1 x y z - x * ev (d+4) (vneg (curl g)).c3 x y z
        = Int.ofNat (d+2) * ev (d+4) g.c2 x y z ∧
    x * ev (d+4) (vneg (curl g)).c2 x y z - y * ev (d+4) (vneg (curl g)).c1 x y z
        = Int.ofNat (d+2) * ev (d+4) g.c3 x y z := by
  obtain ⟨h1, h2, h3⟩ := hg
  have l1 : d+1 < d+3 := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have l0 : d < d+3 := Nat.lt_trans (Nat.lt_succ_self d) l1

  have hz : ∀ x y z, ev (d+4) (xdot g) x y z = 0 := fun x y z => by
    show ev (d+4) (fun i j k => (mX g.c1 i j k + mY g.c2 i j k) + mZ g.c3 i j k) x y z = 0
    rw [ev_add (d+4) (fun i j k => mX g.c1 i j k + mY g.c2 i j k), ev_add,
      ev_mX h1 l1, ev_mY h2 l1, ev_mZ h3 l1]
    exact h0 x y z
  have hc : ∀ i j k, xdot g i j k = 0 := fun i j k => by
    by_cases e : i + j + k = d + 2
    · have hi : i ≤ d+2 := by rw [← e, Nat.add_assoc]; exact Nat.le_add_right _ _
      have hj : j ≤ d+2 := by rw [← e, Nat.add_comm i j, Nat.add_assoc]; exact Nat.le_add_right _ _
      have hk : k ≤ d+2 := by rw [← e]; exact Nat.le_add_left _ _
      have up : ∀ {n}, n ≤ d+2 → n < d+4 := fun h => Nat.lt_succ_of_lt (Nat.lt_succ_of_le h)
      exact ev_zero hz i j k (up hi) (up hj) (up hk)
    · have a1 : mX g.c1 i j k = 0 := by
        cases i with
        | zero => rfl
        | succ i => exact h1 i j k (fun e' => e (by rw [Nat.succ_add, Nat.succ_add, e']))
      have a2 : mY g.c2 i j k = 0 := by
        cases j with
        | zero => rfl
        | succ j => exact h2 i j k (fun e' => e (by rw [Nat.add_succ, Nat.succ_add, e']))
      have a3 : mZ g.c3 i j k = 0 := by
        cases k with
        | zero => rfl
        | succ k => exact h3 i j k (fun e' => e (by rw [Nat.add_succ, e']))
      show mX g.c1 i j k + mY g.c2 i j k + mZ g.c3 i j k = 0
      rw [a1, a2, a3]; rfl
  have key := curl_all (d+1) g ⟨h1, h2, h3⟩ hc
  have hFirst : Hom d (vneg (curl g)).c1 := Hom_tneg_tsub (Hom_dY h3) (Hom_dZ h2)
  have k2 : Hom d (vneg (curl g)).c2 := Hom_tneg_tsub (Hom_dZ h1) (Hom_dX h3)
  have k3 : Hom d (vneg (curl g)).c3 := Hom_tneg_tsub (Hom_dX h2) (Hom_dY h1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← ev_mY k3 l0, ← ev_mZ k2 l0, ← ev_sub, ← ev_smul]
    exact sN_congr' (fun i => sN_congr' (fun j => sN_congr' (fun k => by
      rw [show tsub (mY (vneg (curl g)).c3) (mZ (vneg (curl g)).c2) i j k = _ from (key i j k).1])))
  · rw [← ev_mZ hFirst l0, ← ev_mX k3 l0, ← ev_sub, ← ev_smul]
    exact sN_congr' (fun i => sN_congr' (fun j => sN_congr' (fun k => by
      rw [show tsub (mZ (vneg (curl g)).c1) (mX (vneg (curl g)).c3) i j k = _ from (key i j k).2.1])))
  · rw [← ev_mX k2 l0, ← ev_mY hFirst l0, ← ev_sub, ← ev_smul]
    exact sN_congr' (fun i => sN_congr' (fun j => sN_congr' (fun k => by
      rw [show tsub (mX (vneg (curl g)).c2) (mY (vneg (curl g)).c1) i j k = _ from (key i j k).2.2])))

end Octic
