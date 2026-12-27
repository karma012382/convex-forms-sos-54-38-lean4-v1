import Octic.Binary
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem amgm {X Y Z : Int} (hX : 0 ≤ X) (hZ : 0 ≤ Z) (h : 0 ≤ 4 * (X * Z) - Y * Y) :
    0 ≤ X + Y + Z := by
  refine nn_eq (nn_of_sq (Y := Y) (nn_add hX hZ) (nn_eq (nn_add h (nn_sq (X - Z))) ?_)) ?_
  · zr [X, Y, Z]
  · zr [X, Y, Z]

theorem indef_gen {p r : Nat} (hpr : 12 ≤ p * r) {m0 m1 m2 f0 f1 f2 : Int}
    (hm0 : 0 ≤ m0) (hm2 : 0 ≤ m2) (hf0 : 0 ≤ f0) (hf2 : 0 ≤ f2)
    (hm : 0 ≤ 3 * m0 * m2 - Int.ofNat p * (m1 * m1))
    (hf : 0 ≤ 16 * f0 * f2 - Int.ofNat r * (f1 * f1)) :
    0 ≤ m0 * f0 + m1 * f1 + m2 * f2 := by
  refine nn_eq (amgm (nn_mul hm0 hf0) (nn_mul hm2 hf2) (Y := m1 * f1) (nn_cancel 11 ?_)) rfl
  obtain ⟨k, hk⟩ := Nat.le.dest hpr
  have hpr' : Int.ofNat p * Int.ofNat r = 12 + Int.ofNat k := congrArg Int.ofNat hk.symm
  have hp := nn_nat p
  have hr := nn_nat r

  refine nn_eq (nn_add (nn_add (nn_mul hm (nn_mul (nn_nat 16) (nn_mul hf0 hf2)))
    (nn_mul (nn_mul hp (nn_sq m1)) hf)) (nn_mul (nn_nat k) (nn_sq (m1 * f1)))) ?_
  have e : (3 * m0 * m2 - Int.ofNat p * (m1 * m1)) * (Int.ofNat 16 * (f0 * f2))
      + Int.ofNat p * (m1 * m1) * (16 * f0 * f2 - Int.ofNat r * (f1 * f1))
      = 48 * (m0 * m2 * (f0 * f2)) - (Int.ofNat p * Int.ofNat r) * (m1 * m1 * (f1 * f1)) := by
    show (3 * m0 * m2 - Int.ofNat p * (m1 * m1)) * (16 * (f0 * f2)) + _ = _
    generalize Int.ofNat p = P; generalize Int.ofNat r = R
    zr [m0, m1, m2, f0, f1, f2, P, R]
  rw [e, hpr']
  show _ = 12 * (4 * (m0 * f0 * (m2 * f2)) - m1 * f1 * (m1 * f1))
  generalize Int.ofNat k = K
  zr [m0, m1, m2, f0, f1, f2, K]

theorem indef_core : ∀ m0 m1 m2 f0 f1 f2 : Int, 0 ≤ m0 → 0 ≤ m2 → 0 ≤ f0 → 0 ≤ f2 →
    2 * m1^2 ≤ 3 * m0 * m2 → 7 * f1^2 ≤ 16 * f0 * f2 → 0 ≤ m0 * f0 + m1 * f1 + m2 * f2 := by
  intro m0 m1 m2 f0 f1 f2 h0 h2 g0 g2 hm hf
  rw [pow2] at hm hf
  exact indef_gen (p := 2) (r := 7) (by decide) h0 h2 g0 g2 (nn_of_le hm) (nn_of_le hf)

theorem indef_mid : ∀ m0 m1 m2 f0 f1 f2 : Int, 0 ≤ m0 → 0 ≤ m2 → 0 ≤ f0 → 0 ≤ f2 →
    2 * m1^2 ≤ 3 * m0 * m2 → 7 * f1^2 ≤ 16 * f0 * f2 →
    7 * (m1 * f1)^2 ≤ 6 * (4 * m0 * m2 * f0 * f2) := by
  intro m0 m1 m2 f0 f1 f2 h0 h2 g0 g2 hm hf
  rw [pow2] at hm hf ⊢
  refine le_of_nn (nn_cancel 1 (nn_eq (nn_add (nn_mul (nn_of_le hm) (nn_mul (nn_nat 16) (nn_mul g0 g2)))
    (nn_mul (nn_mul (nn_nat 2) (nn_sq m1)) (nn_of_le hf))) ?_))
  show (3 * m0 * m2 - 2 * (m1 * m1)) * (16 * (f0 * f2)) + 2 * (m1 * m1) * (16 * f0 * f2 - 7 * (f1 * f1))
    = 2 * (6 * (4 * m0 * m2 * f0 * f2) - 7 * (m1 * f1 * (m1 * f1)))
  zr [m0, m1, m2, f0, f1, f2]

theorem dual_indef {m : Nat → Int} (hG : Dual m) (h0 : G m 0 1 0 = 0) :
    m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 ∧ 0 ≤ m 0 ∧ 0 ≤ m 2 ∧ 2 * (m 1)^2 ≤ 3 * m 0 * m 2 := by
  have h4 : m 4 = 0 := by
    rw [← h0, G_eq]; zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  have key : ∀ a b : Int, 0 ≤ (m 0 * (a*a) + 4 * m 1 * (a*b) + 6 * m 2 * (b*b)) * (a*a)
      + 4 * m 3 * (a*b*b*b) := fun a b => by
    refine nn_eq (hG a b 0) ?_
    rw [G_eq, h4]; zr [m 0, m 1, m 2, m 3, m 5, m 6, m 7, m 8, a, b]
  have h3 : m 3 = 0 := by
    have : 4 * m 3 = 0 := lead3_zero (c2 := 6 * m 2) (c1 := 4 * m 1) (c0 := m 0) (fun b =>
      nn_eq (key 1 b) (by zr [m 0, m 1, m 2, m 3, b]))
    exact eq_zero_of_cancel 3 this
  have h5 : m 5 = 0 := by
    have : 4 * m 5 = 0 := lead3_zero (c2 := 6 * m 6) (c1 := 4 * m 7) (c0 := m 8) (fun b => by
      refine nn_eq (hG 0 b 1) ?_
      rw [G_eq, h4]; zr [m 0, m 1, m 2, m 3, m 5, m 6, m 7, m 8, b])
    exact eq_zero_of_cancel 3 this
  have hq : ∀ x y : Int, 0 ≤ m 0 * x * x + 2 * (2 * m 1) * x * y + 6 * m 2 * y * y := fun x y => by
    cases nn_or (m 0 * x * x + 2 * (2 * m 1) * x * y + 6 * m 2 * y * y) with
    | inl h => exact h
    | inr hk =>
      obtain ⟨k, hk⟩ := hk

      have hkey := key x y
      rw [h3] at hkey
      have hneg : 0 ≤ -(x * x) := by
        have hK := nn_nat k
        have e : Int.negSucc k = -(Int.ofNat k) - 1 := negs k
        rw [e] at hk
        generalize Int.ofNat k = K at hk hK
        refine nn_eq (nn_add hkey (nn_mul hK (nn_sq x))) ?_
        have e2 : (m 0 * (x*x) + 4 * m 1 * (x*y) + 6 * m 2 * (y*y)) = - K - 1 := by
          rw [← hk]; zr [m 0, m 1, m 2, x, y]
        rw [e2]; zr [K, x, y]
      have hx : x = 0 := sq_zero (nn_antisymm (nn_sq x) hneg)
      subst hx
      have h2 : 0 ≤ 6 * m 2 := by
        refine lead_nn [m 0, 4 * m 1] (fun b => nn_eq (key 1 b) ?_)
        rw [h3]; show _ = m 0 + b * (4 * m 1 + b * (6 * m 2)); zr [m 0, m 1, m 2, b]
      exact nn_eq (nn_mul h2 (nn_sq y)) (by zr [m 0, m 1, m 2, y])
  obtain ⟨p0, p2, pd⟩ := quad_psd hq
  refine ⟨h3, h4, h5, p0, nn_cancel 5 (nn_eq p2 rfl), le_of_nn (nn_cancel 1 (nn_eq pd ?_))⟩
  rw [pow2]
  show _ = 2 * (3 * m 0 * m 2 - 2 * (m 1 * m 1))
  zr [m 0, m 1, m 2]

theorem case_indef {m f : Nat → Int} (hG : Dual m) (hf : Cvx f) (h0 : G m 0 1 0 = 0) : 0 ≤ L m f := by
  obtain ⟨h3, h4, h5, p0, p2, pd⟩ := dual_indef hG h0
  obtain ⟨_, _, _, q0, q2, qd⟩ := dual_indef (Dual_rev hG) (by rw [G_rev]; exact h0)
  obtain ⟨f0, f2, fd⟩ := cvx_end hf
  obtain ⟨g0, g2, gd⟩ := cvx_end' hf
  refine nn_eq (nn_add (indef_core _ _ _ _ _ _ p0 p2 f0 f2 pd fd)
    (indef_core _ _ _ _ _ _ q0 q2 g0 g2 qd gd)) ?_
  rw [L_eq, h3, h4, h5]
  show m 0 * f 0 + m 1 * f 1 + m 2 * f 2 + (m 8 * f 8 + m 7 * f 7 + m 6 * f 6) = _
  generalize m 0 * f 0 = a0; generalize m 1 * f 1 = a1; generalize m 2 * f 2 = a2
  generalize m 6 * f 6 = a6; generalize m 7 * f 7 = a7; generalize m 8 * f 8 = a8
  zr [a0, a1, a2, a6, a7, a8, f 3, f 4, f 5]

theorem indef_needs_convex :
    0 ≤ (2001 : Int) ∧ 0 ≤ (3000 : Int) ∧ 0 ≤ (4 : Int) ∧ 0 ≤ (9 : Int) ∧
    2 * (3000 : Int)^2 ≤ 3 * 2001 * 3000 ∧ ¬ (7 * (-12 : Int)^2 ≤ 16 * 4 * 9) ∧
    (2001 : Int) * 4 + 3000 * (-12) + 3000 * 9 = -996 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

noncomputable def fnc : Nat → Int := nth [4, -12, 9]

noncomputable def mnc : Nat → Int := nth [2001, 3000, 3000, 0, 0, 0, 0, 0, 10000000000000000]

theorem fnc_value (s t : Int) : oct fnc s t = s^6 * (2 * s - 3 * t)^2 := by
  rw [oct_eq, pow6, pow2]
  show 4 * _ + -12 * _ * _ + 9 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ * _ + 0 * _ = _
  zr [s, t]
theorem fnc_nonneg (s t : Int) : 0 ≤ oct fnc s t := by
  rw [fnc_value, pow6, pow2]
  exact nn_mul (nn_eq (nn_sq (s*s*s)) (by zr [s])) (nn_sq _)
theorem fnc_not_cvx : ¬ Cvx fnc := fun h =>
  absurd (cvx_end h).2.2 (show ¬ (7 * (-12 : Int)^2 ≤ 16 * 4 * 9) by decide)

theorem mnc_dual : Dual mnc := fun a b c => by
  rw [G_eq]
  refine nn_eq (nn_add (nn_add (nn_add
    (nn_mul (nn_nat 2000) (nn_mul (nn_sq a) (nn_sq (a + 3 * b))))
    (nn_sq (a*a + 6000 * (a*c) - 36000000 * (c*c))))
    (nn_mul (nn_nat 36000000) (nn_mul (nn_sq c) (nn_sq (a + 6000 * c)))))
    (nn_mul (nn_nat 7408000000000000) (nn_sq (c*c)))) ?_
  show 2000 * _ + _ + 36000000 * _ + 7408000000000000 * _ =
    2001 * _ + 3000 * _ + 3000 * _ + 0 * _ + 0 * _ + 0 * _ + 0 * _ + 0 * _ + 10000000000000000 * _
  zr [a, b, c]
theorem mnc_zero : G mnc 0 1 0 = 0 := by rw [G_eq]; rfl
theorem mnc_value : L mnc fnc = -996 := by rw [L_eq]; rfl

theorem fnc_separated : (∀ s t, 0 ≤ oct fnc s t) ∧ ¬ Cvx fnc ∧ Dual mnc ∧ G mnc 0 1 0 = 0 ∧
    L mnc fnc = -996 := ⟨fnc_nonneg, fnc_not_cvx, mnc_dual, mnc_zero, mnc_value⟩

theorem L_add (m f g : Nat → Int) : L m (fun j => f j + g j) = L m f + L m g := by
  rw [L_eq, L_eq, L_eq]
  show m 0 * (f 0 + g 0) + m 1 * (f 1 + g 1) + m 2 * (f 2 + g 2) + m 3 * (f 3 + g 3) + m 4 * (f 4 + g 4)
    + m 5 * (f 5 + g 5) + m 6 * (f 6 + g 6) + m 7 * (f 7 + g 7) + m 8 * (f 8 + g 8) = _
  zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8,
    g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8]
theorem L_congr (m : Nat → Int) {f g : Nat → Int} (h : ∀ j, j < 9 → f j = g j) : L m f = L m g := by
  rw [L_eq, L_eq, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]

noncomputable def sum4 : List (Int × Int × Int) → Nat → Int
  | [], _ => 0
  | (a, b, c) :: l, j => q4 a b c j + sum4 l j
theorem sum4_nn {m : Nat → Int} (hG : Dual m) : ∀ l, 0 ≤ L m (sum4 l)
  | [] => nn_eq nn_zero (by
      rw [L_eq]
      show 0 = m 0 * 0 + m 1 * 0 + m 2 * 0 + m 3 * 0 + m 4 * 0 + m 5 * 0 + m 6 * 0 + m 7 * 0 + m 8 * 0
      zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8])
  | (a, b, c) :: l => by
      show 0 ≤ L m (fun j => q4 a b c j + sum4 l j)
      rw [L_add]; exact nn_add (hG a b c) (sum4_nn hG l)

theorem fnc_not_sum4 (N : Nat) (l : List (Int × Int × Int)) :
    ¬ ∀ j, j < 9 → Int.ofNat (N+1) * fnc j = sum4 l j := by
  intro h
  have h1 : 0 ≤ L mnc (fun j => Int.ofNat (N+1) * fnc j) := by rw [L_congr mnc h]; exact sum4_nn mnc_dual l
  have h2 : 0 ≤ Int.ofNat (N+1) * (-996) := by
    refine nn_eq h1 ?_
    rw [← mnc_value, L_eq, L_eq]
    generalize Int.ofNat (N+1) = K
    zr [K, mnc 0, mnc 1, mnc 2, mnc 3, mnc 4, mnc 5, mnc 6, mnc 7, mnc 8, fnc 0, fnc 1, fnc 2, fnc 3,
      fnc 4, fnc 5, fnc 6, fnc 7, fnc 8]
  exact absurd (nn_cancel N h2) (by decide)

theorem best_const (p q : Nat) (hq : 0 < q) :
    (∀ m0 m1 m2 f0 f1 f2 : Int, 0 ≤ m0 → 0 ≤ m2 → 0 ≤ f0 → 0 ≤ f2 → 2 * m1^2 ≤ 3 * m0 * m2 →
      Int.ofNat p * f1^2 ≤ Int.ofNat q * (16 * f0 * f2) → 0 ≤ m0 * f0 + m1 * f1 + m2 * f2) ↔ 6 * q ≤ p := by
  constructor
  · intro h
    cases Nat.lt_or_ge p (6 * q) with
    | inr h' => exact h'
    | inl hlt =>
      obtain ⟨d, hd⟩ := Nat.le.dest hlt
      have hd' : Int.ofNat p + 1 + Int.ofNat d = 6 * Int.ofNat q := congrArg Int.ofNat hd
      have hp := nn_nat p; have hQ := nn_nat q; have hD := nn_nat d
      generalize Int.ofNat p = P at h hd' hp
      generalize Int.ofNat q = Q at h hd' hQ
      generalize Int.ofNat d = D at hd' hD
      have hP : P = 6 * Q - 1 - D := by rw [← hd']; zr [P, D]

      have := h 2 3 3 (3 * (3 * Q)) (-(4 * (3 * Q) + 1)) (2 * (3 * Q)) (nn_nat 2) (nn_nat 3)
        (nn_mul (nn_nat 3) (nn_mul (nn_nat 3) hQ)) (nn_mul (nn_nat 2) (nn_mul (nn_nat 3) hQ))
        (by decide) (by
          rw [pow2]
          refine le_of_nn (nn_eq (nn_add (nn_add (nn_mul (nn_nat 18) hQ) (nn_nat 1))
            (nn_mul hD (nn_sq (4 * (3 * Q) + 1)))) ?_)
          rw [hP]; show 18 * Q + 1 + _ = _; zr [Q, D])
      exact absurd (nn_eq this (b := -3) (by zr [Q])) (by decide)
  · intro hpq m0 m1 m2 f0 f1 f2 h0 h2 g0 g2 hm hf
    rw [pow2] at hm hf
    obtain ⟨d, hd⟩ := Nat.le.dest hpq
    obtain ⟨r, hr⟩ := Nat.le.dest hq
    refine indef_gen (p := 2) (r := 6) (by decide) h0 h2 g0 g2 (nn_of_le hm) (nn_cancel r ?_)
    have eq : Int.ofNat (r+1) = Int.ofNat q := by rw [← hr, Nat.add_comm r 1]
    have ep : Int.ofNat p = 6 * Int.ofNat q + Int.ofNat d := congrArg Int.ofNat hd.symm
    rw [eq]
    refine nn_eq (nn_add (nn_of_le hf) (nn_mul (nn_nat d) (nn_sq f1))) ?_
    rw [ep]
    show _ = Int.ofNat q * (16 * f0 * f2 - 6 * (f1 * f1))
    generalize Int.ofNat q = Q; generalize Int.ofNat d = D
    zr [Q, D, f0, f1, f2]

end Octic
