import Octic.Binary
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

zr_lits 13 19 23 63 68 80 112 125 145 155 209 252 256 257 350 360 378 448 514 625 700 724 1024 1120 1175 1260 1450 1512 1792 1890 2100 2750 3150 5040 5670 6300 6334 6561 6562 10080 13124 13608 16800 17496 18900 20160 20412 21420 28350 50400 100800 131584 462722 498992 6546052 11022050 350647200 630000000

theorem twelve_lines (s t : Int) : 21420 * (s^2 + t^2)^4 =
    6334 * (1 * s + 0 * t)^8
    + 6334 * (0 * s + 1 * t)^8
    + 724 * (1 * s + 1 * t)^8
    + 724 * (1 * s + (-1) * t)^8
    + 1 * (2 * s + 1 * t)^8
    + 1 * (2 * s + (-1) * t)^8
    + 1 * (1 * s + 2 * t)^8
    + 1 * (1 * s + (-2) * t)^8
    + 1 * (3 * s + 1 * t)^8
    + 1 * (3 * s + (-1) * t)^8
    + 1 * (1 * s + 3 * t)^8
    + 1 * (1 * s + (-3) * t)^8 := by
  rw [pow2, pow2, pow4, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8]
  zr [s, t]

theorem twelve_lines_scaled (s t : Int) : 630000000 * (s^2 + t^2)^4 =
    350647200 * (1 * s + 0 * t)^8
    + 350647200 * (0 * s + 1 * t)^8
    + 11022050 * (1 * s + 1 * t)^8
    + 11022050 * (1 * s + (-1) * t)^8
    + 498992 * (2 * s + 1 * t)^8
    + 498992 * (2 * s + (-1) * t)^8
    + 498992 * (1 * s + 2 * t)^8
    + 498992 * (1 * s + (-2) * t)^8
    + 63 * (3 * s + 1 * t)^8
    + 63 * (3 * s + (-1) * t)^8
    + 63 * (1 * s + 3 * t)^8
    + 63 * (1 * s + (-3) * t)^8 := by
  rw [pow2, pow2, pow4, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8, pow8]
  zr [s, t]

theorem line_coef (a b : Int) : ppow [a*a, 2*(a*b), b*b] 4 =
    [a^8, 8*(a^7*b), 28*(a^6*b^2), 56*(a^5*b^3), 70*(a^4*b^4), 56*(a^3*b^5), 28*(a^2*b^6), 8*(a*b^7), b^8] := by
  rw [q4_list, pow2, pow2, pow3, pow3, pow4, pow4, pow5, pow5, pow6, pow6, pow7, pow7, pow8, pow8]
  refine cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ rfl))))))))
    <;> zr [a, b]

theorem line_value (a b s t : Int) : oct (q4 (a*a) (2*(a*b)) (b*b)) s t = (a*s + b*t)^8 := by
  rw [q4_value, pow2, pow2, pow4, pow8]; zr [a, b, s, t]

noncomputable def Lline (m : Nat → Int) (a b : Int) : Int := G m (a*a) (2*(a*b)) (b*b)

theorem G101 (m : Nat → Int) : G m 1 0 1 = m 0 * 1 + m 1 * 0 + m 2 * 4 + m 3 * 0 + m 4 * 6 + m 5 * 0 + m 6 * 4 + m 7 * 0 + m 8 * 1 := G_eq m 1 0 1
theorem lv1_0 (m : Nat → Int) : Lline m 1 0 =
    m 0 * 1 + m 1 * 0 + m 2 * 0 + m 3 * 0 + m 4 * 0 + m 5 * 0 + m 6 * 0 + m 7 * 0 + m 8 * 0 := G_eq m _ _ _
theorem lv0_1 (m : Nat → Int) : Lline m 0 1 =
    m 0 * 0 + m 1 * 0 + m 2 * 0 + m 3 * 0 + m 4 * 0 + m 5 * 0 + m 6 * 0 + m 7 * 0 + m 8 * 1 := G_eq m _ _ _
theorem lv1_1 (m : Nat → Int) : Lline m 1 1 =
    m 0 * 1 + m 1 * 8 + m 2 * 28 + m 3 * 56 + m 4 * 70 + m 5 * 56 + m 6 * 28 + m 7 * 8 + m 8 * 1 := G_eq m _ _ _
theorem lv1m1 (m : Nat → Int) : Lline m 1 (-1) =
    m 0 * 1 + m 1 * (-8) + m 2 * 28 + m 3 * (-56) + m 4 * 70 + m 5 * (-56) + m 6 * 28 + m 7 * (-8) + m 8 * 1 := G_eq m _ _ _
theorem lv2_1 (m : Nat → Int) : Lline m 2 1 =
    m 0 * 256 + m 1 * 1024 + m 2 * 1792 + m 3 * 1792 + m 4 * 1120 + m 5 * 448 + m 6 * 112 + m 7 * 16 + m 8 * 1 := G_eq m _ _ _
theorem lv2m1 (m : Nat → Int) : Lline m 2 (-1) =
    m 0 * 256 + m 1 * (-1024) + m 2 * 1792 + m 3 * (-1792) + m 4 * 1120 + m 5 * (-448) + m 6 * 112 + m 7 * (-16) + m 8 * 1 := G_eq m _ _ _
theorem lv1_2 (m : Nat → Int) : Lline m 1 2 =
    m 0 * 1 + m 1 * 16 + m 2 * 112 + m 3 * 448 + m 4 * 1120 + m 5 * 1792 + m 6 * 1792 + m 7 * 1024 + m 8 * 256 := G_eq m _ _ _
theorem lv1m2 (m : Nat → Int) : Lline m 1 (-2) =
    m 0 * 1 + m 1 * (-16) + m 2 * 112 + m 3 * (-448) + m 4 * 1120 + m 5 * (-1792) + m 6 * 1792 + m 7 * (-1024) + m 8 * 256 := G_eq m _ _ _
theorem lv3_1 (m : Nat → Int) : Lline m 3 1 =
    m 0 * 6561 + m 1 * 17496 + m 2 * 20412 + m 3 * 13608 + m 4 * 5670 + m 5 * 1512 + m 6 * 252 + m 7 * 24 + m 8 * 1 := G_eq m _ _ _
theorem lv3m1 (m : Nat → Int) : Lline m 3 (-1) =
    m 0 * 6561 + m 1 * (-17496) + m 2 * 20412 + m 3 * (-13608) + m 4 * 5670 + m 5 * (-1512) + m 6 * 252 + m 7 * (-24) + m 8 * 1 := G_eq m _ _ _
theorem lv1_3 (m : Nat → Int) : Lline m 1 3 =
    m 0 * 1 + m 1 * 24 + m 2 * 252 + m 3 * 1512 + m 4 * 5670 + m 5 * 13608 + m 6 * 20412 + m 7 * 17496 + m 8 * 6561 := G_eq m _ _ _
theorem lv1m3 (m : Nat → Int) : Lline m 1 (-3) =
    m 0 * 1 + m 1 * (-24) + m 2 * 252 + m 3 * (-1512) + m 4 * 5670 + m 5 * (-13608) + m 6 * 20412 + m 7 * (-17496) + m 8 * 6561 := G_eq m _ _ _

theorem L_twelve (m : Nat → Int) : 21420 * G m 1 0 1 =
    6334 * Lline m 1 0
    + 6334 * Lline m 0 1
    + 724 * Lline m 1 1
    + 724 * Lline m 1 (-1)
    + 1 * Lline m 2 1
    + 1 * Lline m 2 (-1)
    + 1 * Lline m 1 2
    + 1 * Lline m 1 (-2)
    + 1 * Lline m 3 1
    + 1 * Lline m 3 (-1)
    + 1 * Lline m 1 3
    + 1 * Lline m 1 (-3) := by
  rw [G101, lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2, lv3_1, lv3m1, lv1_3, lv1m3]
  zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]

theorem orbit_min {D w0 w1 w2 w3 : Int}
    (h : ∀ s t : Int, D * (s^2 + t^2)^4 = w0 * (s^8 + t^8) + w1 * ((s + t)^8 + (s - t)^8)
      + w2 * ((2*s + t)^8 + (2*s - t)^8 + (s + 2*t)^8 + (s - 2*t)^8)
      + w3 * ((3*s + t)^8 + (3*s - t)^8 + (s + 3*t)^8 + (s - 3*t)^8)) :
    D = 1260 * w2 + 20160 * w3 := by
  have h1 := h 1 0; have h2 := h 1 1; have h3 := h 2 1
  replace h1 : D * 1 = w0 * 1 + w1 * 2 + w2 * 514 + w3 * 13124 := h1
  replace h2 : D * 16 = w0 * 2 + w1 * 256 + w2 * 13124 + w3 * 131584 := h2
  replace h3 : D * 625 = w0 * 257 + w1 * 6562 + w2 * 462722 + w3 * 6546052 := h3
  refine ExactArithmetic.zmul_left_cancel (a := 32) (by decide) ?_
  have e : 32 * D = D * 625 - 24 * (D * 16) - 209 * (D * 1) := by zr [D]
  rw [e, h1, h2, h3]; zr [w0, w1, w2, w3]
theorem orbit_min' {D : Int} {w0 w1 w2 w3 : Nat}
    (h : ∀ s t : Int, D * (s^2 + t^2)^4 = Int.ofNat (w0+1) * (s^8 + t^8) + Int.ofNat (w1+1) * ((s + t)^8 + (s - t)^8)
      + Int.ofNat (w2+1) * ((2*s + t)^8 + (2*s - t)^8 + (s + 2*t)^8 + (s - 2*t)^8)
      + Int.ofNat (w3+1) * ((3*s + t)^8 + (3*s - t)^8 + (s + 3*t)^8 + (s - 3*t)^8)) : 21420 ≤ D := by
  refine le_of_nn (nn_eq (nn_add (nn_mul (nn_nat 1260) (nn_nat w2)) (nn_mul (nn_nat 20160) (nn_nat w3))) ?_)
  rw [orbit_min h]
  show 1260 * Int.ofNat w2 + 20160 * Int.ofNat w3 = 1260 * (Int.ofNat w2 + 1) + 20160 * (Int.ofNat w3 + 1) - 21420
  generalize Int.ofNat w2 = x; generalize Int.ofNat w3 = y; zr [x, y]

noncomputable def lineMat : List (List Int) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [1, 8, 28, 56, 70, 56, 28, 8, 1],
   [1, -8, 28, -56, 70, -56, 28, -8, 1],
   [256, 1024, 1792, 1792, 1120, 448, 112, 16, 1],
   [256, -1024, 1792, -1792, 1120, -448, 112, -16, 1],
   [1, 16, 112, 448, 1120, 1792, 1792, 1024, 256],
   [1, -16, 112, -448, 1120, -1792, 1792, -1024, 256],
   [6561, 17496, 20412, 13608, 5670, 1512, 252, 24, 1]]
theorem lineMat_rows : lineMat = [ppow [1, 0] 8, ppow [0, 1] 8, ppow [1, 1] 8, ppow [1, -1] 8, ppow [2, 1] 8, ppow [2, -1] 8, ppow [1, 2] 8, ppow [1, -2] 8, ppow [3, 1] 8] := rfl

theorem exp_first (D : Nat → Int) :
    sumN 9 (fun j => (-1)^j * nth [1, 0, 0, 0, 0, 0, 0, 0, 0] j * D j) = D 0 := by
  show 0 + 1 * 1 * D 0 + -1 * 0 * D 1 + 1 * 0 * D 2 + -1 * 0 * D 3 + 1 * 0 * D 4 + -1 * 0 * D 5
    + 1 * 0 * D 6 + -1 * 0 * D 7 + 1 * 0 * D 8 = _
  zr [D 0, D 1, D 2, D 3, D 4, D 5, D 6, D 7, D 8]

theorem exp_last (D : Nat → Int) :
    sumN 8 (fun j => (-1)^j * nth [0, 0, 0, 0, 0, 0, 0, 1] j * D j) = -D 7 := by
  show 0 + 1 * 0 * D 0 + -1 * 0 * D 1 + 1 * 0 * D 2 + -1 * 0 * D 3 + 1 * 0 * D 4 + -1 * 0 * D 5
    + 1 * 0 * D 6 + -1 * 1 * D 7 = _
  zr [D 0, D 1, D 2, D 3, D 4, D 5, D 6, D 7]
noncomputable def mat7 : List (List Int) :=
  [[8, 28, 56, 70, 56, 28, 8],
   [-8, 28, -56, 70, -56, 28, -8],
   [1024, 1792, 1792, 1120, 448, 112, 16],
   [-1024, 1792, -1792, 1120, -448, 112, -16],
   [16, 112, 448, 1120, 1792, 1792, 1024],
   [-16, 112, -448, 1120, -1792, 1792, -1024],
   [17496, 20412, 13608, 5670, 1512, 252, 24]]
set_option maxHeartbeats 4000000 in
theorem mat7_det : det 7 mat7 = -431675021249740800000 := by decide +kernel
theorem lineMat_det : det 9 lineMat = 431675021249740800000 := by
  have e1 : det 9 lineMat = det 8 (mapDrop 0 [[0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 8, 28, 56, 70, 56, 28, 8, 1], [1, -8, 28, -56, 70, -56, 28, -8, 1], [256, 1024, 1792, 1792, 1120, 448, 112, 16, 1], [256, -1024, 1792, -1792, 1120, -448, 112, -16, 1], [1, 16, 112, 448, 1120, 1792, 1792, 1024, 256], [1, -16, 112, -448, 1120, -1792, 1792, -1024, 256], [6561, 17496, 20412, 13608, 5670, 1512, 252, 24, 1]]) :=
    exp_first (fun j => det 8 (mapDrop j [[0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 8, 28, 56, 70, 56, 28, 8, 1], [1, -8, 28, -56, 70, -56, 28, -8, 1], [256, 1024, 1792, 1792, 1120, 448, 112, 16, 1], [256, -1024, 1792, -1792, 1120, -448, 112, -16, 1], [1, 16, 112, 448, 1120, 1792, 1792, 1024, 256], [1, -16, 112, -448, 1120, -1792, 1792, -1024, 256], [6561, 17496, 20412, 13608, 5670, 1512, 252, 24, 1]]))
  have e2 : det 8 (mapDrop 0 [[0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 8, 28, 56, 70, 56, 28, 8, 1], [1, -8, 28, -56, 70, -56, 28, -8, 1], [256, 1024, 1792, 1792, 1120, 448, 112, 16, 1], [256, -1024, 1792, -1792, 1120, -448, 112, -16, 1], [1, 16, 112, 448, 1120, 1792, 1792, 1024, 256], [1, -16, 112, -448, 1120, -1792, 1792, -1024, 256], [6561, 17496, 20412, 13608, 5670, 1512, 252, 24, 1]]) = -det 7 (mapDrop 7 [[8, 28, 56, 70, 56, 28, 8, 1], [-8, 28, -56, 70, -56, 28, -8, 1], [1024, 1792, 1792, 1120, 448, 112, 16, 1], [-1024, 1792, -1792, 1120, -448, 112, -16, 1], [16, 112, 448, 1120, 1792, 1792, 1024, 256], [-16, 112, -448, 1120, -1792, 1792, -1024, 256], [17496, 20412, 13608, 5670, 1512, 252, 24, 1]]) :=
    exp_last (fun j => det 7 (mapDrop j [[8, 28, 56, 70, 56, 28, 8, 1], [-8, 28, -56, 70, -56, 28, -8, 1], [1024, 1792, 1792, 1120, 448, 112, 16, 1], [-1024, 1792, -1792, 1120, -448, 112, -16, 1], [16, 112, 448, 1120, 1792, 1792, 1024, 256], [-16, 112, -448, 1120, -1792, 1792, -1024, 256], [17496, 20412, 13608, 5670, 1512, 252, 24, 1]]))
  have e3 : mapDrop 7 [[8, 28, 56, 70, 56, 28, 8, 1], [-8, 28, -56, 70, -56, 28, -8, 1], [1024, 1792, 1792, 1120, 448, 112, 16, 1], [-1024, 1792, -1792, 1120, -448, 112, -16, 1], [16, 112, 448, 1120, 1792, 1792, 1024, 256], [-16, 112, -448, 1120, -1792, 1792, -1024, 256], [17496, 20412, 13608, 5670, 1512, 252, 24, 1]] = mat7 := rfl
  rw [e1, e2, e3, mat7_det]; rfl

theorem lineMat_det_ne : det 9 lineMat ≠ 0 := by rw [lineMat_det]; decide

theorem moments (m : Nat → Int) :
    1 * m 0 = 1 * Lline m 1 0 ∧
    50400 * m 1 = (-18900) * Lline m 1 0 + 2100 * Lline m 0 1 + 700 * Lline m 1 1 + 350 * Lline m 1 (-1) + (-70) * Lline m 2 1 + (-14) * Lline m 2 (-1) + (-7) * Lline m 1 2 + (-5) * Lline m 1 (-2) + 6 * Lline m 3 1 ∧
    10080 * m 2 = (-1890) * Lline m 1 0 + (-360) * Lline m 0 1 + (-80) * Lline m 1 1 + (-80) * Lline m 1 (-1) + 4 * Lline m 2 1 + 4 * Lline m 2 (-1) + 1 * Lline m 1 2 + 1 * Lline m 1 (-2) ∧
    100800 * m 3 = 28350 * Lline m 1 0 + (-3150) * Lline m 0 1 + (-1450) * Lline m 1 1 + (-125) * Lline m 1 (-1) + 145 * Lline m 2 1 + (-19) * Lline m 2 (-1) + 13 * Lline m 1 2 + 5 * Lline m 1 (-2) + (-9) * Lline m 3 1 ∧
    5040 * m 4 = 378 * Lline m 1 0 + 378 * Lline m 0 1 + 68 * Lline m 1 1 + 68 * Lline m 1 (-1) + (-1) * Lline m 2 1 + (-1) * Lline m 2 (-1) + (-1) * Lline m 1 2 + (-1) * Lline m 1 (-2) ∧
    100800 * m 5 = (-28350) * Lline m 1 0 + 3150 * Lline m 0 1 + 2750 * Lline m 1 1 + (-1175) * Lline m 1 (-1) + (-155) * Lline m 2 1 + 29 * Lline m 2 (-1) + (-23) * Lline m 1 2 + 5 * Lline m 1 (-2) + 9 * Lline m 3 1 ∧
    10080 * m 6 = (-360) * Lline m 1 0 + (-1890) * Lline m 0 1 + (-80) * Lline m 1 1 + (-80) * Lline m 1 (-1) + 1 * Lline m 2 1 + 1 * Lline m 2 (-1) + 4 * Lline m 1 2 + 4 * Lline m 1 (-2) ∧
    16800 * m 7 = 6300 * Lline m 1 0 + (-700) * Lline m 0 1 + (-700) * Lline m 1 1 + 350 * Lline m 1 (-1) + 35 * Lline m 2 1 + (-7) * Lline m 2 (-1) + 14 * Lline m 1 2 + (-10) * Lline m 1 (-2) + (-2) * Lline m 3 1 ∧
    1 * m 8 = 1 * Lline m 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lv1_0]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2, lv3_1]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2, lv3_1]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2, lv3_1]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv1_0, lv0_1, lv1_1, lv1m1, lv2_1, lv2m1, lv1_2, lv1m2, lv3_1]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]
  · rw [lv0_1]
    zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8]

theorem lines_zero {m : Nat → Int} (hG : Dual m) (h0 : G m 1 0 1 = 0) :
    Lline m 1 0 = 0 ∧ Lline m 0 1 = 0 ∧ Lline m 1 1 = 0 ∧ Lline m 1 (-1) = 0 ∧ Lline m 2 1 = 0 ∧ Lline m 2 (-1) = 0 ∧ Lline m 1 2 = 0 ∧ Lline m 1 (-2) = 0 ∧ Lline m 3 1 = 0 ∧ Lline m 3 (-1) = 0 ∧ Lline m 1 3 = 0 ∧ Lline m 1 (-3) = 0 := by
  have hp : ∀ a b : Int, 0 ≤ Lline m a b := fun a b => hG _ _ _
  have h := L_twelve m
  rw [h0] at h
  have r11 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1)))) (nn_mul (nn_nat 1) (hp 1 2))) (nn_mul (nn_nat 1) (hp 1 (-2)))) (nn_mul (nn_nat 1) (hp 3 1))) (nn_mul (nn_nat 1) (hp 3 (-1)))) (nn_mul (nn_nat 1) (hp 1 3))) (nn_mul (nn_nat 1) (hp 1 (-3))) h.symm
  have r10 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1)))) (nn_mul (nn_nat 1) (hp 1 2))) (nn_mul (nn_nat 1) (hp 1 (-2)))) (nn_mul (nn_nat 1) (hp 3 1))) (nn_mul (nn_nat 1) (hp 3 (-1)))) (nn_mul (nn_nat 1) (hp 1 3)) r11.1
  have r9 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1)))) (nn_mul (nn_nat 1) (hp 1 2))) (nn_mul (nn_nat 1) (hp 1 (-2)))) (nn_mul (nn_nat 1) (hp 3 1))) (nn_mul (nn_nat 1) (hp 3 (-1))) r10.1
  have r8 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1)))) (nn_mul (nn_nat 1) (hp 1 2))) (nn_mul (nn_nat 1) (hp 1 (-2)))) (nn_mul (nn_nat 1) (hp 3 1)) r9.1
  have r7 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1)))) (nn_mul (nn_nat 1) (hp 1 2))) (nn_mul (nn_nat 1) (hp 1 (-2))) r8.1
  have r6 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1)))) (nn_mul (nn_nat 1) (hp 1 2)) r7.1
  have r5 := nn_split (nn_add (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1))) (nn_mul (nn_nat 1) (hp 2 (-1))) r6.1
  have r4 := nn_split (nn_add (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1)))) (nn_mul (nn_nat 1) (hp 2 1)) r5.1
  have r3 := nn_split (nn_add (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1))) (nn_mul (nn_nat 724) (hp 1 (-1))) r4.1
  have r2 := nn_split (nn_add (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1))) (nn_mul (nn_nat 724) (hp 1 1)) r3.1
  have r1 := nn_split (nn_mul (nn_nat 6334) (hp 1 0)) (nn_mul (nn_nat 6334) (hp 0 1)) r2.1
  exact ⟨eq_zero_of_cancel 6333 r1.1, eq_zero_of_cancel 6333 r1.2, eq_zero_of_cancel 723 r2.2, eq_zero_of_cancel 723 r3.2, eq_zero_of_cancel 0 r4.2, eq_zero_of_cancel 0 r5.2, eq_zero_of_cancel 0 r6.2, eq_zero_of_cancel 0 r7.2, eq_zero_of_cancel 0 r8.2, eq_zero_of_cancel 0 r9.2, eq_zero_of_cancel 0 r10.2, eq_zero_of_cancel 0 r11.2⟩

theorem dual_def {m : Nat → Int} (hG : Dual m) (h0 : G m 1 0 1 = 0) : ∀ j, j < 9 → m j = 0 := by
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, _, _, _⟩ := lines_zero hG h0
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := moments m
  rw [z0] at e0
  have q0 : m 0 = 0 := eq_zero_of_cancel 0 (e0.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8] at e1
  have q1 : m 1 = 0 := eq_zero_of_cancel 50399 (e1.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7] at e2
  have q2 : m 2 = 0 := eq_zero_of_cancel 10079 (e2.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8] at e3
  have q3 : m 3 = 0 := eq_zero_of_cancel 100799 (e3.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7] at e4
  have q4 : m 4 = 0 := eq_zero_of_cancel 5039 (e4.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8] at e5
  have q5 : m 5 = 0 := eq_zero_of_cancel 100799 (e5.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7] at e6
  have q6 : m 6 = 0 := eq_zero_of_cancel 10079 (e6.trans rfl)
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8] at e7
  have q7 : m 7 = 0 := eq_zero_of_cancel 16799 (e7.trans rfl)
  rw [z1] at e8
  have q8 : m 8 = 0 := eq_zero_of_cancel 0 (e8.trans rfl)
  intro j hj
  match j, hj with
  | 0, _ => exact q0
  | 1, _ => exact q1
  | 2, _ => exact q2
  | 3, _ => exact q3
  | 4, _ => exact q4
  | 5, _ => exact q5
  | 6, _ => exact q6
  | 7, _ => exact q7
  | 8, _ => exact q8
  | k+9, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 9 k))
theorem case_def {m : Nat → Int} (f : Nat → Int) (hG : Dual m) (h0 : G m 1 0 1 = 0) : L m f = 0 := by
  have h := dual_def hG h0
  rw [L_eq, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]
  zr [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8]

end Octic
