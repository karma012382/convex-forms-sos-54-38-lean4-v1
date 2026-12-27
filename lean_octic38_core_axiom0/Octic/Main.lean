import Octic.Mink
import Octic.Curl45
import Octic.Subst
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem pillar1 :
    (∀ m0 m1 m2 f0 f1 f2 : Int, 0 ≤ m0 → 0 ≤ m2 → 0 ≤ f0 → 0 ≤ f2 →
      2 * m1^2 ≤ 3 * m0 * m2 → 7 * f1^2 ≤ 16 * f0 * f2 → 0 ≤ m0 * f0 + m1 * f1 + m2 * f2) ∧
    ((2001 : Int) * 4 + 3000 * (-12) + 3000 * 9 = -996 ∧ 2 * (3000 : Int)^2 ≤ 3 * 2001 * 3000 ∧
      ¬ (7 * (-12 : Int)^2 ≤ 16 * 4 * 9)) ∧
    ((∀ s t, 0 ≤ oct fnc s t) ∧ ¬ Cvx fnc ∧ Dual mnc ∧ G mnc 0 1 0 = 0 ∧ L mnc fnc = -996) ∧
    (∀ m f : Nat → Int, Dual m → Cvx f → G m 0 1 0 = 0 → 0 ≤ L m f) :=
  ⟨indef_core, ⟨rfl, by decide, by decide⟩, fnc_separated, fun _ _ h h' h0 => case_indef h h' h0⟩

theorem pillar2 :
    (∀ s t : Int, 21420 * (s^2 + t^2)^4 =
      6334 * (1 * s + 0 * t)^8 + 6334 * (0 * s + 1 * t)^8 + 724 * (1 * s + 1 * t)^8 + 724 * (1 * s + (-1) * t)^8
      + 1 * (2 * s + 1 * t)^8 + 1 * (2 * s + (-1) * t)^8 + 1 * (1 * s + 2 * t)^8 + 1 * (1 * s + (-2) * t)^8
      + 1 * (3 * s + 1 * t)^8 + 1 * (3 * s + (-1) * t)^8 + 1 * (1 * s + 3 * t)^8 + 1 * (1 * s + (-3) * t)^8) ∧
    det 9 lineMat = 431675021249740800000 ∧ det 9 lineMat ≠ 0 ∧
    (∀ m : Nat → Int, Dual m → G m 1 0 1 = 0 → ∀ j, j < 9 → m j = 0) :=
  ⟨twelve_lines, lineMat_det, lineMat_det_ne, fun _ h h0 => dual_def h h0⟩

theorem pillar3 :
    nth (ppow [1, 1, -1] 4) 4 = -5 ∧ nth (ppow [1, 1, 1] 4) 5 = 16 ∧
    (∀ m : Nat → Int, Dual m → G m 1 0 0 = 0 → m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧
      m 5 = 0 ∧ m 6 = 0 ∧ m 7 = 0 ∧ 0 ≤ m 8) :=
  ⟨coef4, coef5, fun _ h h0 => dual_rank1 h h0⟩

theorem pillar4 :
    (∀ a b c d : Int, (a*c - b*d)^2 - (a^2 - b^2)*(c^2 - d^2) = (a*d - b*c)^2 ∧ 0 ≤ (a*d - b*c)^2) ∧
    (∀ l : List (Int × Int × Int), All Fwd l → Fwd (lsum (·.1) l, lsum (·.2.1) l, lsum (·.2.2) l)) ∧
    (∀ w : Cx, cn w * cn w + (csq (csq w)).1 = 2 * ((csq w).1 * (csq w).1)) ∧
    (∀ (l : List Cx) (R : Int), R * R ≤ cn (F4 l) →
      R + (F4 l).1 ≤ 2 * lsum (fun w => (csq w).1 * (csq w).1) l) :=
  ⟨mink_id, rev_tri_list, quartic_id, fun l _ h => re_sqrt_bound l h⟩

theorem pillar5 :
    (∀ g : Vec3, Hom3 4 g → (∀ i j k, xdot g i j k = 0) → ∀ i j k,
      (xcross (vneg (curl g))).c1 i j k = 5 * g.c1 i j k ∧
      (xcross (vneg (curl g))).c2 i j k = 5 * g.c2 i j k ∧
      (xcross (vneg (curl g))).c3 i j k = 5 * g.c3 i j k) ∧
    (∀ (d : Nat) (g : Vec3), Hom3 d g → (∀ i j k, xdot g i j k = 0) → ∀ i j k,
      (xcross (vneg (curl g))).c1 i j k = Int.ofNat (d+1) * g.c1 i j k ∧
      (xcross (vneg (curl g))).c2 i j k = Int.ofNat (d+1) * g.c2 i j k ∧
      (xcross (vneg (curl g))).c3 i j k = Int.ofNat (d+1) * g.c3 i j k) :=
  ⟨curl_five, curl_all⟩

theorem line_cvx (a b : Int) : Cvx (q4 (a*a) (2*(a*b)) (b*b)) := fun s t x y => by
  rw [line_value, line_value, line_value]
  have e1 : a*(s+x) + b*(t+y) = (a*s + b*t) + (a*x + b*y) := by zr [a, b, s, t, x, y]
  have e2 : a*(s-x) + b*(t-y) = (a*s + b*t) - (a*x + b*y) := by zr [a, b, s, t, x, y]
  rw [e1, e2]
  generalize a*s + b*t = u; generalize a*x + b*y = v
  rw [pow8, pow8, pow8]
  refine le_of_nn (nn_eq (nn_add (nn_add (nn_add (nn_mul (nn_nat 56) (nn_sq (u*u*u*v)))
    (nn_mul (nn_nat 140) (nn_sq (u*u*(v*v))))) (nn_mul (nn_nat 56) (nn_sq (u*(v*v*v)))))
    (nn_mul (nn_nat 2) (nn_sq (v*v*(v*v))))) ?_)
  show 56 * _ + 140 * _ + 56 * _ + 2 * _ = _
  zr [u, v]

theorem nonvacuous : Dual mnc ∧ Cvx (q4 (1*1) (2*(1*(-1))) ((-1)*(-1))) ∧ G mnc 0 1 0 = 0 ∧
    L mnc (q4 (1*1) (2*(1*(-1))) ((-1)*(-1))) = 10000000000062001 :=
  ⟨mnc_dual, line_cvx 1 (-1), mnc_zero, lv1m1 mnc⟩

theorem octic38_core (m f : Nat → Int) (hG : Dual m) (hf : Cvx f) (a b c k : Int) (h0 : G m a b c = 0)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hd : b*b - 4*(a*c) = k*k ∨ b*b - 4*(a*c) = -(k*k)) : 0 ≤ L m f :=
  disc_square_zero hG hf h0 hne hd

end Octic
