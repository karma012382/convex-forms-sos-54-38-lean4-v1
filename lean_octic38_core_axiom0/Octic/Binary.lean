import Octic.Base
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem cons2 {x y : Int} {l r : List Int} (h : x = y) (h' : l = r) : x :: l = y :: r := by rw [h, h']

theorem sq_coef (a b c : Int) :
    pmul [a, b, c] [a, b, c] = [a*a, 2*(a*b), b*b + 2*(a*c), 2*(b*c), c*c] := by
  show [a*a + 0, a*b + (b*a + 0), a*c + (b*b + (c*a + 0)), b*c + c*b, c*c] = _
  refine cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 rfl rfl)))) <;> zr [a, b, c]

theorem q4_list (a b c : Int) : ppow [a, b, c] 4 =
    [a*a*a*a, 4*(a*a*a*b), 6*(a*a*b*b) + 4*(a*a*a*c), 4*(a*b*b*b) + 12*(a*a*b*c),
     b*b*b*b + 12*(a*b*b*c) + 6*(a*a*c*c), 4*(b*b*b*c) + 12*(a*b*c*c),
     6*(b*b*c*c) + 4*(a*c*c*c), 4*(b*c*c*c), c*c*c*c] := by
  have e1 : ppow [a, b, c] 1 = [a, b, c] := by
    show [1*a + 0, 1*b, 1*c] = _
    refine cons2 ?_ (cons2 ?_ (cons2 ?_ rfl)) <;> zr [a, b, c]
  have e2 : ppow [a, b, c] 2 = [a*a, 2*(a*b), b*b + 2*(a*c), 2*(b*c), c*c] := by
    show pmul (ppow [a, b, c] 1) [a, b, c] = _
    rw [e1, sq_coef]
  have e3 : ppow [a, b, c] 3 = [a*a*a, 3*(a*a*b), 3*(a*b*b) + 3*(a*a*c), b*b*b + 6*(a*b*c),
      3*(b*b*c) + 3*(a*c*c), 3*(b*c*c), c*c*c] := by
    show pmul (ppow [a, b, c] 2) [a, b, c] = _
    rw [e2]
    show [a*a*a + 0, a*a*b + (2*(a*b)*a + 0), a*a*c + (2*(a*b)*b + ((b*b + 2*(a*c))*a + 0)),
      2*(a*b)*c + ((b*b + 2*(a*c))*b + (2*(b*c)*a + 0)), (b*b + 2*(a*c))*c + (2*(b*c)*b + (c*c*a + 0)),
      2*(b*c)*c + c*c*b, c*c*c] = _
    refine cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 rfl rfl)))))) <;> zr [a, b, c]
  show pmul (ppow [a, b, c] 3) [a, b, c] = _
  rw [e3]
  show [a*a*a*a + 0, a*a*a*b + (3*(a*a*b)*a + 0),
    a*a*a*c + (3*(a*a*b)*b + ((3*(a*b*b) + 3*(a*a*c))*a + 0)),
    3*(a*a*b)*c + ((3*(a*b*b) + 3*(a*a*c))*b + ((b*b*b + 6*(a*b*c))*a + 0)),
    (3*(a*b*b) + 3*(a*a*c))*c + ((b*b*b + 6*(a*b*c))*b + ((3*(b*b*c) + 3*(a*c*c))*a + 0)),
    (b*b*b + 6*(a*b*c))*c + ((3*(b*b*c) + 3*(a*c*c))*b + (3*(b*c*c)*a + 0)),
    (3*(b*b*c) + 3*(a*c*c))*c + (3*(b*c*c)*b + (c*c*c*a + 0)),
    3*(b*c*c)*c + c*c*c*b, c*c*c*c] = _
  refine cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ (cons2 ?_ rfl))))))) <;>
    zr [a, b, c]

theorem G_eq (m : Nat → Int) (a b c : Int) : G m a b c =
    m 0 * (a*a*a*a) + m 1 * (4*(a*a*a*b)) + m 2 * (6*(a*a*b*b) + 4*(a*a*a*c))
    + m 3 * (4*(a*b*b*b) + 12*(a*a*b*c)) + m 4 * (b*b*b*b + 12*(a*b*b*c) + 6*(a*a*c*c))
    + m 5 * (4*(b*b*b*c) + 12*(a*b*c*c)) + m 6 * (6*(b*b*c*c) + 4*(a*c*c*c))
    + m 7 * (4*(b*c*c*c)) + m 8 * (c*c*c*c) := by
  show L m (nth (ppow [a, b, c] 4)) = _
  rw [q4_list]
  show 0 + m 0 * _ + m 1 * _ + m 2 * _ + m 3 * _ + m 4 * _ + m 5 * _ + m 6 * _ + m 7 * _ + m 8 * _ = _
  rw [ExactArithmetic.zzero_add]; rfl

theorem L_eq (m f : Nat → Int) : L m f = m 0 * f 0 + m 1 * f 1 + m 2 * f 2 + m 3 * f 3 + m 4 * f 4
    + m 5 * f 5 + m 6 * f 6 + m 7 * f 7 + m 8 * f 8 := by
  show 0 + m 0 * f 0 + m 1 * f 1 + m 2 * f 2 + m 3 * f 3 + m 4 * f 4 + m 5 * f 5 + m 6 * f 6
    + m 7 * f 7 + m 8 * f 8 = _
  rw [ExactArithmetic.zzero_add]

theorem oct_eq (f : Nat → Int) (s t : Int) : oct f s t =
    f 0 * (s*s*s*s*s*s*s*s) + f 1 * (s*s*s*s*s*s*s) * t + f 2 * (s*s*s*s*s*s) * (t*t)
    + f 3 * (s*s*s*s*s) * (t*t*t) + f 4 * (s*s*s*s) * (t*t*t*t) + f 5 * (s*s*s) * (t*t*t*t*t)
    + f 6 * (s*s) * (t*t*t*t*t*t) + f 7 * s * (t*t*t*t*t*t*t) + f 8 * (t*t*t*t*t*t*t*t) := by
  show 0 + f 0 * s^8 * t^0 + f 1 * s^7 * t^1 + f 2 * s^6 * t^2 + f 3 * s^5 * t^3 + f 4 * s^4 * t^4
    + f 5 * s^3 * t^5 + f 6 * s^2 * t^6 + f 7 * s^1 * t^7 + f 8 * s^0 * t^8 = _
  rw [ExactArithmetic.zzero_add, pow_z, pow_z, pow1, pow1, pow2, pow2, pow3, pow3, pow4, pow4, pow5, pow5,
    pow6, pow6, pow7, pow7, pow8, pow8, ExactArithmetic.zmul_one, ExactArithmetic.zmul_one]

theorem q4_value (a b c s t : Int) :
    oct (q4 a b c) s t = (a * s^2 + b * (s * t) + c * t^2)^4 := by
  rw [oct_eq, pow2, pow2, pow4]
  show nth (ppow [a, b, c] 4) 0 * _ + nth (ppow [a, b, c] 4) 1 * _ * _ + nth (ppow [a, b, c] 4) 2 * _ * _
    + nth (ppow [a, b, c] 4) 3 * _ * _ + nth (ppow [a, b, c] 4) 4 * _ * _ + nth (ppow [a, b, c] 4) 5 * _ * _
    + nth (ppow [a, b, c] 4) 6 * _ * _ + nth (ppow [a, b, c] 4) 7 * _ * _ + nth (ppow [a, b, c] 4) 8 * _ = _
  rw [q4_list]
  show (a*a*a*a) * _ + (4*(a*a*a*b)) * _ * _ + (6*(a*a*b*b) + 4*(a*a*a*c)) * _ * _
    + (4*(a*b*b*b) + 12*(a*a*b*c)) * _ * _ + (b*b*b*b + 12*(a*b*b*c) + 6*(a*a*c*c)) * _ * _
    + (4*(b*b*b*c) + 12*(a*b*c*c)) * _ * _ + (6*(b*b*c*c) + 4*(a*c*c*c)) * _ * _
    + (4*(b*c*c*c)) * _ * _ + (c*c*c*c) * _ = _
  zr [a, b, c, s, t]

theorem L_rev (m f : Nat → Int) : L (rev m) (rev f) = L m f := by
  rw [L_eq, L_eq]
  show m 8 * f 8 + m 7 * f 7 + m 6 * f 6 + m 5 * f 5 + m 4 * f 4 + m 3 * f 3 + m 2 * f 2 + m 1 * f 1
    + m 0 * f 0 = _
  generalize m 0 * f 0 = a0; generalize m 1 * f 1 = a1; generalize m 2 * f 2 = a2
  generalize m 3 * f 3 = a3; generalize m 4 * f 4 = a4; generalize m 5 * f 5 = a5
  generalize m 6 * f 6 = a6; generalize m 7 * f 7 = a7; generalize m 8 * f 8 = a8
  zr [a0, a1, a2, a3, a4, a5, a6, a7, a8]
theorem G_rev (m : Nat → Int) (a b c : Int) : G (rev m) a b c = G m c b a := by
  rw [G_eq, G_eq]
  show m 8 * _ + m 7 * _ + m 6 * _ + m 5 * _ + m 4 * _ + m 3 * _ + m 2 * _ + m 1 * _ + m 0 * _ = _
  zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, a, b, c]
theorem oct_rev (f : Nat → Int) (s t : Int) : oct (rev f) s t = oct f t s := by
  rw [oct_eq, oct_eq]
  show f 8 * _ + f 7 * _ * _ + f 6 * _ * _ + f 5 * _ * _ + f 4 * _ * _ + f 3 * _ * _ + f 2 * _ * _
    + f 1 * _ * _ + f 0 * _ = _
  zr [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, s, t]
theorem Dual_rev {m : Nat → Int} (h : Dual m) : Dual (rev m) := fun a b c => by
  rw [G_rev]; exact h c b a
theorem Cvx_rev {f : Nat → Int} (h : Cvx f) : Cvx (rev f) := fun s t x y => by
  rw [oct_rev, oct_rev, oct_rev]; exact h t s y x

set_option maxRecDepth 20000 in

theorem second_diff (f : Nat → Int) (N x y : Int) :
    oct f (N+x) (0+y) + oct f (N-x) (0-y) - 2 * oct f N 0 =
      (56 * f 0 * x * x + 2 * (7 * f 1) * x * y + 2 * f 2 * y * y) * (N*N*N*N*N*N)
      + (140 * f 0 * (x*x*x*x) + 70 * f 1 * (x*x*x*y) + 30 * f 2 * (x*x*y*y) + 10 * f 3 * (x*y*y*y)
          + 2 * f 4 * (y*y*y*y)) * (N*N*N*N)
      + (56 * f 0 * (x*x*x*x*x*x) + 42 * f 1 * (x*x*x*x*x*y) + 30 * f 2 * (x*x*x*x*y*y)
          + 20 * f 3 * (x*x*x*y*y*y) + 12 * f 4 * (x*x*y*y*y*y) + 6 * f 5 * (x*y*y*y*y*y)
          + 2 * f 6 * (y*y*y*y*y*y)) * (N*N)
      + 2 * (f 0 * (x*x*x*x*x*x*x*x) + f 1 * (x*x*x*x*x*x*x*y) + f 2 * (x*x*x*x*x*x*y*y)
          + f 3 * (x*x*x*x*x*y*y*y) + f 4 * (x*x*x*x*y*y*y*y) + f 5 * (x*x*x*y*y*y*y*y)
          + f 6 * (x*x*y*y*y*y*y*y) + f 7 * (x*y*y*y*y*y*y*y) + f 8 * (y*y*y*y*y*y*y*y)) := by
  rw [oct_eq, oct_eq, oct_eq]
  zr [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, N, x, y]

theorem cvx_hess {f : Nat → Int} (h : Cvx f) (x y : Int) :
    0 ≤ 56 * f 0 * x * x + 2 * (7 * f 1) * x * y + 2 * f 2 * y * y :=
  lead6_nn (fun N => nn_eq (nn_of_le (h N 0 x y)) (second_diff f N x y))

theorem cvx_end {f : Nat → Int} (h : Cvx f) :
    0 ≤ f 0 ∧ 0 ≤ f 2 ∧ 7 * (f 1)^2 ≤ 16 * f 0 * f 2 := by
  obtain ⟨h0, h2, hd⟩ := quad_psd (cvx_hess h)
  refine ⟨nn_cancel 55 (nn_eq h0 rfl), nn_cancel 1 (nn_eq h2 rfl), le_of_nn (nn_cancel 6 (nn_eq hd ?_))⟩
  rw [pow2]
  show _ = 7 * (16 * f 0 * f 2 - 7 * (f 1 * f 1))
  zr [f 0, f 1, f 2]
theorem cvx_end' {f : Nat → Int} (h : Cvx f) :
    0 ≤ f 8 ∧ 0 ≤ f 6 ∧ 7 * (f 7)^2 ≤ 16 * f 8 * f 6 := cvx_end (Cvx_rev h)

end Octic
