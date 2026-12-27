import Octic.Base
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem cast_s (n : Nat) : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl
theorem cast_a (m n : Nat) : Int.ofNat (m+n) = Int.ofNat m + Int.ofNat n := rfl

theorem euler (p : Tri) (i j k : Nat) :
    mX (dX p) i j k + mY (dY p) i j k + mZ (dZ p) i j k = Int.ofNat (i+j+k) * p i j k := by
  have hx : mX (dX p) i j k = Int.ofNat i * p i j k := by
    cases i with
    | zero => exact (ExactArithmetic.zzero_mul _).symm
    | succ i => rfl
  have hy : mY (dY p) i j k = Int.ofNat j * p i j k := by
    cases j with
    | zero => exact (ExactArithmetic.zzero_mul _).symm
    | succ j => rfl
  have hz : mZ (dZ p) i j k = Int.ofNat k * p i j k := by
    cases k with
    | zero => exact (ExactArithmetic.zzero_mul _).symm
    | succ k => rfl
  rw [hx, hy, hz, cast_a, cast_a, ExactArithmetic.zadd_mul, ExactArithmetic.zadd_mul]

theorem hom_scale {d : Nat} {p : Tri} (h : Hom d p) (i j k : Nat) :
    Int.ofNat (i+j+k) * p i j k = Int.ofNat d * p i j k := by
  by_cases e : i + j + k = d
  · rw [e]
  · rw [h i j k e, ExactArithmetic.zmul_zero, ExactArithmetic.zmul_zero]

theorem curl_gen (g : Vec3) (i j k : Nat) :
    (xcross (vneg (curl g))).c1 i j k + dX (xdot g) i j k = Int.ofNat (i+j+k) * g.c1 i j k + g.c1 i j k ∧
    (xcross (vneg (curl g))).c2 i j k + dY (xdot g) i j k = Int.ofNat (i+j+k) * g.c2 i j k + g.c2 i j k ∧
    (xcross (vneg (curl g))).c3 i j k + dZ (xdot g) i j k = Int.ofNat (i+j+k) * g.c3 i j k + g.c3 i j k := by
  obtain ⟨a, b, c⟩ := g
  refine ⟨?_, ?_, ?_⟩
  · rw [← euler]
    show (mY (tneg (tsub (dX b) (dY a))) i j k - mZ (tneg (tsub (dZ a) (dX c))) i j k)
      + Int.ofNat (i+1) * (a i j k + mY b (i+1) j k + mZ c (i+1) j k)
      = mX (dX a) i j k + mY (dY a) i j k + mZ (dZ a) i j k + a i j k
    have hx : mX (dX a) i j k = Int.ofNat i * a i j k := by
      cases i with
      | zero => exact (ExactArithmetic.zzero_mul _).symm
      | succ i => rfl
    have hy : mY (tneg (tsub (dX b) (dY a))) i j k = mY (dY a) i j k - Int.ofNat (i+1) * mY b (i+1) j k := by
      cases j with
      | zero => show 0 = 0 - Int.ofNat (i+1) * 0; generalize Int.ofNat (i+1) = x; zr [x]
      | succ j =>
        show -(Int.ofNat (i+1) * b (i+1) j k - Int.ofNat (j+1) * a i (j+1) k)
          = Int.ofNat (j+1) * a i (j+1) k - Int.ofNat (i+1) * b (i+1) j k
        generalize Int.ofNat (i+1) * b (i+1) j k = x; generalize Int.ofNat (j+1) * a i (j+1) k = y; zr [x, y]
    have hz : mZ (tneg (tsub (dZ a) (dX c))) i j k = Int.ofNat (i+1) * mZ c (i+1) j k - mZ (dZ a) i j k := by
      cases k with
      | zero => show 0 = Int.ofNat (i+1) * 0 - 0; generalize Int.ofNat (i+1) = x; zr [x]
      | succ k =>
        show -(Int.ofNat (k+1) * a i j (k+1) - Int.ofNat (i+1) * c (i+1) j k)
          = Int.ofNat (i+1) * c (i+1) j k - Int.ofNat (k+1) * a i j (k+1)
        generalize Int.ofNat (i+1) * c (i+1) j k = x; generalize Int.ofNat (k+1) * a i j (k+1) = y; zr [x, y]
    rw [hx, hy, hz, cast_s]
    generalize Int.ofNat i = I; generalize a i j k = A; generalize mY b (i+1) j k = B
    generalize mZ c (i+1) j k = C; generalize mY (dY a) i j k = Y; generalize mZ (dZ a) i j k = Z
    zr [I, A, B, C, Y, Z]
  · rw [← euler]
    show (mZ (tneg (tsub (dY c) (dZ b))) i j k - mX (tneg (tsub (dX b) (dY a))) i j k)
      + Int.ofNat (j+1) * (mX a i (j+1) k + b i j k + mZ c i (j+1) k)
      = mX (dX b) i j k + mY (dY b) i j k + mZ (dZ b) i j k + b i j k
    have hy : mY (dY b) i j k = Int.ofNat j * b i j k := by
      cases j with
      | zero => exact (ExactArithmetic.zzero_mul _).symm
      | succ j => rfl
    have hz : mZ (tneg (tsub (dY c) (dZ b))) i j k = mZ (dZ b) i j k - Int.ofNat (j+1) * mZ c i (j+1) k := by
      cases k with
      | zero => show 0 = 0 - Int.ofNat (j+1) * 0; generalize Int.ofNat (j+1) = x; zr [x]
      | succ k =>
        show -(Int.ofNat (j+1) * c i (j+1) k - Int.ofNat (k+1) * b i j (k+1))
          = Int.ofNat (k+1) * b i j (k+1) - Int.ofNat (j+1) * c i (j+1) k
        generalize Int.ofNat (j+1) * c i (j+1) k = x; generalize Int.ofNat (k+1) * b i j (k+1) = y; zr [x, y]
    have hx : mX (tneg (tsub (dX b) (dY a))) i j k = Int.ofNat (j+1) * mX a i (j+1) k - mX (dX b) i j k := by
      cases i with
      | zero => show 0 = Int.ofNat (j+1) * 0 - 0; generalize Int.ofNat (j+1) = x; zr [x]
      | succ i =>
        show -(Int.ofNat (i+1) * b (i+1) j k - Int.ofNat (j+1) * a i (j+1) k)
          = Int.ofNat (j+1) * a i (j+1) k - Int.ofNat (i+1) * b (i+1) j k
        generalize Int.ofNat (i+1) * b (i+1) j k = x; generalize Int.ofNat (j+1) * a i (j+1) k = y; zr [x, y]
    rw [hx, hy, hz, cast_s]
    generalize Int.ofNat j = J; generalize b i j k = B; generalize mX a i (j+1) k = A
    generalize mZ c i (j+1) k = C; generalize mX (dX b) i j k = X; generalize mZ (dZ b) i j k = Z
    zr [J, A, B, C, X, Z]
  · rw [← euler]
    show (mX (tneg (tsub (dZ a) (dX c))) i j k - mY (tneg (tsub (dY c) (dZ b))) i j k)
      + Int.ofNat (k+1) * (mX a i j (k+1) + mY b i j (k+1) + c i j k)
      = mX (dX c) i j k + mY (dY c) i j k + mZ (dZ c) i j k + c i j k
    have hz : mZ (dZ c) i j k = Int.ofNat k * c i j k := by
      cases k with
      | zero => exact (ExactArithmetic.zzero_mul _).symm
      | succ k => rfl
    have hx : mX (tneg (tsub (dZ a) (dX c))) i j k = mX (dX c) i j k - Int.ofNat (k+1) * mX a i j (k+1) := by
      cases i with
      | zero => show 0 = 0 - Int.ofNat (k+1) * 0; generalize Int.ofNat (k+1) = x; zr [x]
      | succ i =>
        show -(Int.ofNat (k+1) * a i j (k+1) - Int.ofNat (i+1) * c (i+1) j k)
          = Int.ofNat (i+1) * c (i+1) j k - Int.ofNat (k+1) * a i j (k+1)
        generalize Int.ofNat (k+1) * a i j (k+1) = x; generalize Int.ofNat (i+1) * c (i+1) j k = y; zr [x, y]
    have hy : mY (tneg (tsub (dY c) (dZ b))) i j k = Int.ofNat (k+1) * mY b i j (k+1) - mY (dY c) i j k := by
      cases j with
      | zero => show 0 = Int.ofNat (k+1) * 0 - 0; generalize Int.ofNat (k+1) = x; zr [x]
      | succ j =>
        show -(Int.ofNat (j+1) * c i (j+1) k - Int.ofNat (k+1) * b i j (k+1))
          = Int.ofNat (k+1) * b i j (k+1) - Int.ofNat (j+1) * c i (j+1) k
        generalize Int.ofNat (j+1) * c i (j+1) k = x; generalize Int.ofNat (k+1) * b i j (k+1) = y; zr [x, y]
    rw [hx, hy, hz, cast_s]
    generalize Int.ofNat k = K; generalize c i j k = C; generalize mX a i j (k+1) = A
    generalize mY b i j (k+1) = B; generalize mX (dX c) i j k = X; generalize mY (dY c) i j k = Y
    zr [K, A, B, C, X, Y]

theorem curl_all (d : Nat) (g : Vec3) (hg : Hom3 d g) (h0 : ∀ i j k, xdot g i j k = 0) (i j k : Nat) :
    (xcross (vneg (curl g))).c1 i j k = Int.ofNat (d+1) * g.c1 i j k ∧
    (xcross (vneg (curl g))).c2 i j k = Int.ofNat (d+1) * g.c2 i j k ∧
    (xcross (vneg (curl g))).c3 i j k = Int.ofNat (d+1) * g.c3 i j k := by
  obtain ⟨e1, e2, e3⟩ := curl_gen g i j k
  obtain ⟨h1, h2, h3⟩ := hg
  have z1 : dX (xdot g) i j k = 0 := by
    show Int.ofNat (i+1) * xdot g (i+1) j k = 0; rw [h0, ExactArithmetic.zmul_zero]
  have z2 : dY (xdot g) i j k = 0 := by
    show Int.ofNat (j+1) * xdot g i (j+1) k = 0; rw [h0, ExactArithmetic.zmul_zero]
  have z3 : dZ (xdot g) i j k = 0 := by
    show Int.ofNat (k+1) * xdot g i j (k+1) = 0; rw [h0, ExactArithmetic.zmul_zero]
  rw [z1, hom_scale h1, ExactArithmetic.zadd_zero] at e1
  rw [z2, hom_scale h2, ExactArithmetic.zadd_zero] at e2
  rw [z3, hom_scale h3, ExactArithmetic.zadd_zero] at e3
  rw [e1, e2, e3, cast_s]
  have s : ∀ x y : Int, x * y + y = (x + 1) * y := fun x y => by zr [x, y]
  exact ⟨s _ _, s _ _, s _ _⟩

theorem curl_five (g : Vec3) (hg : Hom3 4 g) (h0 : ∀ i j k, xdot g i j k = 0) (i j k : Nat) :
    (xcross (vneg (curl g))).c1 i j k = 5 * g.c1 i j k ∧
    (xcross (vneg (curl g))).c2 i j k = 5 * g.c2 i j k ∧
    (xcross (vneg (curl g))).c3 i j k = 5 * g.c3 i j k := curl_all 4 g hg h0 i j k

theorem dot_cross (h : Vec3) (i j k : Nat) : xdot (xcross h) i j k = 0 := by
  obtain ⟨a, b, c⟩ := h
  have e : ∀ p q r : Int, p - q + (r - p) + (q - r) = 0 := fun p q r => by zr [p, q, r]
  cases i with
  | zero =>
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => show 0 + 0 + (0 - 0) = (0:Int); rfl
    | succ j =>
      cases k with
      | zero => show 0 + (0 - 0) + 0 = (0:Int); rfl
      | succ k =>
        show 0 + (a 0 j k - 0) + (0 - a 0 j k) = 0
        generalize a 0 j k = p; zr [p]
  | succ i =>
    cases j with
    | zero =>
      cases k with
      | zero => show (0 - 0) + 0 + 0 = (0:Int); rfl
      | succ k =>
        show (0 - b i 0 k) + 0 + (b i 0 k - 0) = 0
        generalize b i 0 k = p; zr [p]
    | succ j =>
      cases k with
      | zero =>
        show (c i j 0 - 0) + (0 - c i j 0) + 0 = 0
        generalize c i j 0 = p; zr [p]
      | succ k => exact e (c i j (k+1)) (b i (j+1) k) (a (i+1) j k)

theorem curl_iff (g : Vec3) (hg : Hom3 4 g) :
    (∀ i j k, xdot g i j k = 0) ↔ ∃ h : Vec3, ∀ i j k, (xcross h).c1 i j k = 5 * g.c1 i j k ∧
      (xcross h).c2 i j k = 5 * g.c2 i j k ∧ (xcross h).c3 i j k = 5 * g.c3 i j k := by
  constructor
  · intro h0; exact ⟨vneg (curl g), curl_five g hg h0⟩
  · intro ⟨h, hh⟩ i j k
    refine eq_zero_of_cancel 4 ?_
    show 5 * xdot g i j k = 0
    rw [← dot_cross h i j k]
    have hx : mX (xcross h).c1 i j k = 5 * mX g.c1 i j k := by
      cases i with
      | zero => rfl
      | succ i => exact (hh i j k).1
    have hy : mY (xcross h).c2 i j k = 5 * mY g.c2 i j k := by
      cases j with
      | zero => rfl
      | succ j => exact (hh i j k).2.1
    have hz : mZ (xcross h).c3 i j k = 5 * mZ g.c3 i j k := by
      cases k with
      | zero => rfl
      | succ k => exact (hh i j k).2.2
    show 5 * (mX g.c1 i j k + mY g.c2 i j k + mZ g.c3 i j k) = mX _ i j k + mY _ i j k + mZ _ i j k
    rw [hx, hy, hz, ExactArithmetic.zmul_add, ExactArithmetic.zmul_add]

end Octic
