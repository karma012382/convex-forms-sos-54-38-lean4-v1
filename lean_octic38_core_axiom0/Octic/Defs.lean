set_option genInjectivity false
set_option genCtorIdx false
namespace Octic

noncomputable def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumN n f + f n

noncomputable def padd : List Int → List Int → List Int
  | [], q => q
  | x :: p, [] => x :: p
  | x :: p, y :: q => (x + y) :: padd p q
noncomputable def pscal (c : Int) : List Int → List Int
  | [] => []
  | x :: p => c * x :: pscal c p

noncomputable def pmul : List Int → List Int → List Int
  | [], _ => []
  | x :: p, q => padd (pscal x q) (0 :: pmul p q)
noncomputable def ppow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n+1 => pmul (ppow p n) p

noncomputable def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: p, j+1 => nth p j

noncomputable def oct (f : Nat → Int) (s t : Int) : Int :=
  sumN 9 fun j => f j * s^(8-j) * t^j

noncomputable def L (m f : Nat → Int) : Int := sumN 9 fun j => m j * f j

noncomputable def q4 (a b c : Int) : Nat → Int := nth (ppow [a, b, c] 4)

noncomputable def G (m : Nat → Int) (a b c : Int) : Int := L m (q4 a b c)

def Dual (m : Nat → Int) : Prop := ∀ a b c : Int, 0 ≤ G m a b c

def Cvx (f : Nat → Int) : Prop := ∀ s t x y : Int,
  2 * oct f s t ≤ oct f (s+x) (t+y) + oct f (s-x) (t-y)

noncomputable def rev (f : Nat → Int) : Nat → Int := fun j => f (8 - j)

noncomputable def dropAt : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: r => r
  | n+1, x :: r => x :: dropAt n r
noncomputable def mapDrop (n : Nat) : List (List Int) → List (List Int)
  | [] => []
  | r :: M => dropAt n r :: mapDrop n M

noncomputable def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | _+1, [] => 0
  | k+1, r :: M => sumN (k+1) fun j => (-1)^j * nth r j * det k (mapDrop j M)

abbrev Cx := Int × Int
noncomputable def cmul (z w : Cx) : Cx := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
noncomputable def csq (z : Cx) : Cx := cmul z z

noncomputable def cn (z : Cx) : Int := z.1 * z.1 + z.2 * z.2

noncomputable def lsum {α : Type} (φ : α → Int) : List α → Int
  | [] => 0
  | x :: l => φ x + lsum φ l

abbrev Tri := Nat → Nat → Nat → Int

noncomputable def mX (p : Tri) : Tri := fun i j k => match i with | 0 => 0 | i+1 => p i j k
noncomputable def mY (p : Tri) : Tri := fun i j k => match j with | 0 => 0 | j+1 => p i j k
noncomputable def mZ (p : Tri) : Tri := fun i j k => match k with | 0 => 0 | k+1 => p i j k

noncomputable def dX (p : Tri) : Tri := fun i j k => Int.ofNat (i+1) * p (i+1) j k
noncomputable def dY (p : Tri) : Tri := fun i j k => Int.ofNat (j+1) * p i (j+1) k
noncomputable def dZ (p : Tri) : Tri := fun i j k => Int.ofNat (k+1) * p i j (k+1)
noncomputable def tsub (p q : Tri) : Tri := fun i j k => p i j k - q i j k
noncomputable def tneg (p : Tri) : Tri := fun i j k => - p i j k

def Hom (d : Nat) (p : Tri) : Prop := ∀ i j k, i + j + k ≠ d → p i j k = 0

structure Vec3 where
  c1 : Tri
  c2 : Tri
  c3 : Tri

noncomputable def xdot (g : Vec3) : Tri := fun i j k => mX g.c1 i j k + mY g.c2 i j k + mZ g.c3 i j k

noncomputable def curl (g : Vec3) : Vec3 :=
  ⟨tsub (dY g.c3) (dZ g.c2), tsub (dZ g.c1) (dX g.c3), tsub (dX g.c2) (dY g.c1)⟩

noncomputable def xcross (h : Vec3) : Vec3 :=
  ⟨tsub (mY h.c3) (mZ h.c2), tsub (mZ h.c1) (mX h.c3), tsub (mX h.c2) (mY h.c1)⟩
noncomputable def vneg (h : Vec3) : Vec3 := ⟨tneg h.c1, tneg h.c2, tneg h.c3⟩
def Hom3 (d : Nat) (g : Vec3) : Prop := Hom d g.c1 ∧ Hom d g.c2 ∧ Hom d g.c3

noncomputable def ev (N : Nat) (p : Tri) (x y z : Int) : Int :=
  sumN N fun i => sumN N fun j => sumN N fun k => p i j k * x^i * y^j * z^k

end Octic
