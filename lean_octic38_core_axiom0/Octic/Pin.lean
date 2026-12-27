import Octic.Main
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem oct_pow (f : Nat → Int) (s t : Int) : oct f s t = f 0 * s^8 + f 1 * s^7 * t + f 2 * s^6 * t^2
    + f 3 * s^5 * t^3 + f 4 * s^4 * t^4 + f 5 * s^3 * t^5 + f 6 * s^2 * t^6 + f 7 * s * t^7 + f 8 * t^8 := by
  rw [oct_eq, pow8, pow8, pow7, pow7, pow6, pow6, pow5, pow5, pow4, pow4, pow3, pow3, pow2, pow2]
theorem G_pow (m : Nat → Int) (a b c : Int) : G m a b c =
    m 0 * a^4 + m 1 * (4*a^3*b) + m 2 * (6*a^2*b^2 + 4*a^3*c) + m 3 * (4*a*b^3 + 12*a^2*b*c)
    + m 4 * (b^4 + 12*a*b^2*c + 6*a^2*c^2) + m 5 * (4*b^3*c + 12*a*b*c^2) + m 6 * (6*b^2*c^2 + 4*a*c^3)
    + m 7 * (4*b*c^3) + m 8 * c^4 := by
  rw [G_eq, pow4, pow4, pow4, pow3, pow3, pow3, pow2, pow2, pow2]
  zr [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, a, b, c]

theorem pin_octic (m0 m1 m2 m3 m4 m5 m6 m7 m8 f0 f1 f2 f3 f4 f5 f6 f7 f8 : Int)
    (P : Int → Int → Int) (Q : Int → Int → Int → Int)
    (hP : ∀ s t, P s t = f0 * s^8 + f1 * s^7 * t + f2 * s^6 * t^2 + f3 * s^5 * t^3 + f4 * s^4 * t^4
      + f5 * s^3 * t^5 + f6 * s^2 * t^6 + f7 * s * t^7 + f8 * t^8)
    (hQ : ∀ a b c, Q a b c = m0 * a^4 + m1 * (4*a^3*b) + m2 * (6*a^2*b^2 + 4*a^3*c)
      + m3 * (4*a*b^3 + 12*a^2*b*c) + m4 * (b^4 + 12*a*b^2*c + 6*a^2*c^2) + m5 * (4*b^3*c + 12*a*b*c^2)
      + m6 * (6*b^2*c^2 + 4*a*c^3) + m7 * (4*b*c^3) + m8 * c^4)
    (hcvx : ∀ s t x y, 2 * P s t ≤ P (s+x) (t+y) + P (s-x) (t-y))
    (hdual : ∀ a b c, 0 ≤ Q a b c)
    (a b c k : Int) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hd : b*b - 4*(a*c) = k*k ∨ b*b - 4*(a*c) = -(k*k)) (h0 : Q a b c = 0) :
    0 ≤ m0*f0 + m1*f1 + m2*f2 + m3*f3 + m4*f4 + m5*f5 + m6*f6 + m7*f7 + m8*f8 := by
  have eP : ∀ s t, P s t = oct (nth [f0, f1, f2, f3, f4, f5, f6, f7, f8]) s t := fun s t => by
    rw [hP, oct_pow]; rfl
  have eQ : ∀ a b c, Q a b c = G (nth [m0, m1, m2, m3, m4, m5, m6, m7, m8]) a b c := fun a b c => by
    rw [hQ, G_pow]; rfl
  have := octic38_core (nth [m0, m1, m2, m3, m4, m5, m6, m7, m8]) (nth [f0, f1, f2, f3, f4, f5, f6, f7, f8])
    (fun a b c => by rw [← eQ]; exact hdual a b c)
    (fun s t x y => by rw [← eP, ← eP, ← eP]; exact hcvx s t x y) a b c k (by rw [← eQ]; exact h0) hne hd
  rw [L_eq] at this; exact this

theorem pin_def (m0 m1 m2 m3 m4 m5 m6 m7 m8 : Int)
    (hdual : ∀ a b c : Int, 0 ≤ m0 * a^4 + m1 * (4*a^3*b) + m2 * (6*a^2*b^2 + 4*a^3*c)
      + m3 * (4*a*b^3 + 12*a^2*b*c) + m4 * (b^4 + 12*a*b^2*c + 6*a^2*c^2) + m5 * (4*b^3*c + 12*a*b*c^2)
      + m6 * (6*b^2*c^2 + 4*a*c^3) + m7 * (4*b*c^3) + m8 * c^4)
    (h0 : m0 + 4 * m2 + 6 * m4 + 4 * m6 + m8 = 0) :
    m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0 ∧ m5 = 0 ∧ m6 = 0 ∧ m7 = 0 ∧ m8 = 0 := by
  have h := dual_def (m := nth [m0, m1, m2, m3, m4, m5, m6, m7, m8])
    (fun a b c => by rw [G_pow]; exact hdual a b c) (by
      rw [G101]
      show m0 * 1 + m1 * 0 + m2 * 4 + m3 * 0 + m4 * 6 + m5 * 0 + m6 * 4 + m7 * 0 + m8 * 1 = 0
      refine Eq.trans ?_ h0; zr [m0, m1, m2, m3, m4, m5, m6, m7, m8])
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)⟩

theorem pin_rank1 (m1 m2 m3 m4 m5 m6 m7 m8 : Int)
    (hdual : ∀ a b c : Int, 0 ≤ 0 * a^4 + m1 * (4*a^3*b) + m2 * (6*a^2*b^2 + 4*a^3*c)
      + m3 * (4*a*b^3 + 12*a^2*b*c) + m4 * (b^4 + 12*a*b^2*c + 6*a^2*c^2) + m5 * (4*b^3*c + 12*a*b*c^2)
      + m6 * (6*b^2*c^2 + 4*a*c^3) + m7 * (4*b*c^3) + m8 * c^4) :
    m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0 ∧ m5 = 0 ∧ m6 = 0 ∧ m7 = 0 ∧ 0 ≤ m8 := by
  have h := dual_rank1 (m := nth [0, m1, m2, m3, m4, m5, m6, m7, m8])
    (fun a b c => by rw [G_pow]; exact hdual a b c) (by
      rw [G_eq]
      show 0 * _ + m1 * _ + m2 * _ + m3 * _ + m4 * _ + m5 * _ + m6 * _ + m7 * _ + m8 * _ = 0
      zr [m1, m2, m3, m4, m5, m6, m7, m8])
  exact h.2

theorem pin_fnc (N : Nat) (l : List (Int × Int × Int)) :
    ¬ ∀ s t : Int, Int.ofNat (N+1) * (s^6 * (2*s - 3*t)^2)
      = lsum (fun q => (q.1 * s^2 + q.2.1 * (s*t) + q.2.2 * t^2)^4) l := by
  intro h
  refine fnc_not_sum4 N l (oct_inj (fun s t => ?_))
  have e1 : oct (fun j => Int.ofNat (N+1) * fnc j) s t = Int.ofNat (N+1) * oct fnc s t := by
    show sumN 9 (fun j => Int.ofNat (N+1) * fnc j * s^(8-j) * t^j) = _ * sumN 9 _
    rw [← sN_mul]; refine sN_congr' (fun j => ?_)
    rw [ExactArithmetic.zmul_assoc, ExactArithmetic.zmul_assoc, ExactArithmetic.zmul_assoc]
  have e2 : ∀ l, oct (sum4 l) s t = lsum (fun q => (q.1 * s^2 + q.2.1 * (s*t) + q.2.2 * t^2)^4) l := by
    intro l
    induction l with
    | nil =>
      show sumN 9 (fun j => 0 * s^(8-j) * t^j) = 0
      rw [sN_congr' (fun j => by
        show 0 * s^(8-j) * t^j = 0; rw [ExactArithmetic.zzero_mul, ExactArithmetic.zzero_mul]), sN_zero]
    | cons q l ih =>
      obtain ⟨a, b, c⟩ := q
      show sumN 9 (fun j => (q4 a b c j + sum4 l j) * s^(8-j) * t^j) = (a * s^2 + b * (s*t) + c * t^2)^4 + lsum _ l
      rw [← q4_value, ← ih]
      show _ = sumN 9 _ + sumN 9 _
      rw [← sN_add]; refine sN_congr' (fun j => ?_)
      rw [ExactArithmetic.zadd_mul, ExactArithmetic.zadd_mul]
  rw [e1, fnc_value, e2]; exact h s t

theorem pin_indef : ∀ m0 m1 m2 f0 f1 f2 : Int, 0 ≤ m0 → 0 ≤ m2 → 0 ≤ f0 → 0 ≤ f2 →
    2 * m1^2 ≤ 3 * m0 * m2 → 7 * f1^2 ≤ 16 * f0 * f2 → 0 ≤ m0 * f0 + m1 * f1 + m2 * f2 := pillar1.1

theorem pin_mink : ∀ a b c d : Int,
    (a*c - b*d)^2 - (a^2 - b^2)*(c^2 - d^2) = (a*d - b*c)^2 ∧ 0 ≤ (a*d - b*c)^2 := pillar4.1

end Octic
