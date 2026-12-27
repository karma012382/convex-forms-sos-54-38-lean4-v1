import Quartic.Base
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (zadd_zero zzero_add zmul_zero zzero_mul zmul_one)

variable {n : Nat} {T : Tensor n}

noncomputable def S0 (T : Tensor n) (a σ : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j =>
    if i.val < j.val then (if σ i = σ j then T i i j j * (a i)^2 * (a j)^2 else 0) else 0

noncomputable def C0 (T : Tensor n) (a σ : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j =>
    if i.val < j.val then (if σ i = σ j then 0 else T i i j j * (a i)^2 * (a j)^2) else 0

theorem sym_b (hT : Sym4 T) (i j : Fin n) : T i i j j = T j j i i := by
  rw [hT.2.1 i i j j, hT.1 i j i j, hT.2.2 j i i j, hT.2.1 j i j i]

theorem lt_congr {f g : Fin n → Fin n → Int} (h : ∀ i j, f i j = g i j) :
    sumF n (fun i => sumF n (fun j => if i.val < j.val then f i j else 0))
      = sumF n (fun i => sumF n (fun j => if i.val < j.val then g i j else 0)) :=
  sum_congr2 (fun i j => by rw [h])

theorem lt_add (f g : Fin n → Fin n → Int) :
    sumF n (fun i => sumF n (fun j => if i.val < j.val then f i j + g i j else 0))
      = sumF n (fun i => sumF n (fun j => if i.val < j.val then f i j else 0))
        + sumF n (fun i => sumF n (fun j => if i.val < j.val then g i j else 0)) := by
  rw [← sum_add2]
  refine sum_congr2 (fun i j => ?_)
  by_cases h : i.val < j.val
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; rfl

theorem lt_mul (c : Int) (f : Fin n → Fin n → Int) :
    sumF n (fun i => sumF n (fun j => if i.val < j.val then c * f i j else 0))
      = c * sumF n (fun i => sumF n (fun j => if i.val < j.val then f i j else 0)) := by
  rw [← sum_mul2]
  refine sum_congr2 (fun i j => ?_)
  by_cases h : i.val < j.val
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, zmul_zero]

theorem sign_sq {σ : Fin n → Int} (hσ : IsSign σ) (i : Fin n) : σ i * σ i = 1 := by
  cases hσ i with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem TAA_eq (hT : Sym4 T) (a : Fin n → Int) {σ : Fin n → Int} (hσ : IsSign σ) :
    TAA T a σ = D T a + S T a σ - C T a σ := by
  have h1 := sum_sym (fun i j : Fin n => T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2))
    (fun i j => by
      show T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2)
        = T j j i i * (σ j * (a j)^2) * (σ i * (a i)^2)
      rw [sym_b hT i j]
      generalize T j j i i = t; generalize (a i)^2 = x; generalize (a j)^2 = y
      generalize σ i = s; generalize σ j = r
      zr [t, x, y, s, r])
  have h2 : sumF n (fun i => T i i i i * (σ i * (a i)^2) * (σ i * (a i)^2)) = D T a :=
    sum_congr (fun i => by
      show T i i i i * (σ i * (a i)^2) * (σ i * (a i)^2) = T i i i i * ((a i)^2)^2
      rw [p2 ((a i)^2)]
      have e : T i i i i * (σ i * (a i)^2) * (σ i * (a i)^2)
          = (σ i * σ i) * (T i i i i * ((a i)^2 * (a i)^2)) := by
        generalize T i i i i = t; generalize (a i)^2 = x; generalize σ i = s
        zr [t, x, s]
      rw [e, sign_sq hσ, Int.one_mul])
  have h3 : ∀ i j : Fin n, T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2)
      = (if σ i = σ j then T i i j j * (a i)^2 * (a j)^2 else 0)
        + (-1) * (if σ i = σ j then 0 else T i i j j * (a i)^2 * (a j)^2) := by
    intro i j
    generalize T i i j j = t; generalize (a i)^2 = x; generalize (a j)^2 = y
    cases hσ i with
    | inl hi => cases hσ j with
      | inl hj => rw [hi, hj, ite_eq_left rfl, ite_eq_left rfl]; zr [t, x, y]
      | inr hj =>
        rw [hi, hj, ite_eq_right (by decide), ite_eq_right (by decide)]; zr [t, x, y]
    | inr hi => cases hσ j with
      | inl hj =>
        rw [hi, hj, ite_eq_right (by decide), ite_eq_right (by decide)]; zr [t, x, y]
      | inr hj => rw [hi, hj, ite_eq_left rfl, ite_eq_left rfl]; zr [t, x, y]
  show sumF n (fun i => sumF n (fun j => T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2))) = _
  rw [h1, h2, lt_congr h3, lt_add, lt_mul]
  show D T a + 2 * (S0 T a σ + (-1) * C0 T a σ) = D T a + 2 * S0 T a σ - 2 * C0 T a σ
  generalize D T a = d; generalize S0 T a σ = s; generalize C0 T a σ = c
  zr [d, s, c]

theorem TBB_eq (hT : Sym4 T) (a σ : Fin n → Int) :
    sumF n (fun i => sumF n (fun j => T i i j j * (a i)^2 * (a j)^2))
      = D T a + S T a σ + C T a σ := by
  have h1 := sum_sym (fun i j : Fin n => T i i j j * (a i)^2 * (a j)^2)
    (fun i j => by
      show T i i j j * (a i)^2 * (a j)^2 = T j j i i * (a j)^2 * (a i)^2
      rw [sym_b hT i j]
      generalize T j j i i = t; generalize (a i)^2 = x; generalize (a j)^2 = y
      zr [t, x, y])
  have h2 : sumF n (fun i => T i i i i * (a i)^2 * (a i)^2) = D T a :=
    sum_congr (fun i => by
      show T i i i i * (a i)^2 * (a i)^2 = T i i i i * ((a i)^2)^2
      rw [p2 ((a i)^2), ExactArithmetic.zmul_assoc])
  have h3 : ∀ i j : Fin n, T i i j j * (a i)^2 * (a j)^2
      = (if σ i = σ j then T i i j j * (a i)^2 * (a j)^2 else 0)
        + (if σ i = σ j then 0 else T i i j j * (a i)^2 * (a j)^2) := by
    intro i j
    by_cases h : σ i = σ j
    · rw [ite_eq_left h, ite_eq_left h, zadd_zero]
    · rw [ite_eq_right h, ite_eq_right h, zzero_add]
  rw [h1, h2, lt_congr h3, lt_add]
  show D T a + 2 * (S0 T a σ + C0 T a σ) = D T a + 2 * S0 T a σ + 2 * C0 T a σ
  generalize D T a = d; generalize S0 T a σ = s; generalize C0 T a σ = c
  zr [d, s, c]

theorem TIA2_eq (hT : Sym4 T) (a σ : Fin n → Int) :
    TIA2 T a = D T a + S T a σ + C T a σ + W T a := by
  apply eq_of_two_mul
  have e4 : ∀ x : Int, x^4 = x^2 * x^2 := fun x => by rw [p4, p2]

  have h0 : 2 * TIA2 T a = sumF n (fun i => sumF n (fun j =>
      T i i j j * ((a i)^2 * (a i)^2 + (a j)^2 * (a j)^2))) := by
    have hs : TIA2 T a = sumF n (fun i => sumF n (fun j => T i i j j * ((a i)^2 * (a i)^2))) := by
      show sumF n (fun i => sumF n (fun j => T i i j j * (a j)^4)) = _
      rw [sum_swap]
      exact sum_congr2 (fun j i => by rw [e4, sym_b hT])
    have ht : TIA2 T a = sumF n (fun i => sumF n (fun j => T i i j j * ((a j)^2 * (a j)^2))) :=
      sum_congr2 (fun i j => by rw [e4])
    have : 2 * TIA2 T a = TIA2 T a + TIA2 T a := by
      generalize TIA2 T a = z; zr [z]
    rw [this]
    conv => lhs; arg 1; rw [hs]
    rw [ht, ← sum_add2]
    exact sum_congr2 (fun i j => (ExactArithmetic.zmul_add _ _ _).symm)
  have h1 := sum_sym (fun i j : Fin n => T i i j j * ((a i)^2 * (a i)^2 + (a j)^2 * (a j)^2))
    (fun i j => by
      show T i i j j * ((a i)^2 * (a i)^2 + (a j)^2 * (a j)^2)
        = T j j i i * ((a j)^2 * (a j)^2 + (a i)^2 * (a i)^2)
      rw [sym_b hT i j, ExactArithmetic.zadd_comm])
  have hB := TBB_eq hT a σ
  have h1' := sum_sym (fun i j : Fin n => T i i j j * (a i)^2 * (a j)^2)
    (fun i j => by
      show T i i j j * (a i)^2 * (a j)^2 = T j j i i * (a j)^2 * (a i)^2
      rw [sym_b hT i j]
      generalize T j j i i = t; generalize (a i)^2 = x; generalize (a j)^2 = y
      zr [t, x, y])
  rw [h1'] at hB
  have h2 : sumF n (fun i => T i i i i * ((a i)^2 * (a i)^2 + (a i)^2 * (a i)^2))
      = 2 * D T a := by
    show _ = 2 * sumF n (fun i => T i i i i * ((a i)^2)^2)
    rw [← sum_mul]
    exact sum_congr (fun i => by
      rw [p2 ((a i)^2)]
      generalize T i i i i = t; generalize (a i)^2 = x; zr [t, x])
  have h2' : sumF n (fun i => T i i i i * (a i)^2 * (a i)^2) = D T a :=
    sum_congr (fun i => by
      show T i i i i * (a i)^2 * (a i)^2 = T i i i i * ((a i)^2)^2
      rw [p2 ((a i)^2), ExactArithmetic.zmul_assoc])
  have h3 : ∀ i j : Fin n, T i i j j * ((a i)^2 * (a i)^2 + (a j)^2 * (a j)^2)
      = T i i j j * ((a i)^2 - (a j)^2)^2 + 2 * (T i i j j * (a i)^2 * (a j)^2) := by
    intro i j
    rw [p2 ((a i)^2 - (a j)^2)]
    generalize T i i j j = t; generalize (a i)^2 = x; generalize (a j)^2 = y
    zr [t, x, y]
  rw [h0, h1, h2, lt_congr h3, lt_add, lt_mul]
  rw [h2'] at hB
  show 2 * D T a + 2 * (W T a + 2 * _) = _
  revert hB
  generalize sumF n (fun i => sumF n (fun j =>
    if i.val < j.val then T i i j j * (a i)^2 * (a j)^2 else 0)) = z
  generalize D T a = d; generalize S T a σ = s; generalize C T a σ = c; generalize W T a = w
  intro hB
  have e : 2 * d + 2 * (w + 2 * z) = 2 * (d + 2 * z) + 2 * w := by zr [d, w, z]
  rw [e, hB]
  zr [d, s, c, w]

end Quartic
