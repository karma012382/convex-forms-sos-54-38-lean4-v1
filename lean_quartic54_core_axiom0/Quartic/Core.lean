import Quartic.SignAvg
import Quartic.Pair
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (zadd_zero zzero_add zmul_zero zzero_mul zmul_one zmul_assoc)

variable {n : Nat} {T : Tensor n}

theorem coreSum_eq (α β : Int) (T : Tensor n) (a σ : Fin n → Int) :
    coreSum α β T a σ = α * TAA T a σ + β * TIA2 T a := by
  show _ = α * sumF n (fun i => sumF n fun j => T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2))
    + β * sumF n (fun i => sumF n fun j => T i i j j * (a j)^4)
  rw [← sum_mul2, ← sum_mul2, ← sum_add2]
  exact sum_congr2 (fun i j => by
    show T i i j j * (α * σ i * σ j * (a i)^2 * (a j)^2 + β * (a j)^4) = _
    generalize T i i j j = t; generalize (a i)^2 = x; generalize (a j)^2 = y
    generalize (a j)^4 = z; generalize σ i = s; generalize σ j = r
    zr [t, x, y, z, s, r, α, β])

theorem W_nn (hC : Conv T) (a : Fin n → Int) : 0 ≤ W T a :=
  sum_nonneg (fun i => sum_nonneg (fun j => by
    by_cases h : i.val < j.val
    · rw [ite_eq_left h, p2]; exact nn_mul (diag_nonneg hC i j) (nn_sq _)
    · rw [ite_eq_right h]; exact nn_zero))

theorem combine_gen (hT : Sym4 T) (a : Fin n → Int) {σ : Fin n → Int} (hσ : IsSign σ)
    (K L : Int) :
    (2 * K + L) * TAA T a σ + (K - L) * TIA2 T a
      = K * (D T a + 3 * S T a σ - C T a σ) + 2 * (K * D T a - L * C T a σ) + (K - L) * W T a := by
  rw [TAA_eq hT a hσ, TIA2_eq hT a σ]
  generalize D T a = d; generalize S T a σ = s; generalize C T a σ = c; generalize W T a = w
  zr [d, s, c, w, K, L]

theorem combine (hT : Sym4 T) (a : Fin n → Int) {σ : Fin n → Int} (hσ : IsSign σ) :
    118 * TAA T a σ + 29 * TIA2 T a
      = 49 * (D T a + 3 * S T a σ - C T a σ) + 2 * (49 * D T a - 20 * C T a σ) + 29 * W T a := by
  rw [TAA_eq hT a hσ, TIA2_eq hT a σ]
  generalize D T a = d; generalize S T a σ = s; generalize C T a σ = c; generalize W T a = w
  zr [d, s, c, w]

theorem core_gen (hT : Sym4 T) (hC : Conv T) (a : Fin n → Int) {σ : Fin n → Int}
    (hσ : IsSign σ) {K L : Int} (hK : 0 ≤ K) (hKL : L ≤ K) (h : L * C T a σ ≤ K * D T a) :
    0 ≤ coreSum (2 * K + L) (K - L) T a σ := by
  rw [coreSum_eq, combine_gen hT a hσ]
  exact nn_add (nn_add (nn_mul hK (row_one hT hC a hσ)) (nn_mul (nn_nat 2) (nn_of_le h)))
    (nn_mul (nn_of_le hKL) (W_nn hC a))

theorem table5 : ∀ s t : Nat, s + t = 5 → ∃ p q : Nat,
    (20 : Int) * Int.ofNat t * (Int.ofNat (p+1))^2 ≤ 49 * (Int.ofNat (q+1))^2 ∧
    (20 : Int) * Int.ofNat s * (Int.ofNat (q+1))^2 ≤ 49 * (Int.ofNat (p+1))^2
  | s, 0, h => by have e : s = 5 := h; subst e; exact ⟨2, 1, by decide, by decide⟩
  | s, 1, h => by have e : s = 4 := Nat.succ.inj h; subst e; exact ⟨2, 1, by decide, by decide⟩
  | s, 2, h => by
    have e : s = 3 := Nat.succ.inj (Nat.succ.inj h); subst e
    exact ⟨82, 74, by decide, by decide⟩
  | s, 3, h => by
    have e : s = 2 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)); subst e
    exact ⟨74, 82, by decide, by decide⟩
  | s, 4, h => by
    have e : s = 1 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))); subst e
    exact ⟨1, 2, by decide, by decide⟩
  | s, 5, h => by
    have e : s = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
    subst e
    exact ⟨1, 2, by decide, by decide⟩
  | s, t+6, h => by
    have e : s + t + 1 = 0 :=
      Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
    exact Nat.noConfusion e

theorem C20_le_D49 {T : Tensor 5} (hT : Sym4 T) (hC : Conv T) (a : Fin 5 → Int)
    {σ : Fin 5 → Int} (hσ : IsSign σ) : 20 * C T a σ ≤ 49 * D T a := by
  obtain ⟨s, t, hs, ht, hst⟩ := counts σ
  obtain ⟨p, q, h1, h2⟩ := table5 s t hst
  exact scale hT hC a hσ hs ht (nn_nat 20) p q h1 h2

theorem core_ineq_5 (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int) (hT : Sym4 T) (hC : Conv T)
    (a σ : Fin 5 → Int) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 ≤ sumF 5 fun i => sumF 5 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 29 * (a j)^4) :=
  core_gen hT hC a hσ (K := 49) (L := 20) (nn_nat 49) (le_of_nn (nn_nat 29))
    (C20_le_D49 hT hC a hσ)

end Quartic
