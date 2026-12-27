import Quartic.Core
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic
open ExactArithmetic (zadd_zero zzero_add zmul_zero zzero_mul)

variable {n : Nat}

def CoreIneq (α β : Int) (n : Nat) : Prop :=
  ∀ T : Tensor n, Sym4 T → Conv T → ∀ a σ : Fin n → Int, IsSign σ → 0 ≤ coreSum α β T a σ

noncomputable def consG {A : Type} (e : A) (f : Fin n → A) : Fin (n+1) → A
  | ⟨0, _⟩ => e
  | ⟨k+1, h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

noncomputable def pad1 (T : Tensor n) : Tensor (n+1) :=
  consG (fun _ _ _ => 0) fun i => consG (fun _ _ => 0) fun j => consG (fun _ => 0) fun k =>
    consG 0 fun l => T i j k l

theorem pad1_sym {T : Tensor n} (hT : Sym4 T) : Sym4 (pad1 T) := by
  obtain ⟨s1, s2, s3⟩ := hT
  refine ⟨?_, ?_, ?_⟩ <;>
    intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ <;>
    cases i <;> cases j <;> cases k <;> cases l <;>
    first
      | rfl
      | exact s1 _ _ _ _
      | exact s2 _ _ _ _
      | exact s3 _ _ _ _

theorem zero4 (a b c d : Int) : 0 * a * b * c * d = 0 := by zr [a, b, c, d]

theorem h4_pad1 (T : Tensor n) (x y : Fin (n+1) → Int) :
    h4 (pad1 T) x y = h4 T (fun i => x i.succ) (fun i => y i.succ) := by
  have h0 : ∀ j k l : Fin (n+1), ∀ h, pad1 T ⟨0, h⟩ j k l * x ⟨0, h⟩ * x j * y k * y l = 0 :=
    fun j k l h => zero4 _ _ _ _
  have h1 : ∀ (i : Fin n) (k l : Fin (n+1)) (h),
      pad1 T i.succ ⟨0, h⟩ k l * x i.succ * x ⟨0, h⟩ * y k * y l = 0 :=
    fun i k l h => zero4 _ _ _ _
  have h2 : ∀ (i j : Fin n) (l : Fin (n+1)) (h),
      pad1 T i.succ j.succ ⟨0, h⟩ l * x i.succ * x j.succ * y ⟨0, h⟩ * y l = 0 :=
    fun i j l h => zero4 _ _ _ _
  have h3 : ∀ (i j k : Fin n) (h),
      pad1 T i.succ j.succ k.succ ⟨0, h⟩ * x i.succ * x j.succ * y k.succ * y ⟨0, h⟩ = 0 :=
    fun i j k h => zero4 _ _ _ _
  show sumF (n+1) (fun j => sumF (n+1) fun k => sumF (n+1) fun l =>
      pad1 T ⟨0, _⟩ j k l * x ⟨0, _⟩ * x j * y k * y l) + sumF n _ = _
  rw [sum_eq_zero (fun j => sum_eq_zero fun k => sum_eq_zero fun l => h0 j k l _), zzero_add]
  refine sum_congr fun i => ?_
  show sumF (n+1) (fun k => sumF (n+1) fun l =>
      pad1 T i.succ ⟨0, _⟩ k l * x i.succ * x ⟨0, _⟩ * y k * y l) + sumF n _ = _
  rw [sum_eq_zero (fun k => sum_eq_zero fun l => h1 i k l _), zzero_add]
  refine sum_congr fun j => ?_
  show sumF (n+1) (fun l =>
      pad1 T i.succ j.succ ⟨0, _⟩ l * x i.succ * x j.succ * y ⟨0, _⟩ * y l) + sumF n _ = _
  rw [sum_eq_zero (fun l => h2 i j l _), zzero_add]
  refine sum_congr fun k => ?_
  show pad1 T i.succ j.succ k.succ ⟨0, _⟩ * x i.succ * x j.succ * y k.succ * y ⟨0, _⟩
    + sumF n _ = _
  rw [h3 i j k _, zzero_add]
  rfl

theorem pad1_conv {T : Tensor n} (hC : Conv T) : Conv (pad1 T) := fun x y => by
  rw [h4_pad1]; exact hC _ _

theorem cons_sign {σ : Fin n → Int} (hσ : IsSign σ) : IsSign (cons 1 σ) := by
  intro ⟨i, hi⟩
  cases i with
  | zero => exact Or.inl rfl
  | succ i => exact hσ ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem coreSum_pad1 (α β : Int) (T : Tensor n) (a σ : Fin n → Int) :
    coreSum α β (pad1 T) (cons 0 a) (cons 1 σ) = coreSum α β T a σ := by
  have h0 : ∀ (j : Fin (n+1)) (h) (z : Int), pad1 T ⟨0, h⟩ ⟨0, h⟩ j j * z = 0 :=
    fun j h z => zzero_mul z
  have h1 : ∀ (i : Fin n) (h) (z : Int), pad1 T i.succ i.succ ⟨0, h⟩ ⟨0, h⟩ * z = 0 :=
    fun i h z => zzero_mul z
  show sumF (n+1) (fun j => pad1 T ⟨0, _⟩ ⟨0, _⟩ j j * _) + sumF n _ = _
  rw [sum_eq_zero (fun j => h0 j _ _), zzero_add]
  refine sum_congr fun i => ?_
  show pad1 T i.succ i.succ ⟨0, _⟩ ⟨0, _⟩ * _ + sumF n _ = _
  rw [h1 i _ _, zzero_add]
  rfl

theorem core_pad {α β : Int} (h : CoreIneq α β (n+1)) : CoreIneq α β n := by
  intro T hT hC a σ hσ
  have := h (pad1 T) (pad1_sym hT) (pad1_conv hC) (cons 0 a) (cons 1 σ) (cons_sign hσ)
  rw [coreSum_pad1] at this
  exact this

theorem coreIneq_5 : CoreIneq 118 29 5 := fun T hT hC a σ hσ => core_ineq_5 T hT hC a σ hσ

theorem core_ineq_4 (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Int) (hT : Sym4 T) (hC : Conv T)
    (a σ : Fin 4 → Int) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 ≤ sumF 4 fun i => sumF 4 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 29 * (a j)^4) :=
  core_pad coreIneq_5 T hT hC a σ hσ

theorem core_ineq_3 (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Int) (hT : Sym4 T) (hC : Conv T)
    (a σ : Fin 3 → Int) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 ≤ sumF 3 fun i => sumF 3 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 29 * (a j)^4) :=
  core_pad (core_pad coreIneq_5) T hT hC a σ hσ

theorem core_ineq_2 (T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Int) (hT : Sym4 T) (hC : Conv T)
    (a σ : Fin 2 → Int) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 ≤ sumF 2 fun i => sumF 2 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 29 * (a j)^4) :=
  core_pad (core_pad (core_pad coreIneq_5)) T hT hC a σ hσ

theorem core_ineq_1 (T : Fin 1 → Fin 1 → Fin 1 → Fin 1 → Int) (hT : Sym4 T) (hC : Conv T)
    (a σ : Fin 1 → Int) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 ≤ sumF 1 fun i => sumF 1 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 29 * (a j)^4) :=
  core_pad (core_pad (core_pad (core_pad coreIneq_5))) T hT hC a σ hσ

noncomputable def eqv : (n : Nat) → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 1
  | n+1, ε, v => (if ε ⟨0, Nat.succ_pos n⟩ = v ⟨0, Nat.succ_pos n⟩ then 1 else 0)
      * eqv n (fun i => ε i.succ) (fun i => v i.succ)

theorem sgnSum_once : ∀ (n : Nat) (v : Fin n → Int), IsSign v →
    sgnSum n (fun ε => eqv n ε v) = 1
  | 0, _, _ => rfl
  | n+1, v, hv => by
    show sgnSum n (fun ε => (if 1 = v ⟨0, _⟩ then 1 else 0) * eqv n ε (fun i => v i.succ))
      + sgnSum n (fun ε => (if -1 = v ⟨0, _⟩ then 1 else 0) * eqv n ε (fun i => v i.succ)) = 1
    have ih := sgnSum_once n (fun i => v i.succ) (fun i => hv i.succ)
    cases hv ⟨0, Nat.succ_pos n⟩ with
    | inl h =>
      rw [h, ite_eq_left rfl, ite_eq_right (by decide),
        sgn_congr (G := fun ε => eqv n ε (fun i => v i.succ)) (fun ε _ => Int.one_mul _), ih,
        sgn_congr (G := fun _ => 0) (fun ε _ => zzero_mul _), sgn_zero]; rfl
    | inr h =>
      rw [h, ite_eq_left rfl, ite_eq_right (by decide),
        sgn_congr (G := fun _ => 0) (fun ε _ => zzero_mul _), sgn_zero,
        sgn_congr (G := fun ε => eqv n ε (fun i => v i.succ)) (fun ε _ => Int.one_mul _), ih]; rfl

end Quartic
