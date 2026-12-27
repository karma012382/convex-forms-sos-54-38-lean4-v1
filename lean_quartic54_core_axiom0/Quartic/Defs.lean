set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic

noncomputable def sumF : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f ⟨0, Nat.succ_pos n⟩ + sumF n (fun i => f i.succ)

abbrev Tensor (n : Nat) := Fin n → Fin n → Fin n → Fin n → Int

def Sym4 {n : Nat} (T : Tensor n) : Prop :=
  (∀ i j k l, T i j k l = T j i k l) ∧
  (∀ i j k l, T i j k l = T i k j l) ∧
  (∀ i j k l, T i j k l = T i j l k)

noncomputable def h4 {n : Nat} (T : Tensor n) (x y : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j => sumF n fun k => sumF n fun l =>
    T i j k l * x i * x j * y k * y l

def Conv {n : Nat} (T : Tensor n) : Prop := ∀ x y : Fin n → Int, 0 ≤ h4 T x y

def IsSign {n : Nat} (σ : Fin n → Int) : Prop := ∀ i, σ i = 1 ∨ σ i = -1

noncomputable def coreSum {n : Nat} (α β : Int) (T : Tensor n) (a σ : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j =>
    T i i j j * (α * σ i * σ j * (a i)^2 * (a j)^2 + β * (a j)^4)

noncomputable def TAA {n : Nat} (T : Tensor n) (a σ : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j => T i i j j * (σ i * (a i)^2) * (σ j * (a j)^2)

noncomputable def TIA2 {n : Nat} (T : Tensor n) (a : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j => T i i j j * (a j)^4

noncomputable def D {n : Nat} (T : Tensor n) (a : Fin n → Int) : Int :=
  sumF n fun i => T i i i i * ((a i)^2)^2

noncomputable def S {n : Nat} (T : Tensor n) (a σ : Fin n → Int) : Int :=
  2 * sumF n fun i => sumF n fun j =>
    if i.val < j.val then (if σ i = σ j then T i i j j * (a i)^2 * (a j)^2 else 0) else 0

noncomputable def C {n : Nat} (T : Tensor n) (a σ : Fin n → Int) : Int :=
  2 * sumF n fun i => sumF n fun j =>
    if i.val < j.val then (if σ i = σ j then 0 else T i i j j * (a i)^2 * (a j)^2) else 0

noncomputable def W {n : Nat} (T : Tensor n) (a : Fin n → Int) : Int :=
  sumF n fun i => sumF n fun j =>
    if i.val < j.val then T i i j j * ((a i)^2 - (a j)^2)^2 else 0

noncomputable def cons {n : Nat} (e : Int) (f : Fin n → Int) : Fin (n+1) → Int
  | ⟨0, _⟩ => e
  | ⟨k+1, h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

noncomputable def nil0 : Fin 0 → Int := fun i => absurd i.isLt (Nat.not_lt_zero i.val)

noncomputable def sgnSum : (n : Nat) → ((Fin n → Int) → Int) → Int
  | 0, F => F nil0
  | n+1, F => sgnSum n (fun ε => F (cons 1 ε)) + sgnSum n (fun ε => F (cons (-1) ε))

end Quartic
