import Quartic.Main
set_option genInjectivity false
set_option genCtorIdx false

theorem Quartic.pin_sum5 (f : Fin 5 → Int) : Quartic.sumF 5 f
    = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩
      + (f ⟨4, by decide⟩ + 0)))) := rfl

theorem Quartic.pin_core5 (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int)
    (h12 : ∀ i j k l, T i j k l = T j i k l)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k)
    (hc : ∀ x y : Fin 5 → Int, 0 ≤ Quartic.sumF 5 fun i => Quartic.sumF 5 fun j =>
      Quartic.sumF 5 fun k => Quartic.sumF 5 fun l => T i j k l * x i * x j * y k * y l)
    (a σ : Fin 5 → Int) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 ≤ Quartic.sumF 5 fun i => Quartic.sumF 5 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 29 * (a j)^4) :=
  Quartic.core_ineq_5 T ⟨h12, h23, h34⟩ hc a σ hσ

theorem Quartic.pin_not28 : ∃ (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int) (a σ : Fin 5 → Int),
    (∀ i j k l, T i j k l = T j i k l) ∧ (∀ i j k l, T i j k l = T i k j l) ∧
    (∀ i j k l, T i j k l = T i j l k) ∧
    (∀ x y : Fin 5 → Int, 0 ≤ Quartic.sumF 5 fun i => Quartic.sumF 5 fun j =>
      Quartic.sumF 5 fun k => Quartic.sumF 5 fun l => T i j k l * x i * x j * y k * y l) ∧
    (∀ i, σ i = 1 ∨ σ i = -1) ∧
    (Quartic.sumF 5 fun i => Quartic.sumF 5 fun j =>
      T i i j j * (118 * σ i * σ j * (a i)^2 * (a j)^2 + 28 * (a j)^4)) = -50760 :=
  ⟨Quartic.T28, Quartic.ones, Quartic.bsgn 2, Quartic.sym_T28.1, Quartic.sym_T28.2.1, Quartic.sym_T28.2.2,
    Quartic.conv_T28, Quartic.bsgn_sign 2, by decide⟩

theorem Quartic.pin_sgn2 (F : Int → Int → Int) :
    Quartic.sgnSum 2 (fun ε => F (ε ⟨0, by decide⟩) (ε ⟨1, by decide⟩))
      = (F 1 1 + F 1 (-1)) + (F (-1) 1 + F (-1) (-1)) := rfl
