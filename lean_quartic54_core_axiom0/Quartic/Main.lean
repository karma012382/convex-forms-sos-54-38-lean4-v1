import Quartic.Sharp
set_option genInjectivity false
set_option genCtorIdx false
namespace Quartic

theorem quartic_core :
    (∀ n, n ≤ 5 → CoreIneq 118 29 n) ∧
    (∀ β, CoreIneq 118 β 5 ↔ 29 ≤ β) ∧
    ¬ CoreIneq 118 29 6 := by
  refine ⟨?_, best_integer_5, not_core_6⟩
  intro n hn
  match n, hn with
  | 5, _ => exact coreIneq_5
  | 4, _ => exact core_pad coreIneq_5
  | 3, _ => exact core_pad (core_pad coreIneq_5)
  | 2, _ => exact core_pad (core_pad (core_pad coreIneq_5))
  | 1, _ => exact core_pad (core_pad (core_pad (core_pad coreIneq_5)))
  | 0, _ => exact core_pad (core_pad (core_pad (core_pad (core_pad coreIneq_5))))
  | n+6, h => exact absurd h (fun h => Nat.not_succ_le_zero n
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))

end Quartic
