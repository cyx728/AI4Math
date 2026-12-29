import Mathlib.Tactic.Ring

theorem OG.S7f672c9ca0a8b2538808ccb204397e94 : ∀ (x : Fin 4 → ℚ), 2 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3) = (x 0 + x 1 + x 2 + x 3) ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
  intro x
  ring
