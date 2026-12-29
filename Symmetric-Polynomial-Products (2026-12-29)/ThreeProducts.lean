import Mathlib.Tactic.Ring

theorem OG.Sdeda985242516f503685aa14865fd36c : ∀ (x : Fin 4 → ℚ), x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 = x 1 * x 0 + x 2 * (x 0 + x 1) + x 3 * (x 0 + x 1 + x 2) := by
  intro x
  ring
