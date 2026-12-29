import Mathlib.Tactic.Ring

theorem OG.Sbebb855d4e6ec05e40e13c6e0040541d : ∀ (x : Fin 5 → ℚ), x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 0 * x 4 + x 1 * x 2 + x 1 * x 3 + x 1 * x 4 + x 2 * x 3 + x 2 * x 4 + x 3 * x 4 = x 1 * x 0 + x 2 * (x 0 + x 1) + x 3 * (x 0 + x 1 + x 2) + x 4 * (x 0 + x 1 + x 2 + x 3) := by
  intro x
  ring
