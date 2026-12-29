import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

theorem OG.S2cecc34e108fd765fb6b74cd35b85d5b : ¬ ∃ (a b : Fin 3 → ℚ), ∀ (x : Fin 3 → ℚ), x 0 * x 1 + x 0 * x 2 + x 1 * x 2 = (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) * (b 0 * x 0 + b 1 * x 1 + b 2 * x 2) := by
  rintro ⟨a, b, h⟩
  have h0 := h ![1,0,0]
  have h1 := h ![0,1,0]
  have h2 := h ![0,0,1]
  have h01 := h ![1,1,0]
  have h02 := h ![1,0,1]
  have h12 := h ![0,1,1]
  norm_num at h0 h1 h2
  norm_num at h01 h02 h12
  rcases h0 with u | u <;>
    rcases h1 with v | v <;>
    rcases h2 with w | w <;>
    simp [u, v, w] at h01 h02 h12
