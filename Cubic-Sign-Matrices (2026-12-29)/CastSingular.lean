import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic

theorem OG.Se3d09f0edb0b045f9510cd168d3e4dc5 : ∀ S : Matrix (Fin 6) (Fin 6) ℤ, (S.map (Int.cast : ℤ → ℂ)).rank ≤ 4 → S.det = 0 := by
  intro S hs
  by_contra h
  have hc : (S.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast h
  have hr := Matrix.rank_of_det_ne_zero hc
  rw [hr, Fintype.card_fin] at hs
  exact (by decide : ¬ (6 : ℕ) ≤ 4) hs
