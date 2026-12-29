import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic

theorem OG.S88e367561ebb0590c31daca78a8e2aad : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ), M.rank ≤ 4 → ∀ (f g : Fin 5 → Fin 6), (M.submatrix f g).det = 0 := by
  intro M h f g
  by_contra hn
  have sub := (Matrix.rank_submatrix_le M f g).trans h
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at sub
  exact (by decide : ¬ (5 : ℕ) ≤ 4) sub
