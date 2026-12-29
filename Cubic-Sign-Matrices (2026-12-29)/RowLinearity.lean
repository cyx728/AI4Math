import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic

theorem OG.S2dc44ec83a8a62a11526de7ef634f842 : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) (u v w : Fin 6 → ℂ) (a b c : ℂ), (M.updateRow i (a • u + b • v + c • w)).det = a * (M.updateRow i u).det + b * (M.updateRow i v).det + c * (M.updateRow i w).det := by
  intro M i u v w a b c
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
