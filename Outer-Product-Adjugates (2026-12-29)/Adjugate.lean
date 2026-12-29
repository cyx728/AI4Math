import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

theorem OG.S7b283db131c58d3fcc3cec6172c1dcd3 :
    ∀ (K : Type) [Field K] (x y : Fin 3 → K), (Matrix.vecMulVec x y).adjugate = 0 := by
  intro K _ x y
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  ring
