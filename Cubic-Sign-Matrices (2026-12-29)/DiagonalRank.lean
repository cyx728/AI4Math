import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic

theorem OG.S7e6b90843f2fc35b49923f3541110c54 : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ) (d : Fin 6 → ℂ), (∀ i, d i ≠ 0) → (Matrix.diagonal d * M).rank = M.rank := by
  intro M d hd
  apply Matrix.rank_mul_eq_right_of_det_ne_zero
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
