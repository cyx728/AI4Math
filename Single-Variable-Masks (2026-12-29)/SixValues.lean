import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1600000

theorem OG.S404b788c5782b0c815ba70a83991109e : open MvPolynomial in
let M : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 6) ℚ) :=
  Matrix.of ![![X 0, X 0, X 4, X 0, 0], ![X 1, X 4, 0, X 0, X 5], ![X 1, X 4, X 1, X 0, 0],
    ![X 0, X 1, X 4, X 4, 0], ![X 3, X 3, 0, X 3, X 2]]
∀ i : Fin 6, ((M.map (eval (fun k => if k = i then (0 : ℚ) else 1))).det ≠ 0 ↔ (i = 0 ∨ i = 1 ∨ i = 4)) := by
  intro M i
  have values :
      (M.map (MvPolynomial.eval (fun k => if k = i then (0 : ℚ) else 1))).det =
        (![-1,-1,0,0,1,0] : Fin 6 → ℚ) i := by
    simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
      Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
    norm_num [M, Matrix.map_apply, Fin.succAbove, MvPolynomial.eval_X]
    fin_cases i <;> norm_num
  rw [values]
  fin_cases i <;> norm_num
