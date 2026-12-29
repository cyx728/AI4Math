import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- An independent sharpness witness for the order-two bound.
   All indices are zero-based. Unmarked support cells have exponent zero. -/
namespace OrderTwoExample
open Polynomial

set_option maxHeartbeats 2000000

noncomputable def A : Matrix (Fin 6) (Fin 6) ℤ[X] :=
  Matrix.of ![![X,0,1,X,0,0], ![1,X,0,1,0,0],
    ![0,0,1,0,X,X], ![0,0,X,1,0,1], ![X,1,0,0,X,0], ![0,X,0,0,1,1]]

noncomputable def D (k l : Fin 6) : ℤ[X] :=
  (A.submatrix ![0,1,3,5,k] ![2,1,5,4,l]).det

noncomputable def Q : ℤ[X] := -((X - 1)^2)

lemma values :
    D 2 0 = 0 ∧ D 2 3 = 0 ∧
    D 4 0 = (X + 1)^2 * Q ∧ D 4 3 = (X + 1)^2 * Q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    unfold D
    simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
      Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
    norm_num [A, Q, Fin.succAbove]
  all_goals ring

theorem exactOrder :
    ((X + 1)^2 ∣ D 2 0) ∧ ((X + 1)^2 ∣ D 2 3) ∧
    ((X + 1)^2 ∣ D 4 0) ∧ ((X + 1)^2 ∣ D 4 3) ∧ ¬ ((X + 1)^3 ∣ D 4 0) := by
  obtain ⟨h20, h23, h40, h43⟩ := values
  rw [h20, h23, h40, h43]
  refine ⟨dvd_zero _, dvd_zero _, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
  rintro ⟨g, hg⟩
  have hn : (X + 1 : ℤ[X]) ≠ 0 := by
    intro he
    have h := congrArg (eval (0 : ℤ)) he
    norm_num at h
  rw [show (X + 1 : ℤ[X]) ^ 3 = (X + 1)^2 * (X + 1) from pow_succ _ 2,
    mul_assoc] at hg
  have hQ := mul_left_cancel₀ (pow_ne_zero 2 hn) hg
  have hz := congrArg (eval (-1 : ℤ)) hQ
  norm_num [Q, eval_mul, eval_sub, eval_add, eval_neg, eval_pow] at hz

end OrderTwoExample
