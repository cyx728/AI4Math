import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/- A complementary minor for the six-row phase construction. -/
namespace CubicSign

set_option maxHeartbeats 1200000

noncomputable def corner (z t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![t,1,1,1; 1,t,1,1; 1,1,t,1; t*z^2,t*z,t,t]

theorem corner_formula (z t : ℂ) :
    (corner z t).det = (t - 1)^2 * t * (t + 2 - (z^2 + z + 1)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [corner, Fin.succAbove]
  ring

theorem corner_ne (z t : ℂ) (hz : z^3 = 1) (ht : t = -1 ∨ t = 2) :
    (corner z t).det ≠ 0 := by
  have h : (z-1) * (z^2 + z + 1) = 0 := by linear_combination hz
  rw [corner_formula]
  rcases mul_eq_zero.mp h with h1 | h2
  · rw [sub_eq_zero.mp h1]
    rcases ht with rfl | rfl <;> norm_num
  · rw [h2]
    rcases ht with rfl | rfl <;> norm_num

theorem rank_from_corner (M : Matrix (Fin 6) (Fin 6) ℂ)
    (z t : ℂ) (hz : z^3 = 1) (ht : t = -1 ∨ t = 2)
    (h : M.submatrix ![0,1,2,3] ![0,1,2,5] = corner z t) :
    4 ≤ M.rank := by
  have b := Matrix.rank_submatrix_le M ![0,1,2,3] ![0,1,2,5]
  rw [h, Matrix.rank_of_det_ne_zero (corner_ne z t hz ht), Fintype.card_fin] at b
  exact b

end CubicSign
