import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Each complementary submatrix is itself an outer product.
   This argument uses no division and no restriction on characteristic. -/
namespace OuterCofactors

open Matrix
variable {R : Type*} [CommRing R]

theorem vanish (n : ℕ) (x y : Fin (n + 3) → R) :
    (vecMulVec x y).adjugate = 0 := by
  ext i j
  rw [adjugate_fin_succ_eq_det_submatrix]
  have h : ((vecMulVec x y).submatrix j.succAbove i.succAbove).det = 0 :=
    det_vecMulVec (x ∘ j.succAbove) (y ∘ i.succAbove)
  rw [h, mul_zero, Matrix.zero_apply]

def turn (v : Fin 2 → R) : Fin 2 → R := ![v 1, -v 0]

theorem orderTwo (x y : Fin 2 → R) :
    (vecMulVec x y).adjugate = vecMulVec (turn y) (turn x) := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, vecMulVec_apply, mul_comm]

end OuterCofactors
