import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- A polynomial identity supplementing the six rational evaluations. -/
namespace MaskPolynomial

variable {R : Type*} [CommRing R]

def matrix (a b c d e f : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![![a,a,e,a,0], ![b,e,0,a,f], ![b,e,b,a,0],
    ![a,b,e,e,0], ![d,d,0,d,c]]

def quad (a b e : R) : R := a^2 + b^2 + e^2 - a*b - a*e - b*e

set_option maxHeartbeats 2000000 in
theorem determinant (a b c d e f : R) :
    (matrix a b c d e f).det = (a*b*c - d*e*f) * quad a b e := by
  simp only [matrix, Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Fin.sum_univ_succ, Matrix.det_fin_three]
  norm_num [quad, Fin.succAbove]
  ring

theorem squares (a b e : R) :
    2 * quad a b e = (a-b)^2 + (a-e)^2 + (b-e)^2 := by
  unfold quad
  ring

end MaskPolynomial
