import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Polynomial identities behind the rational specializations. -/
namespace RationalForms

variable {R : Type} [CommRing R]

set_option maxHeartbeats 3000000

def array (a b c d e f : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0,0,0,d,a; e,d,b,0,0; c,d,a,a,f; c,a,e,e,f; c,e,d,d,f]

def form (x y : R) := x*x - x*y + y*y

theorem determinant (a b c d e f : R) :
    (array a b c d e f).det = (d*e*f - a*b*c) * form (a-e) (d-e) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ]
  norm_num [array, Fin.succAbove]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Matrix.det_fin_three,
    Matrix.submatrix_apply]
  norm_num [Fin.succAbove, form]
  ring

theorem restriction (x y : R) :
    x * (-y) + x * (y-x) + (-y) * (y-x) = -form x y := by
  unfold form
  ring

theorem compressed (a b c d e f : R) :
    (!![e-c, a-b-c+e, -2*a+d+f;
        a-c-d+e, -b-c+2*e, -a+d-e+f;
        -c-d+2*e, -b-c+d+e, -a+f] : Matrix (Fin 3) (Fin 3) R).det =
      (a+b+c-d-e-f) * form (a-e) (d-e) := by
  rw [Matrix.det_fin_three]
  simp [form]
  ring

end RationalForms
