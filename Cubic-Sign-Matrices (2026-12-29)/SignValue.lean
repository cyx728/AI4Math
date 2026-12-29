import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Fin.Basic

namespace CubicSign

set_option maxHeartbeats 800000

-- Coefficients after replacing each nonzero exponent by a minus sign.
def signed : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1,1,1,1,1,1; 1,-1,1,1,1,1; 1,1,-1,1,1,1;
      1,1,-1,1,1,-1; -1,-1,1,1,1,-1; 1,1,-1,-1,1,1]

private def addRow (A : Matrix (Fin 6) (Fin 6) ℤ) (i : Fin 6) (u : ℤ) :=
  A.updateRow i (A i + u • A 2)

private lemma sameDet (A : Matrix (Fin 6) (Fin 6) ℤ) (i : Fin 6) (u : ℤ) (h : i ≠ 2) :
    (addRow A i u).det = A.det := Matrix.det_updateRow_add_smul_self A h u

private def U : Matrix (Fin 3) (Fin 3) ℤ := !![-1,1,1; 1,-1,1; 1,1,-1]
private def V : Matrix (Fin 3) (Fin 3) ℤ := !![0,0,-2; 2,2,0; -2,0,0]

theorem signed_value : signed.det = -32 := by
  let A := addRow (addRow (addRow signed 3 (-1)) 4 1) 5 (-1)
  let e : (Fin 3 ⊕ Fin 3) ≃ Fin 6 := finSumFinEquiv
  let W : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun _ _ => 1
  have h : A.submatrix e e = Matrix.fromBlocks U W 0 V := by
    have x : ∀ p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3),
        (A.submatrix e e) p.1 p.2 = (Matrix.fromBlocks U W 0 V) p.1 p.2 := by
      decide +kernel
    exact Matrix.ext fun i j => x (i,j)
  have d : A.det = signed.det := by
    unfold A
    rw [sameDet _ 5 _ (by decide), sameDet _ 4 _ (by decide), sameDet _ 3 _ (by decide)]
  rw [← d, ← Matrix.det_submatrix_equiv_self e A, h, Matrix.det_fromBlocks_zero₂₁]
  norm_num [Matrix.det_fin_three, U, V]

end CubicSign
