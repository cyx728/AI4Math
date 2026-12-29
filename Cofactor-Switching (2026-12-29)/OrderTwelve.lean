import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Group.Int.Units

namespace CofactorSwitching

set_option maxHeartbeats 2000000

abbrev Sq := Matrix (Fin 12) (Fin 12) ℤ

def B : Sq := Matrix.of ![
  ![0,1,0,0,0,0,1,0,0,0,0,0],
  ![0,0,1,1,0,0,0,0,0,0,1,0],
  ![0,0,0,0,0,1,1,0,0,0,1,0],
  ![1,0,0,0,0,1,0,0,1,0,0,0],
  ![0,0,0,0,1,0,1,0,1,0,0,0],
  ![0,1,1,0,0,0,0,1,0,0,0,0],
  ![0,0,0,1,0,0,0,0,0,1,0,1],
  ![0,0,1,0,0,0,0,0,1,1,0,0],
  ![1,0,0,1,0,0,0,1,0,0,0,0],
  ![0,0,0,0,1,0,0,0,0,1,1,0],
  ![0,0,0,0,0,1,0,1,0,0,0,1],
  ![0,1,0,0,1,0,0,0,0,0,0,1]]

def X : Sq := Matrix.of ![
  ![-1,-1,2,-1,-1,-1,-1,2,2,-1,-1,2],
  ![2,1,-2,1,0,0,0,-1,-1,1,1,-1],
  ![-4,-2,4,-1,0,2,1,1,1,-2,-3,2],
  ![-1,0,0,1,1,2,2,-2,-1,0,-1,-1],
  ![-4,-2,3,0,1,3,2,-1,0,-1,-3,1],
  ![-4,-2,3,1,1,4,3,-2,-1,-1,-3,0],
  ![-1,-1,2,-1,0,0,0,1,1,-1,-1,1],
  ![2,1,-2,0,0,-1,-1,0,0,1,2,-1],
  ![5,3,-5,1,0,-3,-2,0,-1,2,4,-2],
  ![-1,-1,1,0,0,1,1,0,0,0,-1,0],
  ![5,3,-4,0,-1,-4,-3,1,0,2,4,-1],
  ![2,1,-1,-1,-1,-3,-2,2,1,0,2,1]]

theorem rightInverse : B * X = 1 := by
  have entry : ∀ p : Fin 12 × Fin 12, (B * X) p.1 p.2 = (1 : Sq) p.1 p.2 := by
    decide +kernel
  exact Matrix.ext fun i j => entry (i,j)

theorem orderTwelve :
    (∀ i j, B i j = 0 ∨ B i j = 1) ∧
    (∀ i, ∑ j, B i j = if i = 0 then 2 else 3) ∧
    (∀ j, ∑ i, B i j = if j = 0 then 2 else 3) ∧
    (∀ i k, i ≠ k → ∑ j, B i j * B k j ≤ 1) ∧
    IsUnit B.det ∧ B.adjugate 0 0 = -B.det ∧
    IsUnit (B.submatrix (Fin.succ : Fin 11 → Fin 12) Fin.succ).det := by
  have hb : ∀ p : Fin 12 × Fin 12, B p.1 p.2 = 0 ∨ B p.1 p.2 = 1 := by decide +kernel
  have d : IsUnit B.det := by
    apply isUnit_of_dvd_one
    exact ⟨X.det, by rw [← Matrix.det_mul, rightInverse, Matrix.det_one]⟩
  have co : B.adjugate 0 0 = -B.det := by
    have eq : B.adjugate = B.det • X := by
      calc
        B.adjugate = B.adjugate * (B * X) := by rw [rightInverse, Matrix.mul_one]
        _ = B.det • X := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [eq, Matrix.smul_apply, smul_eq_mul, show X 0 0 = -1 by decide +kernel, mul_neg_one]
  refine ⟨fun i j => hb (i,j), ?_, ?_, ?_, d, co, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h : IsUnit (B.adjugate 0 0) := co.symm ▸ d.neg
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using h

end CofactorSwitching
