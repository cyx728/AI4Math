import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Group.Int.Units

namespace CofactorSwitching

-- The result does not use binary entries or the row-intersection condition.
theorem divisibleByThree (n : ℕ) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hc : ∀ j, ∑ i, B i j = if j = 0 then 2 else 3)
    (hu : IsUnit B.det)
    (hv : IsUnit (B.submatrix (Fin.succ : Fin n → Fin (n+1)) Fin.succ).det) :
    (3 : ℤ) ∣ (n : ℤ) + 1 := by
  let X := B.det • B.adjugate
  have hsq : B.det * B.det = 1 := by
    rcases Int.isUnit_iff.mp hu with q | q <;> simp [q]
  have hx : X * B = 1 := by
    unfold X
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
  have hy : B * X = 1 := by
    unfold X
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  have hcoord : X 0 0 = 1 ∨ X 0 0 = -1 := by
    apply Int.isUnit_iff.mp
    change IsUnit (B.det * B.adjugate 0 0)
    apply hu.mul
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using hv
  have rows (k) : ∑ j, B k j = 3 - if k = 0 then 1 else 0 := by
    rw [hr]; split <;> decide
  have cols (j) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
    rw [hc]; split <;> decide
  have hr0 : (∑ k, X 0 k) * 3 - X 0 0 = 1 := by
    have h : ∑ j, (X * B) 0 j = 1 := by rw [hx]; simp [Matrix.one_apply]
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simpa [← Finset.mul_sum, rows, mul_sub, mul_ite,
      Finset.sum_sub_distrib, ← Finset.sum_mul] using h
  have ez : ∑ k, X 0 k = 0 := by omega
  have hk (k) : (3 : ℤ) ∣ X 0 k + 1 := by
    have h : ∑ i, (B * X) i k = 1 := by rw [hy]; simp [Matrix.one_apply]
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simp [← Finset.sum_mul, cols, sub_mul, ite_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h
    exact ⟨∑ i, X i k, by omega⟩
  have h : (3 : ℤ) ∣ ∑ k, (X 0 k + 1) :=
    Finset.dvd_sum fun k _ => hk k
  simpa [Finset.sum_add_distrib, ez] using h

end CofactorSwitching
