import Mathlib.LinearAlgebra.Matrix.Adjugate

theorem OG.S306365930131417e15833f8c62a6a24e : ¬ ∃ B : Matrix (Fin 5) (Fin 5) ℤ, (∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∑ j, B 0 j = 2 ∧ ∑ i, B i 0 = 2 ∧ (∀ i, i ≠ 0 → ∑ j, B i j = 3) ∧ (∀ j, j ≠ 0 → ∑ i, B i j = 3) ∧ (B.det = 1 ∨ B.det = -1) ∧ B.adjugate 0 0 * B.det = -1 := by
  rintro ⟨B, _, hr0, hc0, hr, hc, hu, hv⟩
  let X := B.det • B.adjugate
  have hsq : B.det * B.det = 1 := by
    rcases hu with q | q <;> simp [q]
  have hx : X * B = 1 := by
    unfold X
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
  have hy : B * X = 1 := by
    unfold X
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  have hcoord : X 0 0 = -1 := by
    change B.det * B.adjugate 0 0 = -1
    rw [mul_comm, hv]
  have rows (k) : ∑ j, B k j = 3 - if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst k
      rw [hr0, ite_eq_left rfl]
      decide
    · rw [hr k hk, ite_eq_right hk, sub_zero]
  have cols (j) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      rw [hc0, ite_eq_left rfl]
      decide
    · rw [hc j hj, ite_eq_right hj, sub_zero]
  have hrSum : (∑ k, X 0 k) * 3 - X 0 0 = 1 := by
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
  simp [Finset.sum_add_distrib, ez] at h
