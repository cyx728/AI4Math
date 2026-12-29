import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

-- A column sum condition forces divisibility of the determinant.
private lemma sumDivDet {n : ℕ} (d : ℤ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : ∀ j, d ∣ ∑ i, A i j) : d ∣ A.det := by
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h
  have rows : (∑ i, (1 : ℤ) • A i) = d • v := by
    funext j
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_smul] using hv j
  have hd := Matrix.det_updateRow_sum A 0 (fun _ => (1 : ℤ))
  rw [rows, Matrix.det_updateRow_smul, one_smul] at hd
  exact ⟨_, hd.symm⟩

-- Expand the augmented matrix along the difference of two coordinate vectors.
private lemma boundaryDiv (d : ℤ) (n : ℕ) (B : Matrix (Fin (n+1)) (Fin n) ℤ)
    (h : ∀ j, d ∣ ∑ i, B i j) (r s : Fin (n+1)) :
    d ∣ ((-1 : ℤ) ^ (r : ℕ) * (B.submatrix r.succAbove id).det -
      (-1 : ℤ) ^ (s : ℕ) * (B.submatrix s.succAbove id).det) := by
  let delta (i : Fin (n+1)) : ℤ :=
    (if i = r then 1 else 0) - (if i = s then 1 else 0)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i => Fin.cons (delta i) (B i)
  have hd : d ∣ A.det := by
    apply sumDivDet
    intro j
    cases j using Fin.cases with
    | zero => simp [A, delta, Finset.sum_sub_distrib]
    | succ j => simpa [A] using h j
  have sub (i : Fin (n+1)) : A.submatrix i.succAbove Fin.succ =
      B.submatrix i.succAbove id := by
    ext j k
    simp [A]
  rw [Matrix.det_succ_column_zero] at hd
  have eq (i : Fin (n+1)) : A i 0 = delta i := by simp [A]
  simpa [eq, sub, delta, mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib] using hd

theorem OG.S2d002a7d4f00fc11d38ae6c42f90a98b : ∀ (m : ℕ) (B : Matrix (Fin (m+3)) (Fin (m+2)) ℤ) (p s : ℤ), (∀ j, ∑ i, B i j = 3) → (s = 1 ∨ s = -1) → (B.submatrix (Fin.succAbove 0) id).det = s * p → -(B.submatrix (Fin.succAbove 1) id).det = s * (-1 - p) → (B.submatrix (Fin.succAbove 2) id).det = s * 1 → (3 : ℤ) ∣ p - 1 := by
  intro m B p s hc hs h0 _ h2
  have h := boundaryDiv 3 (m+2) B (fun j => by rw [hc]) 0 2
  have e : (2 : Fin (m+3)).val = 2 := by
    change 2 % (m + 3) = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [h0, h2, e, Fin.val_zero] at h
  rcases hs with rfl | rfl <;> norm_num at h <;> omega
