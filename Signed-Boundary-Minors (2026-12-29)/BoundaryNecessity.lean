import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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

theorem OG.S910a0927789301d605e57d2774c2d1a6 : ∀ (m : ℤ) (n : ℕ) (M : Fin (n + 1) → Fin n → ℤ), let y := fun r : Fin (n + 1) => (-1 : ℤ) ^ (r : ℕ) * (Matrix.of fun i j => M (r.succAbove i) j).det; (∀ r c, M r c = 0 ∨ M r c = 1) → (∀ c, ∑ r, M r c = 3) → (∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ Finset.univ → ∃ c, ∃ r ∈ S, ∃ r' ∉ S, M r c = 1 ∧ M r' c = 1) → (∃ a b d : Fin (n + 1), a < b ∧ b < d ∧ (∀ r, ∑ c, M r c = if r = a ∨ r = b ∨ r = d then 2 else 3) ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ y a = s * m ∧ y b = s * (-1 - m) ∧ y d = s) → 2 ≤ m → m % 3 = 1 := by
  intro m n M y _ hcols _ hw _
  obtain ⟨a, b, d, _, _, _, s, hs, ha, _, hd⟩ := hw
  have hz : (3 : ℤ) ∣ y a - y d :=
    boundaryDiv 3 n (Matrix.of M) (fun j => by simp [hcols j]) a d
  rw [ha, hd] at hz
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hz <;> omega
