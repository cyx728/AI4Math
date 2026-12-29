import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

namespace SignedBoundary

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

variable {n : ℕ}
abbrev Rows (n : ℕ) := Fin (n+1)
abbrev Rect (n : ℕ) := Matrix (Rows n) (Fin n) ℤ

def y (B : Rect n) (r : Rows n) : ℤ :=
  (-1 : ℤ) ^ (r : ℕ) * (B.submatrix r.succAbove id).det

theorem annihilates (B : Rect n) (j : Fin n) :
    ∑ r, y B r * B r j = 0 := by
  let A : Matrix (Rows n) (Rows n) ℤ := Matrix.of fun i => Fin.cons (B i j) (B i)
  have sub (i : Rows n) : A.submatrix i.succAbove Fin.succ =
      B.submatrix i.succAbove id := by
    ext a b
    simp [A]
  have eq (i : Rows n) : A i 0 = B i j := by simp [A]
  have hd : A.det = 0 := by
    apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm
    intro i
    simp [A]
  rw [Matrix.det_succ_column_zero] at hd
  simp only [eq, sub] at hd
  unfold y
  simpa only [mul_right_comm] using hd

theorem total (B : Rect n) (a b d : Rows n)
    (hr : ∀ r, ∑ j, B r j = 3 - (if r = a then 1 else 0) -
      (if r = b then 1 else 0) - (if r = d then 1 else 0)) :
    (∑ i, y B i) * 3 = y B a + y B b + y B d := by
  have h : ∑ j, ∑ r, y B r * B r j = 0 := by simp [annihilates]
  rw [Finset.sum_comm] at h
  simp [← Finset.mul_sum, hr, mul_sub, mul_ite, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  omega

theorem width (B : Rect n) (d : Rows n)
    (hc : ∀ j, ∑ r, B r j = 3)
    (hs : y B d = 1 ∨ y B d = -1) (hz : ∑ r, y B r = 0) :
    (3 : ℤ) ∣ (n : ℤ) + 1 := by
  have h : (3 : ℤ) ∣ ∑ i, (y B i - y B d) :=
    Finset.dvd_sum fun i _ => boundaryDiv 3 n B (fun j => by rw [hc]) i d
  rw [Finset.sum_sub_distrib, hz, zero_sub, dvd_neg, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  rcases hs with hs | hs <;> rw [hs] at h
  · simpa [Rows] using h
  · rw [mul_neg_one, dvd_neg] at h
    simpa [Rows] using h

end SignedBoundary
