import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Group.Int.Units

private lemma byPairs (P : Fin 8 → Fin 8 → Prop)
    (h : ∀ t : Fin 8 × Fin 8, P t.1 t.2) : ∀ i j, P i j :=
  fun i j => h (i,j)

-- An integral change of rows followed by a triangular determinant.
private lemma triangularCertificate (A L R T : Matrix (Fin 8) (Fin 8) ℤ)
    (hL : ∀ t : Fin 8 × Fin 8, (L * R) t.1 t.2 = (1 : Matrix (Fin 8) (Fin 8) ℤ) t.1 t.2)
    (hT : ∀ t : Fin 8 × Fin 8, (L * A) t.1 t.2 = T t.1 t.2)
    (hu : ∀ i j : Fin 8, j < i → T i j = 0)
    (hd : |∏ i, T i i| = 128) : |A.det| = 128 := by
  have h : L * R = 1 := Matrix.ext fun i j => hL (i,j)
  have h' : L * A = T := Matrix.ext fun i j => hT (i,j)
  have hl : IsUnit L.det := isUnit_of_dvd_one ⟨R.det, by
    rw [← Matrix.det_mul, h, Matrix.det_one]⟩
  have ha : |L.det| = 1 := by
    rcases Int.isUnit_iff.mp hl with hpos | hneg
    · rw [hpos, abs_one]
    · rw [hneg, abs_neg, abs_one]
  have ht : T.IsUpperTriangular := fun ⦃i j⦄ => hu i j
  rw [← Matrix.det_of_isUpperTriangular ht, ← h', Matrix.det_mul, abs_mul, ha, one_mul] at hd
  exact hd

theorem OG.Scd0996bb52f8c6ebd0c8e7c4638012c7 : ∃ M : Matrix (Fin 8) (Fin 8) (Fin 7), (∀ j : Fin 8, M 0 j = 0 ↔ j.val < 2) ∧ (∀ j : Fin 8, M 1 j = 0 ↔ 2 ≤ j.val) ∧ (∀ i j : Fin 8, 2 ≤ i.val → M i j ≠ 0) ∧ |(Matrix.of fun i j => (![0, 1, 1, 1, -1, -1, -1] : Fin 7 → ℤ) (M i j)).det| = 128 := by
  refine ⟨!![0, 0, 1, 1, 1, 1, 1, 1;
          1, 1, 0, 0, 0, 0, 0, 0;
          1, 4, 1, 1, 1, 1, 1, 1;
          1, 1, 1, 4, 1, 1, 1, 1;
          1, 1, 1, 1, 4, 1, 1, 1;
          1, 1, 1, 1, 1, 1, 4, 4;
          1, 1, 1, 1, 1, 4, 1, 4;
          1, 1, 1, 1, 1, 4, 4, 1], ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply byPairs
    decide +kernel
  · refine triangularCertificate _
      !![0, 1, 0, 0, 0, 0, 0, 0;
          -1, -1, 1, 0, 0, 0, 0, 0;
          1, 0, 0, 0, 0, 0, 0, 0;
          -1, -1, 0, 1, 0, 0, 0, 0;
          -1, -1, 0, 0, 1, 0, 0, 0;
          -1, -1, 0, 0, 0, 0, 1, 0;
          -1, -1, 0, 0, 0, 1, 0, 0;
          1, 1, 0, 0, 0, -1, -1, 1]
      !![0, 0, 1, 0, 0, 0, 0, 0;
          1, 0, 0, 0, 0, 0, 0, 0;
          1, 1, 1, 0, 0, 0, 0, 0;
          1, 0, 1, 1, 0, 0, 0, 0;
          1, 0, 1, 0, 1, 0, 0, 0;
          1, 0, 1, 0, 0, 0, 1, 0;
          1, 0, 1, 0, 0, 1, 0, 0;
          1, 0, 1, 0, 0, 1, 1, 1]
      !![1, 1, 0, 0, 0, 0, 0, 0;
          0, -2, 0, 0, 0, 0, 0, 0;
          0, 0, 1, 1, 1, 1, 1, 1;
          0, 0, 0, -2, 0, 0, 0, 0;
          0, 0, 0, 0, -2, 0, 0, 0;
          0, 0, 0, 0, 0, -2, 0, -2;
          0, 0, 0, 0, 0, 0, -2, -2;
          0, 0, 0, 0, 0, 0, 0, 4] ?_ ?_ ?_ ?_
    · decide +kernel
    · decide +kernel
    · apply byPairs
      decide +kernel
    · decide +kernel
