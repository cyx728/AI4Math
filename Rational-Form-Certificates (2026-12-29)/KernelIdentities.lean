import Mathlib.LinearAlgebra.Matrix.Rank

private lemma fromPairs {m n R : Type} {A B : Matrix m n R}
    (h : ∀ ij : m × n, A ij.1 ij.2 = B ij.1 ij.2) : A = B :=
  Matrix.ext fun i j => h (i,j)

theorem OG.S63f3392e594943568f4e5d71515faaa6 : Matrix.of ![![(-1 : ℚ), -1, 1, 0, 0], ![-1, -1, 0, 1, 0], ![-1, -1, 0, 0, 1]] * Matrix.of ![![(0 : ℚ), 0, 0, 1, 1], ![1, 1, 1, 0, 0], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1]] = 0 ∧ Matrix.of ![![(0 : ℚ), 0, 0, 1, 1], ![1, 1, 1, 0, 0], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1], ![1, 1, 1, 1, 1]] * Matrix.of ![![(-1 : ℚ), -1, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, -1], ![0, 0, 1]] = 0 := by
  constructor <;> apply fromPairs <;> decide +kernel
