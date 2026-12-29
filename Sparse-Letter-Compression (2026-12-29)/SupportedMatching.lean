import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem OG.Sfe1ac2be7bb5c9b05a31a4c613c82112 : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)), (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (fun l => if l.val < 3 then (1 : ℚ) else -1))).det ≠ 0 → ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, (A (σ i) i).isSome = true := by
  intro A hd
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ, fun i => ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)
  cases hs : A (σ i) i with
  | none => simp [Matrix.of_apply, hs] at hi
  | some a => rfl
