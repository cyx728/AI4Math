import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

theorem OG.S62b4c831b02bdadb9149aa4e058753b3 : ∃ (m : Fin 6 → Fin 6 → ℕ) (u : Fin 6 → ℚ), Function.Injective m ∧ (∀ k, ∑ i, m k i = 5) ∧ (∀ k, m k 0 = 0 ∨ m k 1 = 0 ∨ m k 2 = 0) ∧ ∀ k, ∃ s t : ℚ, (fun i ↦ (m k i : ℚ) - m 0 i) = Add.add (s • u) (t • ![(1 : ℚ), 1, 1, -1, -1, -1]) := by
  let m : Fin 6 → Fin 6 → ℕ := fun k => ![k.val, 5-k.val, 0, 0, 0, 0]
  let u : Fin 6 → ℚ := ![1, -1, 0, 0, 0, 0]
  refine ⟨m, u, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (congrFun h 0)
  · intro k
    fin_cases k <;> decide
  · intro k
    exact Or.inr (Or.inr rfl)
  · intro k
    refine ⟨(k.val : ℚ), 0, ?_⟩
    funext i
    fin_cases i <;> fin_cases k <;> norm_num [m, u, Add.add]
