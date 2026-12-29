import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

private theorem nonzeroSolution {m n : ℕ} (hm : m < n)
    (A : Fin m → Fin n → ℚ) :
    ∃ x : Fin n → ℚ, x ≠ 0 ∧ ∀ i, ∑ j, A i j * x j = 0 := by
  let M : Matrix (Fin m) (Fin n) ℚ := Matrix.of A
  by_contra! he
  have hinj : Function.Injective M.mulVecLin := by
    intro x y h
    by_contra hxy
    obtain ⟨i, hi⟩ := he (x-y) (sub_ne_zero.mpr hxy)
    have hz : M.mulVecLin (x-y) = 0 := by rw [map_sub, h, sub_self]
    exact hi (congrFun hz i)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hle
  exact (Nat.not_le.mpr hm) hle

theorem OG.Sb1c53f94d8e1a9e5112177ec9fc9780a : ¬ ∃ (a : Fin 3 → Fin 4 → ℚ) (b : Fin 3 → ℚ), ∀ x : Fin 4 → ℚ, x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 = ∏ i, (b i + ∑ j, a i j * x j) := by
  rintro ⟨a, b, h⟩
  obtain ⟨v, hv, hA⟩ := nonzeroSolution (by decide : 3 < 4) a
  let F := fun x : Fin 4 → ℚ =>
    x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3
  -- A product through three forms is invariant under a nonzero translation.
  have inv (x : Fin 4 → ℚ) : F (v+x) = F x := by
    unfold F
    rw [h, h]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hA, zero_add]
  have shift (p q r s : ℚ) :
      (v 0 + p) * (v 1 + q) * (v 2 + r) + (v 0 + p) * (v 1 + q) * (v 3 + s) +
      (v 0 + p) * (v 2 + r) * (v 3 + s) + (v 1 + q) * (v 2 + r) * (v 3 + s) =
      p*q*r + p*q*s + p*r*s + q*r*s := inv ![p,q,r,s]
  have h01 : v 0 + v 1 = 0 := by
    linear_combination shift 0 0 1 1 - shift 0 0 1 0 - shift 0 0 0 1 + shift 0 0 0 0
  have h02 : v 0 + v 2 = 0 := by
    linear_combination shift 0 1 0 1 - shift 0 1 0 0 - shift 0 0 0 1 + shift 0 0 0 0
  have h12 : v 1 + v 2 = 0 := by
    linear_combination shift 1 0 0 1 - shift 1 0 0 0 - shift 0 0 0 1 + shift 0 0 0 0
  have h03 : v 0 + v 3 = 0 := by
    linear_combination shift 0 1 1 0 - shift 0 1 0 0 - shift 0 0 1 0 + shift 0 0 0 0
  apply hv
  funext i
  fin_cases i <;> norm_num
  · linear_combination (h01 + h02 - h12) / 2
  · linear_combination (h01 - h02 + h12) / 2
  · linear_combination (-h01 + h02 + h12) / 2
  · linear_combination h03 - (h01 + h02 - h12) / 2
