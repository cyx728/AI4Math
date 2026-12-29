import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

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

private theorem zeroOfSquares {n : ℕ} (x : Fin n → ℚ)
    (hs : ∑ i, x i ^ 2 = 0) : x = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i))).mp hs
  funext i
  exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))

theorem OG.S070f057dd0f820b97715017ce8da736d : ¬ ∃ (a b c d : Fin 4 → ℚ) (p q r s : ℚ), ∀ (x : Fin 4 → ℚ), x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 = ((∑ i, a i * x i) + p) * ((∑ i, b i * x i) + q) + ((∑ i, c i * x i) + r) * ((∑ i, d i * x i) + s) := by
  rintro ⟨a, b, c, d, p, q, r, s, h⟩
  obtain ⟨x, hx, hx0⟩ := nonzeroSolution (m := 3) (n := 4) (by decide)
    ![a, c, fun _ => 1]
  have ha : ∑ i, a i * x i = 0 := hx0 0
  have hc : ∑ i, c i * x i = 0 := hx0 1
  have hs : ∑ i, (1 : ℚ) * x i = 0 := hx0 2
  have ht := h x
  have hn := h (-x)
  have ho := h 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at ho
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hn
  rw [ha, hc] at ht hn
  have hq : x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
      x 1 * x 2 + x 1 * x 3 + x 2 * x 3 = 0 := by
    linear_combination ht / 2 + hn / 2 - ho
  apply hx
  apply zeroOfSquares
  norm_num [Fin.sum_univ_succ] at hs ⊢
  linear_combination hs * (x 0 + x 1 + x 2 + x 3) - 2 * hq
