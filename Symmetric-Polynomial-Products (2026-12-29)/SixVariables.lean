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

private theorem zeroOfSquares {n : ℕ} (x : Fin n → ℚ)
    (hs : ∑ i, x i ^ 2 = 0) : x = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i))).mp hs
  funext i
  exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))

theorem OG.S7306de8544a801dbb855c008d46f3de7 : ¬ ∃ (a b : Fin 4 → Fin 6 → ℚ), ∀ (x : Fin 6 → ℚ), (∑ i : Fin 6, ∑ j : Fin 6, if i < j then x i * x j else 0) = ∑ k : Fin 4, (∑ i, a k i * x i) * (∑ i, b k i * x i) := by
  rintro ⟨a, b, h⟩
  obtain ⟨x, hx, hx0⟩ := nonzeroSolution (m := 5) (n := 6) (by decide)
    ![a 0, a 1, a 2, a 3, fun _ => 1]
  have ha : ∀ k, ∑ i, a k i * x i = 0 := by
    intro k
    fin_cases k
    · exact hx0 0
    · exact hx0 1
    · exact hx0 2
    · exact hx0 3
  have hs : ∑ i, (1 : ℚ) * x i = 0 := hx0 4
  have hq := h x
  simp only [ha, zero_mul, Finset.sum_const_zero] at hq
  apply hx
  apply zeroOfSquares
  simp only [one_mul] at hs
  have entry (i j : Fin 6) : x i * x j =
      (if i < j then x i * x j else 0) +
      (if j < i then x j * x i else 0) +
      (if i = j then x i ^ 2 else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le, hij.ne]
    · simp [sq]
    · simp [hji, not_lt.mpr hji.le, hji.ne', mul_comm]
  have total : (∑ i, x i) * (∑ i, x i) = 0 := by rw [hs, zero_mul]
  rw [Finset.sum_mul] at total
  simp only [Finset.mul_sum] at total
  have replace : (∑ i, ∑ j, x i * x j) =
      ∑ i, ∑ j, ((if i < j then x i * x j else 0) +
        (if j < i then x j * x i else 0) + (if i = j then x i ^ 2 else 0)) := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => entry i j
  rw [replace] at total
  simp only [Finset.sum_add_distrib] at total
  have other : (∑ i : Fin 6, ∑ j : Fin 6, if j < i then x j * x i else 0) = 0 := by
    rw [Finset.sum_comm]
    exact hq
  rw [hq, other] at total
  simpa using total
