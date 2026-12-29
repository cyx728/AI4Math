import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

namespace SymmetricProducts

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

def e2 {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, if i < j then x i * x j else 0

theorem squareIdentity {n : ℕ} (x : Fin n → ℚ) :
    (∑ i, x i)^2 = 2 * e2 x + ∑ i, x i ^ 2 := by
  have entry (i j : Fin n) : x i * x j =
      (if i < j then x i * x j else 0) +
      (if j < i then x j * x i else 0) +
      (if i = j then x i ^ 2 else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le, hij.ne]
    · simp [sq]
    · simp [hji, not_lt.mpr hji.le, hji.ne', mul_comm]
  have rep : (∑ i, ∑ j, x i * x j) =
      ∑ i, ∑ j, ((if i < j then x i * x j else 0) +
        (if j < i then x j * x i else 0) + (if i = j then x i ^ 2 else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => entry i j
  have other : (∑ i : Fin n, ∑ j : Fin n, if j < i then x j * x i else 0) = e2 x := by
    rw [Finset.sum_comm]
    rfl
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [rep]
  simp only [Finset.sum_add_distrib, other]
  simp [e2, two_mul]

-- Group the terms by their larger index, omitting index zero.
theorem upper {k : ℕ} (x : Fin (k+1) → ℚ) :
    e2 x = ∑ j : Fin k, x j.succ * (∑ i, if i < j.succ then x i else 0) := by
  unfold e2
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have h0 : (∑ i : Fin (k+1), if i < 0 then x i * x 0 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i < j.succ <;> simp [hij, mul_comm]

-- Constants do not lower the number of products, even for arbitrary dimension.
theorem lower {m n : ℕ} (A B : Fin m → Fin n → ℚ) (p q : Fin m → ℚ)
    (formula : ∀ x : Fin n → ℚ, e2 x =
      ∑ k, (p k + ∑ i, A k i * x i) * (q k + ∑ i, B k i * x i)) :
    n ≤ m+1 := by
  by_contra! hn
  let M : Fin (m+1) → Fin n → ℚ := Fin.cons (fun _ => (1 : ℚ)) A
  obtain ⟨x, hx, hz⟩ := nonzeroSolution hn M
  have ha (k : Fin m) : ∑ i, A k i * x i = 0 := by
    simpa only [M, Fin.cons_succ] using hz k.succ
  have hs : ∑ i, x i = 0 := by
    simpa only [M, Fin.cons_zero, one_mul] using hz 0
  have right (k : Fin m) :
      (p k + ∑ i, A k i * x i) * (q k + ∑ i, B k i * x i) +
      (p k + ∑ i, A k i * (-x) i) * (q k + ∑ i, B k i * (-x) i) =
      2 * ((p k + ∑ i, A k i * (0 : Fin n → ℚ) i) *
      (q k + ∑ i, B k i * (0 : Fin n → ℚ) i)) := by
    simp only [Pi.neg_apply, Pi.zero_apply, mul_neg, Finset.sum_neg_distrib,
      ha, mul_zero, Finset.sum_const_zero]
    ring
  have balance : e2 x + e2 (-x) = 2 * e2 (0 : Fin n → ℚ) := by
    rw [formula, formula, formula, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => right k
  have even : e2 (-x) = e2 x := by simp [e2]
  have zero : e2 (0 : Fin n → ℚ) = 0 := by simp [e2]
  rw [even, zero] at balance
  have h := squareIdentity x
  rw [hs] at h
  apply hx
  apply zeroOfSquares
  linear_combination -h - balance

end SymmetricProducts
