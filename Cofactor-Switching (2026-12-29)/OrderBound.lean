import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix

set_option maxHeartbeats 1200000

namespace CofactorSwitching

-- The order-eight obstruction extends without case enumeration to smaller orders.
theorem noSmallWitness (n : ℕ) (hn : n < 8) :
    ¬ (∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      (∀ i, ∑ j, B i j = if i = 0 then 2 else 3) ∧
      (∀ j, ∑ i, B i j = if j = 0 then 2 else 3) ∧
      (∀ i k, i ≠ k → ∑ j, B i j * B k j ≤ 1) ∧
      IsUnit B.det ∧ IsUnit (B.submatrix (Fin.succ : Fin n → Fin (n+1)) Fin.succ).det) := by
  rintro ⟨B, hb, hr, hc, hp, hu, hv⟩
  -- An integral row of the inverse. Its first coordinate is a unit.
  let z (k : Fin (n+1)) := B.det * B.adjugate 0 k
  have hsq : B.det * B.det = 1 := by
    rcases Int.isUnit_iff.mp hu with q | q <;> simp [q]
  have hcoord : z 0 = 1 ∨ z 0 = -1 := by
    apply Int.isUnit_iff.mp
    apply hu.mul
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using hv
  have left (j : Fin (n+1)) : ∑ k, z k * B k j = if j = 0 then 1 else 0 := by
    simp only [z, mul_assoc, ← Finset.mul_sum]
    change B.det * (B.adjugate * B) 0 j = _
    rw [Matrix.adjugate_mul]
    by_cases h : j = 0 <;> simp [h, eq_comm, hsq]
  have rows (k : Fin (n+1)) : ∑ j, B k j = 3 - if k = 0 then 1 else 0 := by
    rw [hr]; split <;> norm_num
  have cols (j : Fin (n+1)) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
    rw [hc]; split <;> norm_num
  have total : (∑ k, z k) * 3 - z 0 = 1 := by
    have h : ∑ j, ∑ k, z k * B k j = 1 := by simp [left]
    rw [Finset.sum_comm] at h
    simpa only [← Finset.mul_sum, rows, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      using h
  have e0 : z 0 = -1 := by omega
  have ez : ∑ k, z k = 0 := by omega
  -- Row intersections are 0 or 1 away from the diagonal.
  let G (i k : Fin (n+1)) := ∑ j, B i j * B k j
  have diag (i : Fin (n+1)) : G i i = if i = 0 then 2 else 3 := by
    rw [← hr]
    exact Finset.sum_congr rfl fun j _ => by
      rcases hb i j with e | e <;> simp [e]
  have dot (i : Fin (n+1)) : ∑ k, z k * G i k = B i 0 := by
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    have perm (k j : Fin (n+1)) : z k * (B i j * B k j) = B i j * (z k * B k j) :=
      mul_left_comm _ _ _
    simp [perm, ← Finset.mul_sum, left]
  have other (i : Fin (n+1)) (hi : i ≠ 0) : 0 ≤ z i := by
    by_contra hnegI
    let T := (Finset.univ : Finset (Fin (n+1))).erase 0
    have mem : i ∈ T := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    obtain ⟨u, huT, hmin⟩ := Finset.exists_min_image T z ⟨i, mem⟩
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp huT).1
    have hneg : z u < 0 := lt_of_le_of_lt (hmin i mem) (lt_of_not_ge hnegI)
    have low (k : Fin (n+1)) : z u ≤ z k := by
      by_cases h : k = 0
      · rw [h, e0]; omega
      exact hmin k (Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩)
    let w (k : Fin (n+1)) := (1 + (if k = u then 2 else 0) : ℤ) - G u k
    have wn (k : Fin (n+1)) : 0 ≤ w k := by
      by_cases h : k = u
      · simp [w, h, diag, hu0]
      simpa [w, h] using hp u k (Ne.symm h)
    have gs : ∑ k, G u k = 9 - B u 0 := by
      unfold G
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, cols, mul_sub, mul_ite, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hr, hu0]
    have ws : ∑ k, w k ≤ 1 + B u 0 := by
      simp [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, gs]
      omega
    have wz : ∑ k, z k * w k = z u * 2 - B u 0 := by
      simp [w, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ez, dot]
    have bound : ∑ k, z u * w k ≤ ∑ k, z k * w k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (low k) (wn k)
    rw [← Finset.mul_sum, wz] at bound
    have q := (mul_le_mul_of_nonpos_left ws (le_of_lt hneg)).trans bound
    rcases hb u 0 with h | h <;> rw [h] at q <;> linarith
  have impossible : ∑ k, z k * G 0 k ≤ ∑ k, (z k - if k = 0 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = 0
    · norm_num [hk, diag, e0]
    rw [ite_eq_right hk, sub_zero]
    exact mul_le_of_le_one_right (other k hk) (hp 0 k (Ne.symm hk))
  rw [dot, Finset.sum_sub_distrib, ez] at impossible
  simp at impossible
  rcases hb 0 0 with h | h <;> omega

end CofactorSwitching
