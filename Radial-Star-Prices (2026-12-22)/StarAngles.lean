import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Real Finset
namespace StarAngles

/-- Strict tangent inequality including both ends of the interval. -/
theorem tangent {a x : ℝ} (ha : a ∈ Set.Icc 0 π) (hx : x ∈ Set.Icc 0 π) (hne : x ≠ a) :
    sin x - sin a < cos a * (x-a) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have ht := strictConcaveOn_sin_Icc.lt_slope_of_hasDerivAt hx ha h (hasDerivAt_sin a)
    rw [slope_def_field] at ht
    linarith [(lt_div_iff₀ (sub_pos.mpr h)).mp ht]
  · have ht := strictConcaveOn_sin_Icc.slope_lt_of_hasDerivAt ha hx h (hasDerivAt_sin a)
    rw [slope_def_field] at ht
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp ht

theorem slot {a x r k : ℝ} (hr : 0 < r) (ha : a ∈ Set.Icc 0 π) (hx : x ∈ Set.Icc 0 π)
    (hk : r*cos a = k ∨ (a = 0 ∧ r ≤ k)) (hne : x ≠ a) :
    r*sin x < r*sin a + k*(x-a) := by
  have ht := mul_lt_mul_of_pos_left (tangent ha hx hne) hr
  rw [mul_sub, ← mul_assoc] at ht
  rcases hk with he | ⟨hz,hle⟩
  · rw [he] at ht
    linarith
  · rw [hz, cos_zero, mul_one, sub_zero] at ht
    rw [hz, sub_zero]
    linarith [mul_le_mul_of_nonneg_right hle hx.1]

/-- The threshold allocation is strictly better than every different allocation. -/
theorem optimal {ι : Type} [Fintype ι] (r a x : ι → ℝ) (k : ℝ)
    (hr : ∀ i, 0 < r i) (ha : ∀ i, a i ∈ Set.Icc 0 π) (hx : ∀ i, x i ∈ Set.Icc 0 π)
    (hk : ∀ i, r i * cos (a i) = k ∨ (a i = 0 ∧ r i ≤ k))
    (hs : ∑ i, x i = ∑ i, a i) (hne : x ≠ a) :
    ∑ i, r i * sin (x i) < ∑ i, r i * sin (a i) := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hsum : ∑ i, r i * sin (x i) < ∑ i, (r i * sin (a i) + k * (x i-a i)) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : x i = a i
      · simp [h]
      · exact (slot (hr i) (ha i) (hx i) (hk i) h).le
    · exact ⟨j,mem_univ j,slot (hr j) (ha j) (hx j) (hk j) hj⟩
  simpa only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hs, sub_self, mul_zero, add_zero] using hsum

theorem inactive {k r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc 0 π) :
    (k-r)*x ≤ k*x - r*sin x := by
  have h : sin x ≤ x := by
    by_cases h0 : x = 0
    · simp [h0]
    · have ht := tangent (a:=0) ⟨le_rfl,pi_pos.le⟩ hx h0
      simpa using ht.le
  linarith [mul_le_mul_of_nonneg_left h hr.le]

#print axioms tangent
#print axioms slot
#print axioms optimal
#print axioms inactive
end StarAngles
