module

public import Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

open MeasureTheory Filter
open scoped Topology
namespace CYDistortion

private theorem dual_trace_tangent {x y : ℝ} (hx : 0 < x) (hxy : 1 ≤ x*y) (u : ℝ) :
    2*u - u^2*x ≤ y := by
  apply (mul_le_mul_iff_right₀ hx).mp
  nlinarith [sq_nonneg (u*x - 1)]

/-- A quantitative estimate for two determinant-one forms compared with two
diagonal reference forms. In the two reference frames x,y and z,w are the
diagonal entries. A failed stretch implies x ≥ s²z. -/
theorem trace_loss_of_missed_stretch {x y z w s : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hz : 0 < z) (hxy : 1 ≤ x*y) (hzw : 1 ≤ z*w)
    (hmiss : s^2*z ≤ x) :
    2*(s-1)^2/s ≤ x+y+z+w-4 := by
  have h₀ : 0 < s := lt_trans zero_lt_one hs
  have h₁ := dual_trace_tangent hx hxy (1/s)
  have h₂ := dual_trace_tangent hz hzw s
  have h₃ : 0 ≤ (1 - (1/s)^2) * (x-s^2*z) := by
    have hq : 1/s ≤ 1 := (div_le_iff₀ h₀).mpr (by simpa using hs.le)
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) hq)) (sub_nonneg.mpr hmiss)
  have hid : x+y+z+w-4 - 2*(s-1)^2/s =
      (y-(2*(1/s)-(1/s)^2*x)) + (w-(2*s-s^2*z)) + (1-(1/s)^2)*(x-s^2*z) := by
    field_simp
    ring
  exact sub_nonneg.mp (hid.symm ▸ add_nonneg (add_nonneg (sub_nonneg.mpr h₁)
    (sub_nonneg.mpr h₂)) h₃)

/-- Sharpness of the two-trace estimate at the separating pair of diagonal matrices. -/
theorem trace_loss_separating_pair {s : ℝ} (hs : 0 < s) :
    s * (1/s) = 1 ∧ (1/s)*s = 1 ∧ s^2*(1/s) = s ∧
      s + 1/s + 1/s + s - 4 = 2*(s-1)^2/s := by
  refine ⟨by field_simp, by field_simp, by field_simp, ?_⟩
  field_simp
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The volume of directions that miss a fixed threshold is bounded by the
two integrated trace excesses. No pointwise or smooth convergence is needed. -/
theorem missed_stretch_measure {s : ℝ} (hs : 1 < s) (x y z w : X → ℝ)
    (hx : ∀ p, 0 < x p) (hz : ∀ p, 0 < z p)
    (hxy : ∀ p, 1 ≤ x p*y p) (hzw : ∀ p, 1 ≤ z p*w p)
    (hf : Integrable (fun p => x p+y p+z p+w p-4) μ)
    (hm : MeasurableSet {p | s^2*z p < x p}) :
    2*(s-1)^2/s * μ.real {p | s^2*z p < x p} ≤ ∫ p, x p+y p+z p+w p-4 ∂μ := by
  apply event_volume_budget hm hf
  · intro p
    linarith [dual_trace_tangent (hx p) (hxy p) 1, dual_trace_tangent (hz p) (hzw p) 1]
  · intro p hp
    exact trace_loss_of_missed_stretch hs (hx p) (hz p) (hxy p) (hzw p) (le_of_lt hp)

/-- The threshold is allowed to move down to zero separation. For example,
a quadratic trace excess and s−1 of order r^(2/3) give a missed mass of
order r^(2/3). The statement uses the measured trace budget itself. -/
theorem missed_mass_from_trace_budget {s : ℝ} (hs : 1 < s) (x y z w : X → ℝ)
    (hx : ∀ p, 0 < x p) (hz : ∀ p, 0 < z p)
    (hxy : ∀ p, 1 ≤ x p*y p) (hzw : ∀ p, 1 ≤ z p*w p)
    (hf : Integrable (fun p => x p+y p+z p+w p-4) μ)
    (hm : MeasurableSet {p | s^2*z p < x p}) :
    μ.real {p | s^2*z p < x p} ≤ (∫ p, x p+y p+z p+w p-4 ∂μ) * s / (2*(s-1)^2) := by
  have h₀ := sub_pos.mpr hs
  have hpos : 0 < s := lt_trans zero_lt_one hs
  apply (le_div_iff₀ (by positivity : 0 < 2*(s-1)^2)).mpr
  have h := missed_stretch_measure hs x y z w hx hz hxy hzw hf hm
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (2*(s-1)^2)] at h
  exact h

end CYDistortion
