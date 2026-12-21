module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open MeasureTheory Filter Set
open scoped Topology

namespace CYDistortion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Local convergence off a null set suffices: if almost every point eventually
belongs to a sequence of measurable events, their volumes tend to one. -/
theorem event_volume_tends_to_one {E : ℕ → Set X}
    (hmeas : ∀ n, MeasurableSet (E n))
    (hevent : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ E n) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 1) := by
  classical
  let I := fun n => (E n).indicator (fun _ : X => (1:ℝ))
  have hi (n : ℕ) : AEStronglyMeasurable (I n) μ :=
    aestronglyMeasurable_const.indicator (hmeas n)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖I n x‖ ≤ (1:ℝ) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ E n <;> simp [I, hx]
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => I n x) atTop (𝓝 (1:ℝ)) := by
    filter_upwards [hevent] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    simp [I, hn]
  have h := tendsto_integral_of_dominated_convergence (fun _ : X => (1:ℝ)) hi
    (integrable_const 1) hb ht
  simpa [I, integral_indicator_const, hmeas, smul_eq_mul] using h

/-- Obstruction to a uniform improvement. For each fixed threshold m take the
smooth-metric limit j first; only then send m to the extremal threshold.
This does not require convergence on the critical level set itself. -/
theorem no_uniform_improvement {E : ℕ → ℕ → Set X} {cost budget : ℕ → ℝ}
    {limit : ℝ} (hpos : 0 < limit)
    (hcost : Tendsto cost atTop (𝓝 limit))
    (hbudget : Tendsto budget atTop (𝓝 limit))
    (hm : ∀ m j, MeasurableSet (E m j))
    (he : ∀ m, ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E m j)
    {q : ℝ} (hq : q < 1) :
    ∃ m j, q * budget j < cost m * μ.real (E m j) := by
  by_contra! hbad
  have hlim (m : ℕ) : cost m ≤ q * limit := by
    have hp := event_volume_tends_to_one (hm m) (he m)
    have h := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul hp) (tendsto_const_nhds.mul hbudget) (hbad m)
    simpa using h
  have h := le_of_tendsto_of_tendsto' hcost tendsto_const_nhds hlim
  exact (lt_irrefl limit) (h.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hq) hpos]))

/-- Hold the observation threshold fixed. The orbifold models approach the
critical amplitude from above and are approximated by smooth metrics. -/
theorem no_uniform_improvement_fixed_threshold
    {E : ℕ → ℕ → Set X} {budget : ℕ → ℕ → ℝ} {orbifoldBudget : ℕ → ℝ}
    {cost : ℝ} (hpos : 0 < cost)
    (horb : Tendsto orbifoldBudget atTop (𝓝 cost))
    (hsmooth : ∀ m, Tendsto (budget m) atTop (𝓝 (orbifoldBudget m)))
    (hm : ∀ m j, MeasurableSet (E m j))
    (he : ∀ m, ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E m j)
    {q : ℝ} (hq : q < 1) :
    ∃ m j, q * budget m j < cost * μ.real (E m j) := by
  by_contra! hbad
  have hlim (m : ℕ) : cost ≤ q * orbifoldBudget m := by
    have hp := event_volume_tends_to_one (hm m) (he m)
    have h := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul hp) (tendsto_const_nhds.mul (hsmooth m)) (hbad m)
    simpa using h
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul horb) hlim
  exact (lt_irrefl cost) (h.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hq) hpos]))

/-- On the Kummer intersection plane, (x H₁ + y H₂)² = xy since
H₁² = H₂² = 0 and H₁ H₂ = 1/2. This is the midpoint deficit for
the classes (1,1) and (a,1/a). -/
@[expose] noncomputable def kummerMidpointDeficit (a : ℝ) : ℝ :=
  (1+a)/2 * ((1+a⁻¹)/2) - 1

theorem kummer_deficit_formula {a : ℝ} (ha : 0 < a) :
    kummerMidpointDeficit a = (a-1)^2 / (4*a) := by
  unfold kummerMidpointDeficit
  field_simp
  ring

/-- For a fixed critical relative eigenvalue v>1, models with amplitudes
converging to v have exactly the limiting budget needed for saturation. -/
theorem kummer_fixed_threshold_obstruction
    {E : ℕ → ℕ → Set X} {budget : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {v : ℝ}
    (hv : 1 < v) (ha : Tendsto a atTop (𝓝 v))
    (hsmooth : ∀ m, Tendsto (budget m) atTop (𝓝 (kummerMidpointDeficit (a m))))
    (hm : ∀ m j, MeasurableSet (E m j))
    (he : ∀ m, ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E m j)
    {q : ℝ} (hq : q < 1) :
    ∃ m j, q * budget m j < kummerMidpointDeficit v * μ.real (E m j) := by
  have hpos : 0 < v := lt_trans zero_lt_one hv
  apply no_uniform_improvement_fixed_threshold (orbifoldBudget := fun m => kummerMidpointDeficit (a m))
    _ _ hsmooth hm he hq
  · rw [kummer_deficit_formula hpos]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hv)) (mul_pos (by norm_num) hpos)
  · unfold kummerMidpointDeficit
    exact ((((tendsto_const_nhds.add ha).div_const 2).mul
      ((tendsto_const_nhds.add (ha.inv₀ hpos.ne')).div_const 2)).sub tendsto_const_nhds)

/-- The local sharp constant approaches one when a unit-amplitude bulk
direction is recovered almost everywhere without a loss in its energy. -/
theorem local_surface_constant_tends_to_one
    (amplitude : ℕ → X → ℝ) (energy Q : ℕ → ℝ)
    (he : Tendsto energy atTop (𝓝 1))
    (ha : ∀ᵐ x ∂μ, Tendsto (fun j => amplitude j x) atTop (𝓝 1))
    (hm : ∀ t j, MeasurableSet {x | t ≤ amplitude j x})
    (hupper : ∀ j, Q j ≤ 1)
    (hvariational : ∀ j t, 0 < t → t < 1 →
      t^2 * μ.real {x | t ≤ amplitude j x} / energy j ≤ Q j) :
    Tendsto Q atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    let t : ℝ := (3 + max c 0) / 4
    have ha0 := le_max_right c (0:ℝ)
    have hac := le_max_left c (0:ℝ)
    have hm1 : max c 0 < 1 := max_lt hc zero_lt_one
    have ht : 0 < t := by dsimp [t]; linarith
    have ht' : t < 1 := by dsimp [t]; linarith
    have hct : c < t^2 := by
      have hlin : c < 2*t-1 := by dsimp [t]; linarith
      nlinarith [sq_nonneg (t-1)]
    have hev : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ {y | t ≤ amplitude j y} := by
      filter_upwards [ha] with x hx
      filter_upwards [(tendsto_order.mp hx).1 t ht'] with j hj
      exact hj.le
    have hvol := event_volume_tends_to_one (hm t) hev
    have hratio : Tendsto (fun j => t^2 * μ.real {x | t ≤ amplitude j x} / energy j)
        atTop (𝓝 (t^2)) := by
      simpa [Pi.div_def, Pi.mul_def] using
        ((tendsto_const_nhds (x := t^2)).mul hvol).div he one_ne_zero
    filter_upwards [(tendsto_order.mp hratio).1 c hct] with j hj
    exact hj.trans_le (hvariational j t ht ht')
  · intro c hc
    exact Eventually.of_forall fun j => (hupper j).trans_lt hc

/-- A uniform amplitude error v and an excluded volume fraction w give an
explicit one-sided error, as used on Hattori's Kummer gluing family. -/
theorem gap_bound_from_bulk {Q v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hQ : (1-v)^2 * (1-w) ≤ Q) : 1-Q ≤ 2*v + w := by
  have h := mul_le_mul_of_nonneg_right
    (show 1-2*v ≤ (1-v)^2 by nlinarith [sq_nonneg v]) (sub_nonneg.mpr hw')
  nlinarith [mul_nonneg hv hw]

end CYDistortion
