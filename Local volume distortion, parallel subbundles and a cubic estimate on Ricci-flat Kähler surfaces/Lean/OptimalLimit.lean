module

public import LevelRecovery
public import IntegratedLimit
import Mathlib.Tactic.FieldSimp

public section

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace CYDistortion

private theorem cancel_midpoint_scale (a m b d : ℝ) (hd : d ≠ 0) :
    (a / d ^ 2) * m / (b / d ^ 2) = a * m / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hd, hb]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Closed-threshold recovery for the unscaled ratios. The numerator and the budget
are each normalized by the same nonzero quadratic scale. -/
theorem shifted_midpoint_ratio_tendsto
    (f : ℕ → X → ℝ) (g : X → ℝ) (e : ℕ → ℝ) (t : ℝ)
    (he : Tendsto e atTop (𝓝 0)) (herr : ∀ j x, |f j x - g x| ≤ e j)
    (hm : ∀ j, MeasurableSet {x | t - e j ≤ f j x})
    (cost budget d : ℕ → ℝ) (c b : ℝ) (hd₀ : ∀ j, d j ≠ 0)
    (hc : Tendsto (fun j => cost j / (d j) ^ 2) atTop (𝓝 c))
    (hb : Tendsto (fun j => budget j / (d j) ^ 2) atTop (𝓝 b)) (hbpos : 0 < b) :
    Tendsto (fun j => cost j * μ.real {x | t - e j ≤ f j x} / budget j) atTop
      (𝓝 (c * μ.real {x | t ≤ g x} / b)) := by
  have hv := shifted_superlevel_volume_tendsto (μ := μ) f g e t he herr hm
  exact ((hc.mul hv).div hb hbpos.ne').congr' (Eventually.of_forall fun j =>
    cancel_midpoint_scale _ _ _ _ (hd₀ j))

/-- Recovery with the spectral budget supplied by the integrated midpoint limit. -/
theorem shifted_spectral_midpoint_ratio_tendsto {ι : Type*} [Fintype ι]
    (f : ℕ → X → ℝ) (g : X → ℝ) (e : ℕ → ℝ) (t : ℝ)
    (he : Tendsto e atTop (𝓝 0)) (herr : ∀ j x, |f j x - g x| ≤ e j)
    (hm : ∀ j, MeasurableSet {x | t - e j ≤ f j x})
    (cost budget d : ℕ → ℝ) (c : ℝ)
    (h : ι → ℕ → X → ℝ) (v : ι → X → ℝ) (M : ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0) (hd₁ : ∀ j, |d j| ≤ 1)
    (hh : ∀ i j, Measurable (h i j)) (hM : ∀ j, ∀ᵐ x ∂μ, ∀ i, |h i j x| ≤ M)
    (hv : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => h i j x) atTop (𝓝 (v i x)))
    (hc : Tendsto (fun j => cost j / (d j) ^ 2) atTop (𝓝 c))
    (hbudget : ∀ j, budget j / (d j) ^ 2 =
      ∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ)
    (hbpos : 0 < (∫ x, ∑ i, (v i x) ^ 2 ∂μ) / 8) :
    Tendsto (fun j => cost j * μ.real {x | t - e j ≤ f j x} / budget j) atTop
      (𝓝 (c * μ.real {x | t ≤ g x} / ((∫ x, ∑ i, (v i x) ^ 2 ∂μ) / 8))) := by
  apply shifted_midpoint_ratio_tendsto f g e t he herr hm cost budget d c _ hd₀ hc _ hbpos
  exact (integrated_midpoint_quadratic_limit d h v M hd hd₀ hd₁ hh hM hv).congr'
    (Eventually.of_forall fun j => (hbudget j).symm)

/-- Any subsequential mass limit for moving thresholds bounds the corresponding ratio
by the mass of the limiting closed event, including when the threshold is an atom. -/
theorem moving_midpoint_ratio_cluster_bound
    (f : ℕ → X → ℝ) (g : X → ℝ) (s : ℕ → ℝ) (t : ℝ)
    (hf : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) (hs : Tendsto s atTop (𝓝 t))
    (hm : ∀ j, MeasurableSet {x | s j ≤ f j x})
    (cost budget d : ℕ → ℝ) (c b p : ℝ) (hd₀ : ∀ j, d j ≠ 0)
    (hc : Tendsto (fun j => cost j / (d j) ^ 2) atTop (𝓝 c)) (hc₀ : 0 ≤ c)
    (hb : Tendsto (fun j => budget j / (d j) ^ 2) atTop (𝓝 b)) (hbpos : 0 < b)
    (hp : Tendsto (fun j => μ.real {x | s j ≤ f j x}) atTop (𝓝 p)) :
    Tendsto (fun j => cost j * μ.real {x | s j ≤ f j x} / budget j) atTop
      (𝓝 (c * p / b)) ∧ c * p / b ≤ c * μ.real {x | t ≤ g x} / b := by
  have hex : ∀ x ∉ {x | t ≤ g x}, ∀ᶠ j in atTop, x ∉ {x | s j ≤ f j x} := by
    intro x hx
    change ¬ t ≤ g x at hx
    obtain ⟨q, hq₁, hq₂⟩ := exists_between (lt_of_not_ge hx)
    filter_upwards [(tendsto_order.mp (hf x)).2 q hq₁, (tendsto_order.mp hs).1 q hq₂]
      with j hj₁ hj₂
    exact not_le.mpr (hj₁.trans hj₂)
  have hp_le : p ≤ μ.real {x | t ≤ g x} := by
    by_contra! hbad
    obtain ⟨q, hq₁, hq₂⟩ := exists_between hbad
    have hless := eventually_event_volume_lt (μ := μ) hm hex hq₁
    have hlarge := (tendsto_order.mp hp).1 q hq₂
    obtain ⟨j, hj₁, hj₂⟩ := (hless.and hlarge).exists
    exact lt_asymm hj₁ hj₂
  exact ⟨((hc.mul hp).div hb hbpos.ne').congr' (Eventually.of_forall fun j =>
    cancel_midpoint_scale _ _ _ _ (hd₀ j)),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hc₀) hbpos.le⟩

end CYDistortion
