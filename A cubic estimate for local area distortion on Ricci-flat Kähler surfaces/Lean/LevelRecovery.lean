module

public import CompactGap
import Mathlib.Tactic.Linarith

public section

open MeasureTheory Filter Set Topology

namespace CYDistortion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Lower the threshold by the uniform approximation error. The volumes of
    the perturbed superlevel sets then converge to the volume of the closed
    limiting superlevel, including all the mass on its boundary. -/
theorem shifted_superlevel_volume_tendsto
    (f : ℕ → X → ℝ) (g : X → ℝ) (e : ℕ → ℝ) (t : ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ n x, |f n x - g x| ≤ e n)
    (hmeas : ∀ n, MeasurableSet {x | t - e n ≤ f n x}) :
    Tendsto (fun n => μ.real {x | t - e n ≤ f n x}) atTop
      (𝓝 (μ.real {x | t ≤ g x})) := by
  let E : ℕ → Set X := fun n => {x | t - e n ≤ f n x}
  let F : Set X := {x | t ≤ g x}
  have hsub (n : ℕ) : F ⊆ E n := by
    intro x hx
    change t ≤ g x at hx
    change t - e n ≤ f n x
    linarith only [hx, (abs_le.mp (herr n x)).1]
  have hexc : ∀ x ∉ F, ∀ᶠ n in atTop, x ∉ E n := by
    intro x hx
    have hlt : g x < t := lt_of_not_ge hx
    have hsmall := (tendsto_order.mp he).2 ((t - g x) / 2)
      (half_pos (sub_pos.mpr hlt))
    filter_upwards [hsmall] with n hn
    change ¬ t - e n ≤ f n x
    apply not_le.mpr
    linarith only [hn, (abs_le.mp (herr n x)).2]
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun n =>
      hc.trans_le (measureReal_mono (hsub n) (measure_ne_top μ (E n)))
  · intro c hc
    exact eventually_event_volume_lt hmeas hexc hc

end CYDistortion
