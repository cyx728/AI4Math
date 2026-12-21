module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

public section

open MeasureTheory Filter Set Topology

namespace CYDistortion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Pointwise exclusion outside F gives an upper bound on the volumes of
measurable events, even when the limiting threshold has positive mass. -/
theorem eventually_event_volume_lt {E : ℕ → Set X} {F : Set X}
    (hE : ∀ n, MeasurableSet (E n))
    (hexclude : ∀ x ∉ F, ∀ᶠ n in atTop, x ∉ E n)
    {r : ℝ} (hr : μ.real F < r) :
    ∀ᶠ n in atTop, μ.real (E n) < r := by
  classical
  let T : ℕ → Set X := fun n => ⋃ m : ℕ, ⋃ (_ : n ≤ m), E m
  have hmeas (n : ℕ) : MeasurableSet (T n) :=
    MeasurableSet.iUnion (fun m => MeasurableSet.iUnion (fun _ => hE m))
  have hanti : Antitone T := by
    intro n m hnm x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨hmj, hxj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hnm.trans hmj, hxj⟩⟩
  have hsub : (⋂ n, T n) ⊆ F := by
    intro x hx
    by_contra hnot
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hexclude x hnot)
    obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨hnm, hxm⟩ := mem_iUnion.mp hm
    exact hn m hnm hxm
  have hconv := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  have hreal : Tendsto (fun n => μ.real (T n)) atTop (𝓝 (μ.real (⋂ n, T n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hconv
  have hsmall := (tendsto_order.mp hreal).2 r ((measureReal_mono hsub).trans_lt hr)
  filter_upwards [hsmall] with n hn
  have hEn : E n ⊆ T n := fun x hx =>
    mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  exact (measureReal_mono hEn (measure_ne_top μ (T n))).trans_lt hn

variable {P : Type*} [TopologicalSpace P]

/-- A field of closed-threshold events gives an upper semicontinuous volume
provided each point outside the limiting event is eventually excluded. -/
theorem upperSemicontinuous_event_volume [FirstCountableTopology P]
    {E : P → Set X} (hE : ∀ p, MeasurableSet (E p))
    (hexclude : ∀ p (v : ℕ → P), Tendsto v atTop (𝓝 p) →
      ∀ x ∉ E p, ∀ᶠ n in atTop, x ∉ E (v n)) :
    UpperSemicontinuous (fun p => μ.real (E p)) := by
  intro p r hr
  apply eventually_iff_seq_eventually.mpr
  intro v hv
  exact eventually_event_volume_lt (fun n => hE (v n)) (hexclude p v hv) hr

/-- The event measure at a moving closed superlevel is upper semicontinuous
in the parameter. No continuity or absolute continuity of the distribution
of the score at the threshold is needed. -/
theorem upperSemicontinuous_superlevel_volume [FirstCountableTopology P]
    {score : P → X → ℝ} {threshold : P → ℝ}
    (hscore : ∀ x, Continuous (fun p => score p x))
    (hthreshold : Continuous threshold)
    (hevents : ∀ p, MeasurableSet {x | threshold p ≤ score p x}) :
    UpperSemicontinuous (fun p => μ.real {x | threshold p ≤ score p x}) := by
  apply upperSemicontinuous_event_volume hevents
  intro p v hv x hx
  have hx' : score p x < threshold p := lt_of_not_ge hx
  have hopen := isOpen_lt (hscore x) hthreshold
  have hnear : {z | score z x < threshold z} ∈ 𝓝 p := hopen.mem_nhds hx'
  filter_upwards [hv hnear] with n hn
  exact not_le_of_gt hn

/-- A strictly subunit upper semicontinuous ratio on a compact family
has a uniform positive strict subunit upper bound, including empty families. -/
theorem compact_uniform_gap {K : Set P} {ratio : P → ℝ}
    (hK : IsCompact K) (husc : UpperSemicontinuousOn ratio K)
    (hstrict : ∀ p ∈ K, ratio p < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ p ∈ K, ratio p ≤ q := by
  by_cases hne : K.Nonempty
  · obtain ⟨p, hp, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hK husc
    refine ⟨max (1 / 2) (ratio p), lt_of_lt_of_le (half_pos zero_lt_one) (le_max_left _ _),
      max_lt (half_lt_self zero_lt_one) (hstrict p hp), ?_⟩
    exact fun z hz => (isMaxOn_iff.mp hmax z hz).trans (le_max_right _ _)
  · exact ⟨1/2, half_pos zero_lt_one, half_lt_self zero_lt_one,
      fun p hp => False.elim (hne ⟨p, hp⟩)⟩

end CYDistortion

