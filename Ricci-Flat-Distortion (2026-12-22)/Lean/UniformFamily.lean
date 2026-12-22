module

public import CompactGap
public import TangentRigidity

public section

open MeasureTheory Filter Set Topology

namespace CYDistortion

variable {X P : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [TopologicalSpace P] [FirstCountableTopology P]

/-- A compact family of normalized costs admits a single strict improvement
of the exceptional-volume bound. A moving closed superlevel defines each
event. The pointwise hypotheses exclude only the explicit equality model:
the whole space is exceptional and the normalized cost is identically one. -/
theorem uniform_closed_event_family
    {K : Set P} (hK : IsCompact K)
    (score : P → X → ℝ) (threshold : P → ℝ) (cost : P → X → ℝ)
    (hparam : ∀ x, Continuous (fun p => score p x))
    (hspace : ∀ p, Continuous (score p)) (hthreshold : Continuous threshold)
    (hmean : ContinuousOn (fun p => ∫ x, cost p x ∂μ) K)
    (hpos : ∀ p ∈ K, 0 < ∫ x, cost p x ∂μ)
    (hint : ∀ p ∈ K, Integrable (cost p) μ)
    (hcont : ∀ p ∈ K, Continuous (cost p))
    (hcost0 : ∀ p ∈ K, ∀ x, 0 ≤ cost p x)
    (hcostE : ∀ p ∈ K, ∀ x, threshold p ≤ score p x → 1 ≤ cost p x)
    (hexclude : ∀ p ∈ K, {x | threshold p ≤ score p x} = Set.univ →
      ¬ (∀ x, cost p x = 1)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ p ∈ K,
      μ.real {x | threshold p ≤ score p x} ≤ q * ∫ x, cost p x ∂μ := by
  let E : P → Set X := fun p => {x | threshold p ≤ score p x}
  let b : P → ℝ := fun p => ∫ x, cost p x ∂μ
  have hclosed (p : P) : IsClosed (E p) := isClosed_le continuous_const (hspace p)
  have husc : UpperSemicontinuous (fun p => μ.real (E p)) :=
    upperSemicontinuous_superlevel_volume hparam hthreshold (fun p => (hclosed p).measurableSet)
  have hstrict (p : P) (hp : p ∈ K) : μ.real (E p) < b p := by
    have hbase := event_volume_budget (hclosed p).measurableSet (hint p hp)
      (hcost0 p hp) (hcostE p hp)
    refine lt_of_le_of_ne (by simpa only [one_mul] using hbase) ?_
    intro heq
    obtain ⟨hall, hconst⟩ := closed_event_budget_equality (hclosed p) (hint p hp)
      (hcont p hp) (hcost0 p hp) zero_lt_one (hcostE p hp) (hpos p hp)
      (by simpa only [one_mul] using heq)
    exact hexclude p hp hall hconst
  -- A variable positive denominator preserves upper semicontinuity here.
  -- At a strict upper bound r, separate the event volume from r*b by c.
  have hratio : UpperSemicontinuousOn (fun p => μ.real (E p) / b p) K := by
    intro p hp r hr
    obtain ⟨c, hleft, hright⟩ := exists_between ((div_lt_iff₀ (hpos p hp)).mp hr)
    have hsmall : ∀ᶠ z in 𝓝[K] p, μ.real (E z) < c :=
      (husc p c hleft).filter_mono nhdsWithin_le_nhds
    have hlimits : Tendsto (fun z => r * b z) (𝓝[K] p) (𝓝 (r * b p)) :=
      tendsto_const_nhds.mul (hmean p hp)
    have hlarge : ∀ᶠ z in 𝓝[K] p, c < r * b z := (tendsto_order.mp hlimits).1 c hright
    filter_upwards [hsmall, hlarge, self_mem_nhdsWithin] with z hzL hzR hzK
    exact (div_lt_iff₀ (hpos z hzK)).mpr (hzL.trans hzR)
  obtain ⟨q, hqpos, hqlt, hq⟩ := compact_uniform_gap hK hratio (fun p hp =>
    (div_lt_one (hpos p hp)).mpr (hstrict p hp))
  exact ⟨q, hqpos, hqlt, fun p hp => (div_le_iff₀ (hpos p hp)).mp (hq p hp)⟩

end CYDistortion

