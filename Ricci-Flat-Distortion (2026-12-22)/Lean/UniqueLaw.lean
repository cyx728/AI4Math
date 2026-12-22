module
public import EqualityLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open MeasureTheory Set
namespace CYDistortion.Secant
set_option maxHeartbeats 1900000

open Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {r : X → ℝ} {a : ℝ}

theorem closed_tail_left (hr : Measurable r) (t : ℝ) :
    Tendsto (fun s => μ.real {x | s ≤ r x}) (𝓝[<] t) (𝓝 (μ.real {x | t ≤ r x})) := by
  let f := fun s : ℝ => ({x | s ≤ r x} : Set X).indicator (1 : X → ℝ)
  have hm (s : ℝ) : MeasurableSet {x | s ≤ r x} := measurableSet_le measurable_const hr
  have hi (s : ℝ) : (∫ x, f s x ∂μ) = μ.real {x | s ≤ r x} := integral_indicator_one (hm s)
  simp_rw [← hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun s => (measurable_const.indicator (hm s)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun x => by
      by_cases hx : s ≤ r x <;> simp [f,hx]
  · exact integrable_const _
  · refine ae_of_all _ fun x => ?_
    apply tendsto_const_nhds.congr'
    rcases le_or_gt t (r x) with hx|hx
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hh : s ≤ r x := le_trans (le_of_lt (show s < t from hs)) hx
      simp [f,hx,hh]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with s hs
      have hh : r x < s := hs
      simp [f,hx.not_ge,hh.not_ge]

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

theorem optimal_tail_unique (ha : 0 < a) (hu : a ≤ 1) (hr : Continuous r)
    (hp : ∀ x, 0 ≤ r x) (he : (∫ x, r x ∂μ) = 1)
    (hw : ∀ t : ℝ, 0 < t → t*μ.real {x | t ≤ r x} ≤ a)
    (heq : (∫ x, lossAt (r x) ∂μ) = optimalLoss a) (t : ℝ) :
    μ.real {x | t ≤ r x} =
    uniformSegment.real {x | t ≤ capDensity a (cutoffPoint a) x} := by
  obtain ⟨h₀,h₁⟩ := cutoffPoint_bounds ha hu
  let b := a/cutoffPoint a
  let g := capDensity a (cutoffPoint a)
  rcases le_or_gt t 0 with h|h
  · have h1 : {x | t ≤ r x} = univ := Set.eq_univ_of_forall (fun x => h.trans (hp x))
    have h2 : {x | t ≤ capDensity a (cutoffPoint a) x} = univ :=
      Set.eq_univ_of_forall (fun x => h.trans (ha.le.trans (cap_bounds ha h₀ h₁ x).1))
    rw [h1,h2,probReal_univ,probReal_univ]
  rcases le_or_gt t b with ht|ht
  · apply tendsto_nhds_unique_of_frequently_eq (closed_tail_left hr.measurable t)
      (closed_tail_left (cap_continuous a h₀).measurable t)
    intro hn
    obtain ⟨l,hl,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
    have hnul := ae_iff.mp (optimal_tail_ae ha hu hr hp he hw heq)
    rw [Measure.restrict_apply' measurableSet_Ioc] at hnul
    have hsub' : Ioo (max l 0) t ⊆ {s | ¬ μ.real {x | s ≤ r x} = min 1 (a/s)} ∩ Ioc 0 b := by
      intro s hs
      have hs' := lt_of_le_of_lt (le_max_right l 0) hs.1
      have hst := hs.2.le.trans ht
      refine ⟨?_,hs',hst⟩
      intro hbad
      exact hsub (show s ∈ Ioo l t from ⟨lt_of_le_of_lt (le_max_left _ _) hs.1,hs.2⟩)
        (hbad.trans (cap_tail ha h₀ hs' hst).symm)
    have hz := measure_mono_null hsub' hnul
    rw [Real.volume_Ioo] at hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (show l < t from hl) h)))) hz
  have he₁ : μ {x | t ≤ r x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [optimal_support ha hu hr hp he hw heq] with x hx
    exact (lt_of_le_of_lt hx ht).not_ge
  have he₂ : {x | t ≤ g x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun x => (lt_of_le_of_lt (cap_bounds ha h₀ h₁ x).2 ht).not_ge)
  change _ = uniformSegment.real {x | t ≤ g x}
  rw [he₂,measureReal_empty,measureReal_def,he₁,ENNReal.toReal_zero]

end CYDistortion.Secant
