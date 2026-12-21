module
public import OptimalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open MeasureTheory Set
namespace CYDistortion.Secant
set_option maxHeartbeats 1900000

private theorem ae_equal_of_comparison {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f g : Y → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hle : f ≤ᵐ[ν] g)
    (hi : (∫ y, g y ∂ν) ≤ ∫ y, f y ∂ν) : f =ᵐ[ν] g := by
  have hz : (∫ y, g y - f y ∂ν) = 0 := by
    rw [integral_sub hg hf,sub_eq_zero]
    exact le_antisymm hi (integral_mono_ae hf hg hle)
  have hnn : 0 ≤ᵐ[ν] (fun y => g y - f y) :=
    hle.mono fun _ h => sub_nonneg.mpr h
  have ht := (integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp hz
  exact ht.mono fun _ h => (sub_eq_zero.mp h).symm

theorem benefit_strict_clip {b x : ℝ} (hb : 0 < b) (hx : b < x) :
    benefit b x < benefit b (min x b) := by
  have hx' := hb.trans hx
  rw [min_eq_right hx.le,← sub_pos,benefit_diff hb hx'.le hb.le]
  apply div_pos _ (by positivity)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hx)
    (sub_neg.mpr (by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) (by positivity)))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {r : X → ℝ} {a : ℝ}

theorem optimal_support (ha : 0 < a) (hu : a ≤ 1) (hr : Continuous r)
    (hp : ∀ x, 0 ≤ r x) (he : (∫ x, r x ∂μ) = 1)
    (hw : ∀ t : ℝ, 0 < t → t*μ.real {x | t ≤ r x} ≤ a)
    (heq : (∫ x, lossAt (r x) ∂μ) = optimalLoss a) :
    ∀ᵐ x ∂μ, r x ≤ a/cutoffPoint a := by
  obtain ⟨h₀,h₁⟩ := cutoffPoint_bounds ha hu
  let b := a/cutoffPoint a
  have hb : 0 < b := div_pos ha h₀
  have hh (x : X) : 0 ≤ min (r x) b := le_min (hp x) hb.le
  have hw' (t : ℝ) (ht : 0 < t) : t*μ.real {x | t ≤ min (r x) b} ≤ a :=
    le_trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (show {x | t ≤ min (r x) b} ⊆ {x | t ≤ r x} from
        fun x h => (show t ≤ min (r x) b from h).trans (min_le_left _ _))) ht.le) (hw t ht)
  have hc := cap_dominates ha h₀ h₁ (hr.min continuous_const) hh hw'
  have hpos := fun x => ha.le.trans (cap_bounds ha h₀ h₁ x).1
  have hi : Integrable (fun x => benefit b (r x)) μ :=
    (benefit_continuous hr hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => benefit b (min (r x) b)) μ :=
    (benefit_continuous (hr.min continuous_const) hh).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj' : (∫ x, benefit b (min (r x) b) ∂μ) ≤ ∫ x, benefit b (r x) ∂μ := by
    apply hc.trans
    rw [benefit_identity _ (cap_continuous a h₀) hpos (cap_normalized ha hu),
      cap_reciprocal ha h₀ h₁,benefit_identity _ hr hp he]
    rw [loss_identity hr hp he] at heq
    unfold optimalLoss at heq
    unfold b
    linarith only [heq]
  have he' := ae_equal_of_comparison hi hj (ae_of_all _ (fun x => benefit_clip hb (hp x))) hj'
  filter_upwards [he'] with x hx
  exact le_of_not_gt (fun h => (benefit_strict_clip hb h).ne hx)

theorem optimal_tail_ae (ha : 0 < a) (hu : a ≤ 1) (hr : Continuous r)
    (hp : ∀ x, 0 ≤ r x) (he : (∫ x, r x ∂μ) = 1)
    (hw : ∀ t : ℝ, 0 < t → t*μ.real {x | t ≤ r x} ≤ a)
    (heq : (∫ x, lossAt (r x) ∂μ) = optimalLoss a) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 (a/cutoffPoint a)),
      μ.real {x | t ≤ r x} = min 1 (a/t) := by
  obtain ⟨h₀,h₁⟩ := cutoffPoint_bounds ha hu
  let b := a/cutoffPoint a
  let g := capDensity a (cutoffPoint a)
  have hi := hr.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable g uniformSegment :=
    (cap_continuous a h₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := optimal_support ha hu hr hp he hw heq
  have h1 := hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ hp) hc
  have h2 := hj.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ (fun x => ha.le.trans (cap_bounds ha h₀ h₁ x).1))
    (ae_of_all _ (fun x => (cap_bounds ha h₀ h₁ x).2))
  have he' : (∫ t in Ioc 0 b, uniformSegment.real {x | t ≤ g x}) ≤
      ∫ t in Ioc 0 b, μ.real {x | t ≤ r x} := by
    rw [← h1,← h2,he]
    exact (cap_normalized ha hu).le
  have hle : (fun t => μ.real {x | t ≤ r x}) ≤ᵐ[volume.restrict (Ioc 0 b)]
      (fun t => uniformSegment.real {x | t ≤ g x}) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold g
    rw [cap_tail ha h₀ ht.1 ht.2]
    exact le_min ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
      ((le_div_iff₀ ht.1).2 (by rw [mul_comm]; exact hw t ht.1))
  have he'' := ae_equal_of_comparison (tail_integrable μ r b)
    (tail_integrable uniformSegment g b) hle he'
  filter_upwards [he'',ae_restrict_mem measurableSet_Ioc] with t ht hm
  exact ht.trans (cap_tail ha h₀ hm.1 hm.2)

end CYDistortion.Secant
