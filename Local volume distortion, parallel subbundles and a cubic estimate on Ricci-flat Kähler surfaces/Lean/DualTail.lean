module
public import CapLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open MeasureTheory Set
namespace CYDistortion.Secant
set_option maxHeartbeats 1900000

@[expose] noncomputable def benefit (b x : ℝ) : ℝ :=
  1 - 1/(1+x) - x/(1+b)^2

theorem benefit_diff {b x y : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    benefit b y - benefit b x =
    (y-x)*((1+b)^2-(1+x)*(1+y))/((1+x)*(1+y)*(1+b)^2) := by
  unfold benefit
  field_simp
  ring

theorem benefit_strict {b : ℝ} (hb : 0 < b) : StrictMonoOn (benefit b) (Icc 0 b) := by
  intro x hx y hy hxy
  apply sub_pos.mp
  rw [benefit_diff hb hx.1 hy.1]
  have hx' := hx.1
  have hy' := hy.1
  apply div_pos _ (by positivity)
  apply mul_pos (sub_pos.mpr hxy)
  rw [sq]
  exact sub_pos.mpr (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (by linarith [hy.2]) (by linarith [hy.2]) (by positivity) (by positivity))

theorem benefit_clip {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    benefit b x ≤ benefit b (min x b) := by
  rcases le_total x b with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,← sub_nonneg,benefit_diff hb hx hb.le]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    (sub_nonpos.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem tail_integrable (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (c : ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ f x}) (Ioc 0 c) := by
  have hm : Antitone (fun t => μ.real {x | t ≤ f x}) :=
    fun _ _ h => measureReal_mono (fun x hx => h.trans hx)
  exact (AntitoneOn.integrableOn_isCompact isCompact_Icc (hm.antitoneOn _)).mono_set Ioc_subset_Icc_self

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem benefit_continuous {b : ℝ} {r : X → ℝ} (hr : Continuous r) (hp : ∀ x, 0 ≤ r x) :
    Continuous (fun x => benefit b (r x)) :=
  (continuous_const.sub (continuous_const.div (continuous_const.add hr)
    (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (hp x)).ne'))).sub (hr.div_const _)

theorem cap_dominates {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1)
    {r : X → ℝ} (hr : Continuous r) (hp : ∀ x, 0 ≤ r x)
    (hw : ∀ t : ℝ, 0 < t → t*μ.real {x | t ≤ r x} ≤ a) :
    (∫ x, benefit (a/h) (r x) ∂μ) ≤
      ∫ x, benefit (a/h) (capDensity a h x) ∂uniformSegment := by
  let b := a/h
  let f := fun x => benefit b (min (r x) b)
  let g := fun x => benefit b (capDensity a h x)
  have hb : 0 < b := div_pos ha hh
  have hf (x : X) : min (r x) b ∈ Icc 0 b := ⟨le_min (hp x) hb.le,min_le_right _ _⟩
  have hg (x : Segment) : capDensity a h x ∈ Icc 0 b :=
    ⟨ha.le.trans (cap_bounds ha hh hu x).1,(cap_bounds ha hh hu x).2⟩
  have hi : Integrable f μ :=
    (benefit_continuous (b := b) (hr.min continuous_const) (fun x => (hf x).1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable g uniformSegment :=
    (benefit_continuous (b := b) (cap_continuous a hh) (fun x => (hg x).1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := (benefit_strict hb).monotoneOn
  have hz : benefit b 0 = 0 := by simp [benefit]
  have he {x : ℝ} (hx : x ∈ Icc 0 b) : 0 ≤ benefit b x ∧ benefit b x ≤ benefit b b :=
    ⟨hz ▸ hmono (left_mem_Icc.mpr hb.le) hx hx.1,hmono hx (right_mem_Icc.mpr hb.le) hx.2⟩
  apply le_trans (b := ∫ x, f x ∂μ)
  · exact integral_mono ((benefit_continuous hr hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hi (fun x => benefit_clip hb (hp x))
  change _ ≤ ∫ x, g x ∂uniformSegment
  rw [hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (he (hf x)).1)
    (ae_of_all _ fun x => (he (hf x)).2),
    hj.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (he (hg x)).1)
    (ae_of_all _ fun x => (he (hg x)).2)]
  apply setIntegral_mono_on (tail_integrable _ _ _) (tail_integrable _ _ _) measurableSet_Ioc
  intro t ht
  have hc : ContinuousOn (benefit b) (Icc 0 b) :=
    (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one hx.1).ne'))).sub
      (continuousOn_id.div_const _)
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc hb.le hc
    (show t ∈ Icc (benefit b 0) (benefit b b) from ⟨hz.symm ▸ ht.1.le,ht.2⟩)
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (fun e => by
    rw [← e,hz] at heq
    exact ht.1.ne heq)
  have hsub : {x | t ≤ f x} ⊆ {x | s ≤ r x} := by
    intro x hx
    apply le_trans _ (min_le_left (r x) b)
    exact ((benefit_strict hb).le_iff_le hs (hf x)).mp (heq.le.trans hx)
  have hsub' : {x | s ≤ capDensity a h x} ⊆ {x | t ≤ g x} :=
    fun x hx => heq.ge.trans (hmono hs (hg x) hx)
  refine (measureReal_mono hsub).trans (le_trans ?_ (measureReal_mono hsub'))
  rw [cap_tail ha hh hs0 hs.2]
  exact le_min ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    ((le_div_iff₀ hs0).2 (by rw [mul_comm]; exact hw s hs0))

end CYDistortion.Secant
