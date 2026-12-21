module
public import Ramp08
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open MeasureTheory Set
namespace CYDistortion.Secant
set_option maxHeartbeats 1900000

@[expose] noncomputable def capDensity (a h : ℝ) (x : Segment) : ℝ :=
  a / max h x.val

variable {a h : ℝ}

theorem cap_bounds (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (x : Segment) :
    a ≤ capDensity a h x ∧ capDensity a h x ≤ a/h := by
  have hm := lt_of_lt_of_le hh (le_max_left h x.val)
  exact ⟨(le_div_iff₀ hm).2 (mul_le_of_le_one_right ha.le (max_le hu x.property.2)),
    div_le_div_of_nonneg_left ha.le hh (le_max_left _ _)⟩

theorem cap_continuous (a : ℝ) (hh : 0 < h) : Continuous (capDensity a h) :=
  continuous_const.div (continuous_const.max continuous_subtype_val)
    (fun x => (lt_of_lt_of_le hh (le_max_left h x.val)).ne')

theorem cap_tail (ha : 0 < a) (hh : 0 < h) {t : ℝ} (ht : 0 < t) (ht' : t ≤ a/h) :
    uniformSegment.real {x | t ≤ capDensity a h x} = min 1 (a/t) := by
  have hi : Subtype.val '' {x | t ≤ capDensity a h x} = Icc 0 (min 1 (a/t)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hl := (le_div_iff₀ (lt_of_lt_of_le hh (le_max_left h x.val))).mp hx
      refine ⟨x.property.1,le_min x.property.2 ((le_div_iff₀ ht).2 ?_)⟩
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le).trans hl
    · intro hy
      obtain ⟨h₁,h₂⟩ := le_min_iff.mp hy.2
      refine ⟨⟨y,hy.1,h₁⟩,?_,rfl⟩
      change t ≤ a / max h y
      rw [le_div_iff₀ (lt_of_lt_of_le hh (le_max_left h y)),mul_comm,← le_div_iff₀ ht]
      exact max_le ((le_div_iff₀ ht).2 (by rw [mul_comm]; exact (le_div_iff₀ hh).1 ht')) h₂
  rw [Measure.real,uniformSegment,comap_subtype_coe_apply measurableSet_Icc,hi,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (le_min zero_le_one (div_pos ha ht).le)]

theorem cap_budget (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) {t : ℝ} (ht : 0 < t) :
    t * uniformSegment.real {x | t ≤ capDensity a h x} ≤ a := by
  rcases le_or_gt t (a/h) with hle|hgt
  · rw [cap_tail ha hh ht hle,mul_comm,← le_div_iff₀ ht]
    exact min_le_right _ _
  have he : {x | t ≤ capDensity a h x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => hgt.not_ge (le_trans hx (cap_bounds ha hh hu x).2)
  simpa [he] using ha.le

theorem cap_mean (a : ℝ) (hh : 0 < h) (hu : h ≤ 1) :
    (∫ x, capDensity a h x ∂uniformSegment) = a+a*Real.log (1/h) := by
  let f := fun x : ℝ => a / max h x
  have hc : Continuous f := continuous_const.div (continuous_const.max continuous_id)
    (fun x => (lt_of_lt_of_le hh (le_max_left h x)).ne')
  change (∫ x : Segment, f x.val ∂Measure.comap Subtype.val (volume : Measure ℝ)) = _
  rw [integral_subtype_comap measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h 1)]
  have hl : (∫ x in (0:ℝ)..h, f x) = ∫ _ in (0:ℝ)..h, a/h := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro x hx
    simp only [f,max_eq_left hx.2]
  have hr : (∫ x in h..(1:ℝ), f x) = ∫ x in h..(1:ℝ), a*x⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro x hx
    simp only [f,max_eq_right hx.1,div_eq_mul_inv]
  rw [hl,hr,intervalIntegral.integral_const_mul,integral_inv_of_pos hh zero_lt_one,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel₀ _ hh.ne']

theorem cap_reciprocal (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) :
    (∫ x, 1/(1+capDensity a h x) ∂uniformSegment) =
    1 - a/(1+a/h) - a*Real.log ((a+1)/(a+h)) := by
  let f := fun x : ℝ => 1/(1+a/max h x)
  have hp (x : ℝ) := lt_of_lt_of_le hh (le_max_left h x)
  have hc : Continuous f := continuous_const.div (continuous_const.add
    (continuous_const.div (continuous_const.max continuous_id) (fun x => (hp x).ne')))
    (fun x => (add_pos zero_lt_one (div_pos ha (hp x))).ne')
  change (∫ x : Segment, f x.val ∂Measure.comap Subtype.val (volume : Measure ℝ)) = _
  rw [integral_subtype_comap measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h 1)]
  have hl : (∫ x in (0:ℝ)..h, f x) = ∫ _ in (0:ℝ)..h, 1/(1+a/h) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh.le]
    intro x hx
    simp only [f,max_eq_left hx.2]
  have hr : (∫ x in h..(1:ℝ), f x) = ∫ x in h..(1:ℝ), 1-a*(a+x)⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro x hx
    have hx' := hh.trans_le hx.1
    simp only [f,max_eq_right hx.1]
    field_simp
    ring
  have hi : IntervalIntegrable (fun x => (a+x)⁻¹) volume h 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact (continuous_const.add continuous_id).continuousOn.inv₀
      (fun x hx => (add_pos ha (hh.trans_le hx.1)).ne')
  rw [hl,hr,intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left
      (fun x : ℝ => x⁻¹) a,integral_inv_of_pos (add_pos ha hh) (add_pos ha zero_lt_one),
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

end CYDistortion.Secant
