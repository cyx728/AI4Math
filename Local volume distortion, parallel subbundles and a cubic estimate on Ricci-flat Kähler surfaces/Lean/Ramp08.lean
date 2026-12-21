module
public import Tail08
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Continuous near-extremizers for the probability estimate. -/
public section
open MeasureTheory Set
namespace CYDistortion.Secant
set_option maxHeartbeats 1600000

abbrev Segment := Set.Icc (0:ℝ) 1
@[expose] noncomputable def uniformSegment : Measure Segment :=
  Measure.comap Subtype.val (volume : Measure ℝ)

instance segment_probability : IsProbabilityMeasure uniformSegment where
  measure_univ := by
    rw [uniformSegment,comap_subtype_coe_apply measurableSet_Icc,
      Set.image_univ,Subtype.range_coe,Real.volume_Icc]
    norm_num

@[expose] noncomputable def ramp (h : ℝ) : C(Segment,ℝ) :=
  ⟨fun x => max (h-x.val) 0, (continuous_const.sub continuous_subtype_val).max continuous_const⟩

@[expose] noncomputable def testRoot (h : ℝ) : C(Segment,ℝ) :=
  ⟨fun x => Real.sqrt (1+h^2/2-ramp h x), (continuous_const.sub (ramp h).continuous).sqrt⟩

theorem ramp_moment {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    (∫ x, (ramp h x)^n ∂uniformSegment) = h^(n+1)/((n:ℝ)+1) := by
  let f := fun x : ℝ => (max (h-x) 0)^n
  have hc : Continuous f := ((continuous_const.sub continuous_id).max continuous_const).pow _
  change (∫ x : Segment, f x.val ∂Measure.comap Subtype.val (volume : Measure ℝ)) = _
  rw [integral_subtype_comap measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h 1)]
  have hl : (∫ x in (0:ℝ)..h, f x) = ∫ x in (0:ℝ)..h, (h-x)^n := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h0]
    intro x hx
    simp only [f,max_eq_left (sub_nonneg.mpr hx.2)]
  have hr : (∫ x in h..(1:ℝ), f x) = ∫ _ in h..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h1]
    intro x hx
    simp only [f,max_eq_right (sub_nonpos.mpr hx.1),zero_pow hn]
  rw [hl,hr,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) h]
  simp [integral_pow]

theorem testRoot_sq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (x : Segment) :
    (testRoot h x)^2 = 1+h^2/2-ramp h x := by
  have hm : ramp h x ≤ h := max_le (sub_le_self h x.property.1) h0
  exact Real.sq_sqrt (by linarith [sq_nonneg h])

theorem testRoot_energy {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (∫ x, (testRoot h x)^2 ∂uniformSegment) = 1 := by
  have hr := ramp_moment h0 h1 (n := 1) (by decide)
  norm_num at hr
  have hi := (ramp h).continuous.integrable_of_hasCompactSupport
    (μ := uniformSegment) (HasCompactSupport.of_compactSpace _)
  simp_rw [testRoot_sq h0 h1]
  rw [integral_sub (integrable_const _) hi,hr,integral_const,probReal_univ,one_smul]
  ring

theorem testRoot_level {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (s : ℝ) (hs : 0 < s) :
    levelCharge uniformSegment (testRoot h) s ≤ (1-h/2+h^2/4)^2 := by
  let u := s^2-1-h^2/2+h
  let E := {x : Segment | s ≤ testRoot h x}
  have hsub : Subtype.val '' E ⊆ Icc u 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' := pow_le_pow_left₀ hs.le (show s ≤ testRoot h x from hx) 2
    rw [testRoot_sq h0 h1] at hx'
    have hr : h-x.val ≤ ramp h x := le_max_left _ _
    exact ⟨by unfold u; linarith only [hx',hr],x.property.2⟩
  have hm : uniformSegment.real E ≤ ENNReal.toReal (ENNReal.ofReal (1-u)) := by
    rw [Measure.real,uniformSegment,comap_subtype_coe_apply measurableSet_Icc,
      ← Real.volume_Icc (a := u) (b := 1)]
    exact ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  change s^2 * uniformSegment.real E ≤ _
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg s)).trans
  rcases le_total u 1 with hu|hu
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
    unfold u
    linarith only [sq_nonneg (s^2-(1-h/2+h^2/4))]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hu),ENNReal.toReal_zero,mul_zero]
    exact sq_nonneg _

theorem testRoot_variance {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (∫ x, (1-(testRoot h x)^2)^2 ∂uniformSegment) = h^3/3-h^4/4 := by
  have hr := ramp_moment h0 h1 (n := 1) (by decide)
  have hr' := ramp_moment h0 h1 (n := 2) (by decide)
  norm_num at hr hr'
  have hi := (ramp h).continuous.integrable_of_hasCompactSupport
    (μ := uniformSegment) (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun x => (ramp h x)^2) uniformSegment :=
    ((ramp h).continuous.pow 2).integrable_of_hasCompactSupport
    (μ := uniformSegment) (HasCompactSupport.of_compactSpace _)
  have he (x : Segment) : (1-(testRoot h x)^2)^2 =
      (ramp h x)^2-h^2*ramp h x+h^4/4 := by rw [testRoot_sq h0 h1]; ring
  have hsub : Integrable (fun x => (ramp h x)^2-h^2*ramp h x) uniformSegment :=
    hi'.sub (hi.const_mul _)
  simp_rw [he]
  rw [integral_add hsub (integrable_const _),integral_sub hi' (hi.const_mul _),
    integral_const_mul,hr,hr',integral_const,probReal_univ,one_smul]
  ring

end CYDistortion.Secant
