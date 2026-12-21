module
public import KummerModel
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-! Draft. Slice the real four-torus by coordinate circles.
Only values off the fixed locus enter the derivative formula. -/

public section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace CYDistortion.Kummer
set_option maxHeartbeats 1200000

local notation "Circle1" => AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure Circle1) :=
  ⟨by simp [AddCircle.measure_univ]⟩
local instance : NullSingletonClass (volume : Measure Circle1) := by
  constructor
  intro x
  simpa only [Metric.closedBall_zero,mul_zero,min_eq_right zero_le_one,ENNReal.ofReal_zero]
    using AddCircle.volume_closedBall (1:ℝ) (x := x) 0

@[expose] noncomputable def squareMass : Measure SquareTorus :=
  Measure.pi (fun _ : Fin 4 => (volume : Measure Circle1))

instance squareMass_prob : IsProbabilityMeasure squareMass := by
  unfold squareMass
  infer_instance

instance squareMass_invariant : Measure.IsAddRightInvariant squareMass := by
  unfold squareMass
  infer_instance

@[expose] noncomputable def axisStep (j : Fin 4) (h : ℝ) : SquareTorus :=
  fun i => if i = j then (h : Circle1) else 0

theorem continuous_axisStep (j : Fin 4) : Continuous (axisStep j) := by
  apply continuous_pi
  intro i
  by_cases h : i = j
  · simpa only [axisStep,if_pos h] using
      (show Continuous (fun t : ℝ => (t : Circle1)) from AddCircle.continuous_mk' 1)
  · simp only [axisStep,if_neg h]
    exact continuous_const

theorem periodic_axisStep (j : Fin 4) : axisStep j 1 = 0 ∧ axisStep j 0 = 0 := by
  constructor <;> funext i <;> simp [axisStep,AddCircle.coe_period]

/-- A transverse coordinate of a fixed point must be a half-period.
Each cylinder with that coordinate fixed has product measure zero. -/
theorem almost_every_regular_circle (j : Fin 4) :
    ∀ᵐ x ∂squareMass, ∀ s : ℝ, -(x + axisStep j s) ≠ x + axisStep j s := by
  obtain ⟨k,hk⟩ : ∃ k : Fin 4, k ≠ j := exists_ne j
  have hp := measurePreserving_eval
    (fun _ : Fin 4 => (volume : Measure Circle1)) k
  have havoid (r : Fin 2) : ∀ᵐ x ∂squareMass, x k ≠ halfPeriod r :=
    hp.quasiMeasurePreserving.ae ((volume : Measure Circle1).ae_ne (halfPeriod r))
  filter_upwards [havoid 0,havoid 1] with x h₀ h₁
  intro s h
  have he : -(x k) = x k := by
    simpa [axisStep,hk] using congrFun h k
  obtain ⟨r,hr⟩ := (circle_neg_fixed_iff _).mp he
  fin_cases r
  · exact h₀ hr.symm
  · exact h₁ hr.symm

/-- A measurable integrable coefficient which is a derivative along the
j-th circle on the free locus. The primitive may be singular at fixed points. -/
@[expose] def AxisDerivative (j : Fin 4) (F g : SquareTorus → ℝ) : Prop :=
  Measurable g ∧ Integrable g squareMass ∧
  ∀ x : SquareTorus, ∀ s : ℝ, -(x + axisStep j s) ≠ x + axisStep j s →
    HasDerivAt (fun t => F (x + axisStep j t)) (g (x + axisStep j s)) s

theorem axis_derivative_mean {j : Fin 4} {F g : SquareTorus → ℝ}
    (h : AxisDerivative j F g) : (∫ x, g x ∂squareMass) = 0 := by
  let G := fun (t : ℝ) (x : SquareTorus) => g (x + axisStep j t)
  let ν := (volume : Measure ℝ).restrict (uIoc (0:ℝ) 1)
  let _ : IsFiniteMeasure ν := by
    unfold ν
    rw [uIoc_of_le zero_le_one]
    infer_instance
  have hi (t : ℝ) : Integrable (G t) squareMass :=
    (measurePreserving_add_right squareMass (axisStep j t)).integrable_comp_of_integrable h.2.1
  have hc : Continuous (fun p : ℝ × SquareTorus => p.2 + axisStep j p.1) :=
    continuous_snd.add ((continuous_axisStep j).comp continuous_fst)
  have hm : Measurable (Function.uncurry G) := h.1.comp hc.measurable
  have hn (t : ℝ) : (∫ x, ‖G t x‖ ∂squareMass) = ∫ x, ‖g x‖ ∂squareMass :=
    integral_add_right_eq_self (μ := squareMass) (fun x => ‖g x‖) (axisStep j t)
  have hall : Integrable (Function.uncurry G) (ν.prod squareMass) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi,?_⟩
    change Integrable (fun t => ∫ x, ‖G t x‖ ∂squareMass) ν
    simp_rw [hn]
    exact integrable_const _
  have hswap := intervalIntegral_integral_swap (a := 0) (b := 1) (f := G) hall
  have hline : ∀ᵐ x ∂squareMass, (∫ t in (0:ℝ)..1, G t x) = 0 := by
    filter_upwards [almost_every_regular_circle j,
      ((integrable_prod_iff' hall.aestronglyMeasurable).mp hall).1] with x hx hx'
    have hder (s : ℝ) (_ : s ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun t => F (x + axisStep j t)) (G s x) s :=
      h.2.2 x s (hx s)
    have hint : IntervalIntegrable (fun t => G t x) volume 0 1 :=
      intervalIntegrable_iff.mpr hx'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp [(periodic_axisStep j).1,(periodic_axisStep j).2]
  have hmean (t : ℝ) : (∫ x, G t x ∂squareMass) = ∫ x, g x ∂squareMass :=
    integral_add_right_eq_self g (axisStep j t)
  rw [integral_congr_ae hline,integral_zero] at hswap
  simpa only [hmean,intervalIntegral.integral_const,sub_zero,one_smul] using hswap

end CYDistortion.Kummer
