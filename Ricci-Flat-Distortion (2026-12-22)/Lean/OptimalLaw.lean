module
public import DualTail
public import Gap08
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open MeasureTheory Set
namespace CYDistortion.Secant
set_option maxHeartbeats 1900000

@[expose] noncomputable def cutoffPoint (a : ℝ) := Real.exp (1-1/a)
@[expose] noncomputable def optimalLoss (a : ℝ) :=
  2 - 4*(a/(1+a/cutoffPoint a)) - 4*a*Real.log ((a+1)/(a+cutoffPoint a))

@[expose] noncomputable def lossAt (r : ℝ) := (1-r)^2/(1+r)

variable {a : ℝ}

theorem cutoffPoint_bounds (ha : 0 < a) (hu : a ≤ 1) :
    0 < cutoffPoint a ∧ cutoffPoint a ≤ 1 := by
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (sub_nonpos.mpr ?_)⟩
  rw [le_div_iff₀ ha,one_mul]
  exact hu

theorem cap_normalized (ha : 0 < a) (hu : a ≤ 1) :
    (∫ x, capDensity a (cutoffPoint a) x ∂uniformSegment) = 1 := by
  obtain ⟨hp,hq⟩ := cutoffPoint_bounds ha hu
  rw [cap_mean a hp hq,one_div,Real.log_inv,cutoffPoint,Real.log_exp]
  field_simp
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {r : X → ℝ}

theorem loss_identity (hc : Continuous r) (hp : ∀ x, 0 ≤ r x)
    (he : (∫ x, r x ∂μ) = 1) :
    (∫ x, lossAt (r x) ∂μ) = -2+4*(∫ x, 1/(1+r x) ∂μ) := by
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => 1/(1+r x)) μ :=
    (continuous_const.div (continuous_const.add hc)
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (hp x)).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hx (x : X) : lossAt (r x) = r x - 3 + 4 * (1/(1+r x)) := by
    have h := hp x
    unfold lossAt
    field_simp
    ring
  simp_rw [hx]
  have hk : Integrable (fun x => r x - 3) μ := hi.sub (integrable_const _)
  rw [integral_add hk (hj.const_mul _),
    integral_sub hi (integrable_const _),integral_const_mul,he,integral_const,
    probReal_univ,one_smul]
  ring

theorem benefit_identity (b : ℝ) (hc : Continuous r) (hp : ∀ x, 0 ≤ r x)
    (he : (∫ x, r x ∂μ) = 1) :
    (∫ x, benefit b (r x) ∂μ) =
     1-(∫ x, 1/(1+r x) ∂μ)-1/(1+b)^2 := by
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => 1/(1+r x)) μ :=
    (continuous_const.div (continuous_const.add hc)
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (hp x)).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold benefit
  have hk : Integrable (fun x => 1-1/(1+r x)) μ := (integrable_const _).sub hj
  rw [integral_sub hk (hi.div_const _),
    integral_sub (integrable_const _) hj,integral_div,he,integral_const,
    probReal_univ,one_smul]

theorem optimal_loss_lower (ha : 0 < a) (hu : a ≤ 1) (hr : Continuous r)
    (hp : ∀ x, 0 ≤ r x) (he : (∫ x, r x ∂μ) = 1)
    (hw : ∀ t : ℝ, 0 < t → t*μ.real {x | t ≤ r x} ≤ a) :
    optimalLoss a ≤ ∫ x, lossAt (r x) ∂μ := by
  obtain ⟨h₀,h₁⟩ := cutoffPoint_bounds ha hu
  have h := cap_dominates ha h₀ h₁ hr hp hw
  have hpos := fun x => ha.le.trans (cap_bounds ha h₀ h₁ x).1
  rw [benefit_identity _ hr hp he,benefit_identity _ (cap_continuous a h₀)
    hpos (cap_normalized ha hu),cap_reciprocal ha h₀ h₁] at h
  rw [loss_identity hr hp he]
  unfold optimalLoss
  linarith only [h]

theorem optimal_loss_attained (ha : 0 < a) (hu : a ≤ 1) :
    ∃ f : Segment → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∫ x, f x ∂uniformSegment) = 1 ∧
      (∀ t : ℝ, 0 < t → t*uniformSegment.real {x | t ≤ f x} ≤ a) ∧
      a*uniformSegment.real {x | a ≤ f x} = a ∧
      (∫ x, lossAt (f x) ∂uniformSegment) = optimalLoss a := by
  obtain ⟨h₀,h₁⟩ := cutoffPoint_bounds ha hu
  have hpos := fun x => ha.le.trans (cap_bounds ha h₀ h₁ x).1
  refine ⟨_,cap_continuous a h₀,hpos,cap_normalized ha hu,
    fun _ ht => cap_budget ha h₀ h₁ ht,?_,?_⟩
  · rw [show {x | a ≤ capDensity a (cutoffPoint a) x} = univ from
        Set.eq_univ_of_forall (fun x => (cap_bounds ha h₀ h₁ x).1),probReal_univ,mul_one]
  rw [loss_identity (cap_continuous a h₀) hpos (cap_normalized ha hu),cap_reciprocal ha h₀ h₁]
  unfold optimalLoss
  ring

theorem SurfacePeriods.optimal_floor {d : ℝ} {u q : C(X,ℝ)} (h : SurfacePeriods μ d u q)
    (ha : 0 < a) (hu : a ≤ 1) (hw : ∀ s : ℝ, 0 < s → levelCharge μ q s ≤ a) :
    optimalLoss a ≤ (1+d)*((∫ x, u x/d*(q x)^2 ∂μ)-1) := by
  apply le_trans _ h.triangular_floor
  apply optimal_loss_lower ha hu (q.continuous.pow 2) (fun _ => sq_nonneg _) h.primitive_square
  intro t ht
  have hl := hw _ (Real.sqrt_pos.mpr ht)
  have he : {x | Real.sqrt t ≤ q x} = {x | t ≤ (q x)^2} := by
    ext x
    simp only [Set.mem_ofPred_eq,Real.sqrt_le_iff, h.q_nonneg x,true_and]
  rw [levelCharge,Real.sq_sqrt ht.le,he] at hl
  exact hl

end CYDistortion.Secant
