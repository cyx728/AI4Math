module
public import Triangular08
public import Tail08
public import Pending.MainSurface07
import all TangentDeformation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sharpen the constant 27 to 6 without changing the comparison class. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 1800000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

private theorem finite_integral {f : X → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem SurfacePeriods.triangular_floor {d : ℝ} {a q : C(X,ℝ)} (h : SurfacePeriods μ d a q) :
    (∫ x, triangular (q x) ∂μ) ≤ (1+d)*((∫ x, a x/d*(q x)^2 ∂μ)-1) := by
  let D := fun x => a x / d
  let N := Real.sqrt (d*(2+d))
  let C := fun x => tripleDot (h.b x) (h.v x) / N
  have hd := h.pos
  have hn : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hD (x : X) : 0 ≤ D x := by
    apply div_nonneg _ hd.le
    by_contra! he
    have hx := pow_lt_pow_left₀ (show 1+a x < 1 by linarith) (h.trace_pos x).le
      (show 2 ≠ (0:ℕ) by decide)
    have hb : 0 ≤ tripleSq (h.b x) := by unfold tripleSq; positivity
    linarith only [hx,hb,h.det x]
  have hG (x : X) : (2+d)*(C x)^2 ≤ D x*((2+d*D x)*(q x)^2) := by
    apply gram_of_coordinates (N := N) hd (h.b x) (h.v x)
    · unfold D
      rw [mul_div_cancel₀ _ hd.ne']
      exact h.det x
    · exact h.primitive x
    · exact mul_div_cancel₀ _ hn.ne'
    · exact Real.sq_sqrt (by positivity)
  have mD : (∫ x, D x ∂μ) = 1 := by
    unfold D
    rw [integral_div,h.mixed_area,div_self hd.ne']
  have mC : (∫ x, C x ∂μ) = 1 := by
    unfold C
    rw [integral_div,h.mixed_primitive]
    exact div_self hn.ne'
  have cD : Continuous D := a.continuous.div_const _
  have iD : Integrable D μ := finite_integral cD
  have iC : Integrable C μ := finite_integral (h.continuous_pair.div_const _)
  have iR : Integrable (fun x => (q x)^2) μ := finite_integral (q.continuous.pow 2)
  have iDR : Integrable (fun x => D x*(q x)^2) μ :=
    finite_integral (cD.mul (q.continuous.pow 2))
  have i₁ : Integrable (fun x => (q x)^2+1) μ := iR.add (integrable_const (1:ℝ))
  have i₂ : Integrable (fun x => (1+d)*(D x*(q x)^2+D x)) μ := (iDR.add iD).const_mul (1+d)
  have i₄ : Integrable (fun x => (q x)^2+1 + (1+d)*(D x*(q x)^2+D x)) μ := i₁.add i₂
  have i₃ := iC.const_mul (2*(2+d))
  have hcomp : (∫ x, triangular (q x) ∂μ) ≤
      ∫ x, (q x)^2+1 + (1+d)*(D x*(q x)^2+D x) - (2*(2+d))*C x ∂μ :=
    integral_mono (finite_integral (continuous_triangular q))
      ((i₁.add i₂).sub i₃) (fun x => triangular_point hd (hD x) (h.q_nonneg x) (hG x))
  rw [integral_sub i₄ i₃,integral_add i₁ i₂,integral_add iR (integrable_const 1),
    integral_const_mul,integral_add iDR iD,integral_const_mul,
    integral_const,probReal_univ,one_smul,h.primitive_square,mD,mC] at hcomp
  change _ ≤ (1+d)*((∫ x, D x*(q x)^2 ∂μ)-1)
  linarith only [hcomp]


theorem triangular_gap {q : C(X,ℝ)} {A : Set (X → ℝ)}
    (hq : ∀ p, 0 ≤ q p) (hm : (q : X → ℝ) ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    (1-cutoffFamilyScore μ A)^3 ≤ 6 * ∫ x, triangular (q x) ∂μ := by
  obtain ⟨hu,hl⟩ := cutoff_family_bounds (μ := μ) hm hA
  have hQ : 0 ≤ cutoffFamilyScore μ A :=
    le_trans (mul_nonneg (sq_nonneg _) measureReal_nonneg) (hl 1 zero_lt_one)
  apply integrated_shortfall (sub_nonneg.mpr hu) (sub_le_self _ hQ) hq
  simpa only [sub_sub_cancel] using hl

theorem SurfacePeriods.gap_six {d : ℝ} {a q : C(X,ℝ)} (h : SurfacePeriods μ d a q)
    {A : Set (X → ℝ)} (hm : (q : X → ℝ) ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    (1-cutoffFamilyScore μ A)^3 ≤ 6*((1+d)*((∫ x, a x/d*(q x)^2 ∂μ)-1)) :=
  (triangular_gap h.q_nonneg hm hA).trans
    (mul_le_mul_of_nonneg_left h.triangular_floor (by norm_num))

end CYDistortion.Secant

open Filter MeasureTheory Bundle
open scoped Topology Manifold Bundle
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 3500000

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [IsManifold 𝓘(ℝ,F) 2 M] [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))
attribute [local instance] real_plane_projectable


open Secant
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]


theorem global_moment_bound_six {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)} (h : ClosedComparison μ e J d A H q) :
    (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 ≤
      6 * weightedMoment μ d A q := by
  obtain ⟨⟨p⟩,hq⟩ := ClosedComparison.periods μ h
  have hmem : (q : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨q,hq,rfl⟩
  have hb := p.gap_six hmem (primitive_unit μ e J).to_family
  unfold weightedMoment
  exact hb


end CYDistortion
