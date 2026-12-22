module
public import Dual09
public import Pending.MainSurface07
import all TangentDeformation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharpen the constant 6 to 24/5 without changing the comparison class. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 1800000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

private theorem finite_integral {f : X → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem SurfacePeriods.low_floor {d : ℝ} {a q : C(X,ℝ)} (h : SurfacePeriods μ d a q) :
    (∫ x, lowLoss (q x) ∂μ) * (5/8) ≤ (1+d)*((∫ x, a x/d*(q x)^2 ∂μ)-1) := by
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
  let F := fun x => (q x)^2+1 + (1+d)*(D x*(q x)^2+D x) - (2*(2+d))*C x
  have iF : Integrable F μ := i₄.sub i₃
  have hF : (∫ x, F x ∂μ) = (1+d)*((∫ x, D x*(q x)^2 ∂μ)-1) := by
    unfold F
    rw [integral_sub i₄ i₃,integral_add i₁ i₂,integral_add iR (integrable_const 1),
      integral_const_mul,integral_add iDR iD,integral_const_mul,
      integral_const,probReal_univ,one_smul,h.primitive_square,mD,mC]
    ring
  let V := fun x => (D x*(q x)^2-D x) - ((q x)^2-1)
  have iV : Integrable V μ := (iDR.sub iD).sub (iR.sub (integrable_const 1))
  have hV : (∫ x, V x ∂μ) = (∫ x, D x*(q x)^2 ∂μ)-1 := by
    have ia : Integrable (fun x => D x*(q x)^2-D x) μ := iDR.sub iD
    have ib : Integrable (fun x => (q x)^2-1) μ := iR.sub (integrable_const 1)
    unfold V
    rw [integral_sub ia ib,integral_sub iDR iD,integral_sub iR (integrable_const _),
      integral_const,probReal_univ,one_smul,h.primitive_square,mD]
    ring
  let m := 1+d
  have hp (x : X) : 15*m/8 * lowLoss (q x) ≤ (3*m+1)*F x-m*V x := by
    have hg : ((2+d)*C x)^2 ≤ ((1+m*D x)^2-(D x-1)^2)*(q x)^2 := by
      unfold m
      linarith only [mul_le_mul_of_nonneg_left (hG x) (show 0 ≤ 2+d by positivity)]
    have hh := compensated_point (show 1 ≤ m by unfold m; linarith) (hD x) (h.q_nonneg x) hg
    unfold F V m
    unfold m at hh
    linarith only [hh]
  have il : Integrable (fun x => lowLoss (q x)) μ := finite_integral (continuous_lowLoss q)
  have he : (∫ x, 15*m/8 * lowLoss (q x) ∂μ) ≤
      ∫ x, (3*m+1)*F x-m*V x ∂μ := integral_mono
    (il.const_mul _) ((iF.const_mul _).sub (iV.const_mul _)) hp
  rw [integral_sub (iF.const_mul _) (iV.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hF,hV] at he
  change _ ≤ m*((∫ x, D x*(q x)^2 ∂μ)-1)
  apply le_of_mul_le_mul_left _ (show 0 < 3*m by unfold m; positivity)
  unfold m at he ⊢
  linarith only [he]

theorem one_sided_gap {q : C(X,ℝ)} {A : Set (X → ℝ)}
    (hq : ∀ p, 0 ≤ q p) (hm : (q : X → ℝ) ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    (1-cutoffFamilyScore μ A)^3 ≤ 3 * ∫ x, lowLoss (q x) ∂μ := by
  obtain ⟨hu,hl⟩ := cutoff_family_bounds (μ := μ) hm hA
  have hQ : 0 ≤ cutoffFamilyScore μ A :=
    le_trans (mul_nonneg (sq_nonneg _) measureReal_nonneg) (hl 1 zero_lt_one)
  apply integrated_lowLoss (sub_nonneg.mpr hu) (sub_le_self _ hQ) hq
  simpa only [sub_sub_cancel] using hl


theorem SurfacePeriods.gap_improved {d : ℝ} {a q : C(X,ℝ)} (h : SurfacePeriods μ d a q)
    {A : Set (X → ℝ)} (hm : (q : X → ℝ) ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    (1-cutoffFamilyScore μ A)^3 ≤ (24/5)*((1+d)*((∫ x, a x/d*(q x)^2 ∂μ)-1)) := by
  linarith only [one_sided_gap h.q_nonneg hm hA, h.low_floor]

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


theorem global_moment_bound_improved {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)} (h : ClosedComparison μ e J d A H q) :
    (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 ≤
      (24/5) * weightedMoment μ d A q := by
  obtain ⟨⟨p⟩,hq⟩ := ClosedComparison.periods μ h
  have hmem : (q : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨q,hq,rfl⟩
  have hb := p.gap_improved hmem (primitive_unit μ e J).to_family
  unfold weightedMoment
  exact hb


end CYDistortion
