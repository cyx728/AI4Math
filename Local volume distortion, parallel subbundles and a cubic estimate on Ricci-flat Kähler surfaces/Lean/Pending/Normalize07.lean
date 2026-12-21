module

public import Pending.ClosedPair07
import all ParallelForms
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normalize the trace-free part of a constant-trace representative.
The assumptions on the representative refer only to its two original
coefficients. Both the scale and closedness after normalization are derived. -/

public section
open Filter MeasureTheory Bundle
open scoped Topology Manifold Bundle
namespace CYDistortion
open Secant
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 3500000

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [IsManifold 𝓘(ℝ,F) 2 M]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "ScalarDiff" => MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ)

/-- Closure under a constant linear combination, for forms evaluated on
arbitrary differentiable tangent sections. -/
theorem closedOnSections.mix {U W : (p : M) → TR p → TR p → ℝ}
    (hU : closedOnSections U) (hW : closedOnSections W) (a b : ℝ) :
    closedOnSections (fun p v w => a * U p v w + b * W p v w) := by
  have hreg (f g : M → ℝ) (x : M) (hf : ScalarDiff f x) (hg : ScalarDiff g x) :
      ScalarDiff (fun p => a*f p) x ∧ ScalarDiff (fun p => b*g p) x := by
    have ha : ScalarDiff (fun _ : M => a) x := mdifferentiableAt_const
    have hb : ScalarDiff (fun _ : M => b) x := mdifferentiableAt_const
    exact ⟨ha.mul hf,hb.mul hg⟩
  constructor
  · intro Y Z x hY hZ
    obtain ⟨h₁,h₂⟩ := hreg _ _ x (hU.1 Y Z x hY hZ) (hW.1 Y Z x hY hZ)
    exact h₁.add h₂
  · intro X Y Z x hX hY hZ
    have mix (f g : M → ℝ) (hf : ScalarDiff f x) (hg : ScalarDiff g x) (v : TR x) :
        (mvfderiv 𝓘(ℝ,F) (fun p => a*f p+b*g p) x) v =
          a*(mvfderiv 𝓘(ℝ,F) f x) v + b*(mvfderiv 𝓘(ℝ,F) g x) v := by
      have ha : ScalarDiff (fun _ : M => a) x := mdifferentiableAt_const
      have hb : ScalarDiff (fun _ : M => b) x := mdifferentiableAt_const
      obtain ⟨haf,hbg⟩ := hreg f g x hf hg
      rw [mvfderiv_fun_add haf hbg,mvfderiv_fun_mul ha hf,mvfderiv_fun_mul hb hg]
      simp [mvfderiv_const]
    have hu := hU.2 X Y Z x hX hY hZ
    have hw := hW.2 X Y Z x hX hY hZ
    unfold cartanThree at hu hw ⊢
    rw [mix _ _ (hU.1 Y Z x hY hZ) (hW.1 Y Z x hY hZ),
        mix _ _ (hU.1 Z X x hZ hX) (hW.1 Z X x hZ hX),
        mix _ _ (hU.1 X Y x hX hY) (hW.1 X Y x hX hY)]
    linear_combination a * hu + b * hw

/-- Recover the second summand when its constant coefficient is nonzero. -/
theorem closedOnSections.solve_right {B U W : (p : M) → TR p → TR p → ℝ}
    {a b : ℝ} (hB : closedOnSections B) (hU : closedOnSections U) (hb : b ≠ 0)
    (he : ∀ p v w, B p v w = a * U p v w + b * W p v w) : closedOnSections W := by
  have hid : W = fun p v w => b⁻¹ * B p v w + (-(b⁻¹*a)) * U p v w := by
    funext p v w
    rw [he]
    linear_combination -(W p v w) * inv_mul_cancel₀ hb
  rw [hid]
  exact closedOnSections.mix hB hU _ _

variable [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

attribute [local instance] real_plane_projectable

/-- Original closed forms, equality of periods, and regularity away from
the repeated root. No primitive profile or positive scale is supplied. -/
structure RawComparison (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (d : ℝ) (A H : LineForm V) : Prop where
  positive : ∀ p, 0 < A.t p
  ordered : ∀ p, 0 ≤ A.z p
  det : ∀ p, (A.t p)^2 - (A.z p)^2 = 1
  distinct : ∃ p, A.t p ≠ 1
  closed : closedOnSections (lineFundamental e J A)
  closedRep : closedOnSections (lineFundamental e J H)
  common : equalLinePeriods μ e J A H
  regularMixed : Continuous (polar A H)
  traceRep : ∀ p, H.t p = 1+d
  nonnegative : ∀ p, 0 ≤ H.z p
  regularOffZero : ∀ x, H.z x ≠ 0 →
    MDifferentiableAt 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,F →L[ℝ] F))
      (fun p : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => TR y →L[ℝ] TR y)
        p (realPlane (e p) (H.P p)).starProjection) x
  background : closedOnSections (fun p v w => inner ℝ (J p v) w)

@[expose] noncomputable def normalizedLineProfile (d : ℝ) (H : LineForm V) : C(M,ℝ) :=
  ⟨fun p => H.z p / Real.sqrt ((1+d)^2-1),H.z.continuous.div_const _⟩

/-- The expansion also holds at repeated roots. The derivative of the
eigenline projector does not enter this identity. -/
theorem lineFundamental_split (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (H : LineForm V) {d : ℝ} {q : C(M,ℝ)}
    (ht : ∀ p, H.t p = 1+d)
    (hz : ∀ p, H.z p = Real.sqrt ((1+d)^2-1) * q p) (p : M) (v w : TR p) :
    lineFundamental e J H p v w =
      (1+d) * inner ℝ (J p v) w +
      Real.sqrt ((1+d)^2-1) * signedBlock e J H.P q p v w := by
  simp only [lineFundamental,signedBlock,blockMetric,blockScale,inner_add_left,
    real_inner_smul_left,inner_sub_left,ht p,hz p]
  ring

variable {e : ∀ p, TangentSpace 𝓘(ℝ,F) p ≃ₗ[ℝ] V p}
    {J : (p : M) → TangentSpace 𝓘(ℝ,F) p →L[ℝ] TangentSpace 𝓘(ℝ,F) p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}

theorem RawComparison.normalize_of_pos (h : RawComparison μ e J d A H) (hd : 0 < d) :
    ClosedComparison μ e J d A H (normalizedLineProfile d H) := by
  let N := Real.sqrt ((1+d)^2-1)
  have hn : 0 < N := Real.sqrt_pos.2 (by nlinarith [sq_nonneg d])
  have hpart (p : M) : H.z p = N * normalizedLineProfile d H p := by
    change H.z p = N * (H.z p / N)
    rw [mul_div_cancel₀ _ hn.ne']
  refine ⟨h.positive,h.ordered,h.det,h.distinct,h.closed,h.closedRep,h.common,
    h.regularMixed,h.traceRep,hpart,?_,?_,?_⟩
  · intro p
    exact div_nonneg (h.nonnegative p) hn.le
  · intro x hx
    apply h.regularOffZero x
    rw [hpart]
    exact mul_ne_zero hn.ne' hx
  · exact closedOnSections.solve_right (a := 1+d) (b := N) h.closedRep h.background hn.ne'
      (lineFundamental_split e J H h.traceRep hpart)

variable [OpensMeasurableSpace M] [μ.IsOpenPosMeasure]

/-- Strict positivity follows from the determinant, distinctness, and the
period against the background. There is no normalization assumption. -/
theorem RawComparison.scale_pos (h : RawComparison μ e J d A H) : 0 < d := by
  have hu : 1 < ∫ p, A.t p ∂μ :=
    mean_trace_gt_one (μ := μ) (aligned A) h.positive
      (fun p => by rw [aligned_norm]; exact h.det p) h.distinct
  rw [h.common.1] at hu
  simp_rw [h.traceRep] at hu
  rw [integral_const,probReal_univ,one_smul] at hu
  linarith

theorem RawComparison.normalize (h : RawComparison μ e J d A H) :
    ClosedComparison μ e J d A H (normalizedLineProfile d H) :=
  RawComparison.normalize_of_pos μ h (RawComparison.scale_pos μ h)

theorem RawComparison.to_closed (h : RawComparison μ e J d A H) :
    ∃ q : C(M,ℝ), ClosedComparison μ e J d A H q :=
  ⟨normalizedLineProfile d H,RawComparison.normalize μ h⟩

variable [PreconnectedSpace M]

/-- Conversely the period identities imply d > 0, and the background is
itself a constant combination of the representative and primitive part. -/
theorem ClosedComparison.to_raw (h : ClosedComparison μ e J d A H q) :
    RawComparison μ e J d A H := by
  obtain ⟨⟨periods⟩,_⟩ := ClosedComparison.periods μ h
  have hd : 0 < d := periods.pos
  refine ⟨h.positive,h.ordered,h.det,h.distinct,h.closed,h.closedRep,h.common,
    h.regularMixed,h.traceRep,?_,?_,?_⟩
  · intro p
    rw [h.partRep]
    exact mul_nonneg (Real.sqrt_nonneg _) (h.nonnegative p)
  · intro x hx
    apply h.regularOffZero x
    intro hzero
    apply hx
    rw [h.partRep,hzero,mul_zero]
  · refine closedOnSections.solve_right (a := Real.sqrt ((1+d)^2-1)) (b := 1+d)
      h.closedRep h.primitiveClosed (by linarith) ?_
    intro p v w
    rw [lineFundamental_split e J H h.traceRep h.partRep,add_comm]

theorem ClosedComparison.profile_eq (h : ClosedComparison μ e J d A H q) :
    q = normalizedLineProfile d H := by
  obtain ⟨⟨periods⟩,_⟩ := ClosedComparison.periods μ h
  have hd := periods.pos
  have hn : 0 < Real.sqrt ((1+d)^2-1) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg d])
  apply ContinuousMap.ext
  intro p
  change q p = H.z p / Real.sqrt ((1+d)^2-1)
  rw [h.partRep,mul_div_cancel_left₀ _ hn.ne']

theorem rawComparison_iff_unique_profile :
    RawComparison μ e J d A H ↔ ∃! q : C(M,ℝ), ClosedComparison μ e J d A H q := by
  constructor
  · intro h
    exact ⟨normalizedLineProfile d H,RawComparison.normalize μ h,
      fun _ hq => ClosedComparison.profile_eq μ hq⟩
  · rintro ⟨q,hq,_⟩
    exact ClosedComparison.to_raw μ hq

end CYDistortion
