module
public import Transfer09
public import Pending.Normalize07
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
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


variable {e : ∀ p, TangentSpace 𝓘(ℝ,F) (M := M) p ≃ₗ[ℝ] V p} {J : (p : M) → TangentSpace 𝓘(ℝ,F) (M := M) p →L[ℝ] TangentSpace 𝓘(ℝ,F) (M := M) p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}

/-- Replace only the coefficients, retaining the original eigenline field. -/
@[expose] noncomputable def pencil09 (H : LineForm V) (q : C(M,ℝ)) (b : ℝ) : LineForm V :=
  ⟨H.P,H.rank,H.corank,ContinuousMap.const M (1+b),
    ⟨fun x => Real.sqrt ((1+b)^2-1)*q x,continuous_const.mul q.continuous⟩⟩

/-- Conditions on a test form prior to solving a volume equation. -/
@[expose] def positiveUnit09 (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (W : LineForm V) : Prop :=
  closedOnSections (lineFundamental e J W) ∧ (∀ p, 0 ≤ W.z p ∧ W.z p < W.t p) ∧
    (∫ p, polar W W p ∂μ) = 1

/-- Output specifications of the volume equation, with no prescribed profile. -/
@[expose] def volumeSolution09 (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (W B : LineForm V) : Prop :=
  (∀ p, 0 < B.t p) ∧ (∀ p, 0 ≤ B.z p) ∧ (∀ p, (B.t p)^2-(B.z p)^2=1) ∧
    closedOnSections (lineFundamental e J B) ∧ equalLinePeriods μ e J B W ∧
    Continuous (polar B W)

theorem pencil_admissible09 (h : ClosedComparison μ e J d A H q)
    (h₀ : closedOnSections (fun p v w => inner ℝ (J p v) w))
    {b : ℝ} (hb : 0 < b) (hs : Real.sqrt ((1+b)^2-1)*‖q‖ < 1) :
    positiveUnit09 μ e J (pencil09 H q b) := by
  obtain ⟨⟨p⟩,_⟩ := ClosedComparison.periods μ h
  let n := Real.sqrt ((1+b)^2-1)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_⟩
  · have he : lineFundamental e J (pencil09 H q b) =
        fun x v w => (1+b)*inner ℝ (J x v) w + n*signedBlock e J H.P q x v w := by
      funext x v w
      exact lineFundamental_split e J (pencil09 H q b) (d := b) (q := q)
        (fun _ => rfl) (fun _ => rfl) x v w
    rw [he]
    exact closedOnSections.mix h₀ h.primitiveClosed _ _
  · intro x
    have hx := q.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_of_nonneg (h.nonnegative x)] at hx
    exact ⟨mul_nonneg hn (h.nonnegative x),
      (mul_le_mul_of_nonneg_left hx hn).trans_lt (hs.trans (by change (1:ℝ) < 1+b; linarith))⟩
  · have hi : Integrable (fun x => (q x)^2) μ :=
      (q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [polar_self]
    change (∫ x, (1+b)^2-(n*q x)^2 ∂μ) = 1
    simp_rw [mul_pow]
    rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
      p.primitive_square,integral_const,probReal_univ,one_smul]
    unfold n
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg b] : 0 ≤ (1+b)^2-1)]
    ring

theorem pencil_solution09 (h : ClosedComparison μ e J d A H q)
    {b : ℝ} (hb : 0 < b) (hw : positiveUnit09 μ e J (pencil09 H q b))
    {B : LineForm V} (hs : volumeSolution09 μ e J (pencil09 H q b) B) :
    ClosedComparison μ e J b B (pencil09 H q b) q := by
  obtain ⟨hp,ho,hd,hc,he,hreg⟩ := hs
  refine ⟨hp,ho,hd,?_,hc,hw.1,he,hreg,fun _ => rfl,fun _ => rfl,
    h.nonnegative,h.regularOffZero,h.primitiveClosed⟩
  by_contra! hz
  have ht := he.1
  change (∫ x, B.t x ∂μ) = ∫ _ : M, 1+b ∂μ at ht
  simp_rw [hz] at ht
  rw [integral_const,integral_const,probReal_univ,one_smul,one_smul] at ht
  linarith

end CYDistortion
