module
public import Pending.PrimitiveCriterion07
public import Pending.LinePairing07
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Metric pairs on a real four-manifold. The two ordered Hermitian
eigenvalues are t+z and t-z. The class of a closed form is tested by
polarization against every closed field. No choice of frame at a zero
of the primitive part occurs in the pairing. -/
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

@[expose] noncomputable def lineFundamental (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (A : LineForm V) (p : M) (v w : TR p) : ℝ :=
  blockMetric (fun q => realPlane (e q) (A.P q)) (A.t p+A.z p) (A.t p-A.z p) p (J p v) w

@[expose] def closedOnSections (B : (p : M) → TR p → TR p → ℝ) : Prop :=
  (∀ (Y Z : (p : M) → TR p) (x : M), VecDiff (T% Y) x → VecDiff (T% Z) x →
    MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (fun p => B p (Y p) (Z p)) x) ∧
  ∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
    VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F)) B X Y Z x = 0

/-- Test by the background class and all closed Hermitian two-forms.
The background is recorded separately to avoid choosing its repeated
eigenspace. -/
@[expose] def equalLinePeriods (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (A H : LineForm V) : Prop :=
  (∫ p, A.t p ∂μ) = (∫ p, H.t p ∂μ) ∧
  ∀ W : LineForm V, closedOnSections (lineFundamental e J W) →
    (∫ p, polar A W p ∂μ) = ∫ p, polar H W p ∂μ

/-- The comparison consists of a determinant-one metric A and its
constant-trace representative H. q specifies the primitive component of H
in the scale set by its trace. No norms or pairings are prescribed for q. -/
structure ClosedComparison (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (d : ℝ) (A H : LineForm V) (q : C(M,ℝ)) : Prop where
  positive : ∀ p, 0 < A.t p
  ordered : ∀ p, 0 ≤ A.z p
  det : ∀ p, (A.t p)^2 - (A.z p)^2 = 1
  distinct : ∃ p, A.t p ≠ 1
  closed : closedOnSections (lineFundamental e J A)
  closedRep : closedOnSections (lineFundamental e J H)
  common : equalLinePeriods μ e J A H
  regularMixed : Continuous (polar A H)
  traceRep : ∀ p, H.t p = 1+d
  partRep : ∀ p, H.z p = Real.sqrt ((1+d)^2-1) * q p
  nonnegative : ∀ p, 0 ≤ q p
  regularOffZero : ∀ x, q x ≠ 0 →
    MDifferentiableAt 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,F →L[ℝ] F))
      (fun p : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => TR y →L[ℝ] TR y)
        p (realPlane (e p) (H.P p)).starProjection) x
  primitiveClosed : closedOnSections (signedBlock e J H.P q)

theorem ClosedComparison.periods [OpensMeasurableSpace M] [PreconnectedSpace M]
    [μ.IsOpenPosMeasure] {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}
    (h : ClosedComparison μ e J d A H q) :
    Nonempty (SurfacePeriods μ d (A.t-1) q) ∧ q ∈ primitiveProfiles μ e J := by
  have hclass := component_periods (μ := μ) A H h.common.1
    (h.common.2 A h.closed) (h.common.2 H h.closedRep)
  have hh : Continuous (fun x => tripleSq ((aligned H).part x)) := by
    simp_rw [aligned_norm]
    exact H.z.continuous.pow 2
  have ha : Continuous (fun x => tripleDot ((inclined A H).part x) ((aligned H).part x)) := by
    simp_rw [paired_dot]
    exact (A.t.continuous.mul H.t.continuous).sub h.regularMixed
  obtain ⟨ht,f,hf,hperiods⟩ := periods_of_representative (A := inclined A H) (H := aligned H)
    (Z := {baseComponents M,inclined A H,aligned H}) (μ := μ)
    (by simp) (by simp) (by simp) hclass (m := 1+d) h.traceRep h.positive
    (fun p => by rw [inclined_norm]; exact h.det p) h.distinct ha hh
  have hscale : 0 < (1+d)^2-1 := by nlinarith
  have heq : f = q := by
    apply ContinuousMap.ext
    intro p
    rw [hf,aligned_norm,h.partRep,mul_pow,Real.sq_sqrt hscale.le,
      mul_div_cancel_left₀ _ hscale.ne',Real.sqrt_sq (h.nonnegative p)]
  rw [heq,show 1+d-1=d by ring] at hperiods
  obtain ⟨periods⟩ := hperiods
  exact ⟨⟨periods⟩,h.nonnegative,periods.primitive_square,H.P,H.rank,H.corank,
    h.regularOffZero,h.primitiveClosed.1,h.primitiveClosed.2⟩

theorem ClosedComparison.positive_roots {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}
    (h : ClosedComparison μ e J d A H q) (p : M) :
    0 < A.t p-A.z p ∧ A.t p-A.z p ≤ A.t p+A.z p ∧
    (A.t p+A.z p)*(A.t p-A.z p) = 1 := by
  have ht := h.positive p
  have hz := h.ordered p
  have heq : (A.t p+A.z p)*(A.t p-A.z p) = 1 := by linarith only [h.det p]
  have hpos : 0 < (A.t p+A.z p)*(A.t p-A.z p) := by rw [heq]; exact zero_lt_one
  exact ⟨pos_of_mul_pos_right hpos (add_nonneg ht.le hz),by linarith,heq⟩

end CYDistortion
