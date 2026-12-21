module
public import Pending.GeometricRoute06
public import Pending.CompactProfile07
import all TangentDeformation
import Mathlib.Tactic.NormNum

/-! A criterion for the supremum over all normalized closed primitive
fields, with no previously specified eigenline and no maximizing sequence
in the hypotheses. The adapted charts and compactness are geometric inputs. -/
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


variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

/-- The primitive form is the signed difference of the two orthogonal blocks.
At a zero of f the labels of the lines are immaterial. -/
@[expose] noncomputable def signedBlock (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (P : ∀ p, Submodule ℂ (V p))
    (f : C(M,ℝ)) (p : M) (v w : TR p) : ℝ :=
  blockMetric (fun q => realPlane (e q) (P q)) (f p) (-(f p)) p (J p v) w

/-- Smoothness of the ordered projector is required only away from zero.
The signed form itself must be differentiable on sections and closed
also at its zeros. -/
@[expose] def primitiveProfiles (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : Set C(M,ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ (∫ x, (f x)^2 ∂μ) = 1 ∧
    ∃ P : ∀ p, Submodule ℂ (V p),
      (∀ p, Module.finrank ℂ (P p) = 1) ∧ (∀ p, Module.finrank ℂ (P p)ᗮ = 1) ∧
      (∀ x, f x ≠ 0 → MDifferentiableAt 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,F →L[ℝ] F))
        (fun p : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => TR y →L[ℝ] TR y)
          p (realPlane (e p) (P p)).starProjection) x) ∧
      (∀ (Y Z : (p : M) → TR p) (x : M), VecDiff (T% Y) x → VecDiff (T% Z) x →
        MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (fun p => signedBlock e J P f p (Y p) (Z p)) x) ∧
      ∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
        VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F)) (signedBlock e J P f) X Y Z x = 0}

theorem primitive_unit (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : unitProfiles μ (primitiveProfiles μ e J) :=
  fun _ h => ⟨h.1,h.2.1⟩

/-- Only the chart construction is requested of a closed regular pair.
No Lie bracket identity or connection invariance occurs in this condition. -/
@[expose] def closedLineCharts (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : Prop :=
  ∀ P : ∀ p, Submodule ℂ (V p),
    (∀ p, Module.finrank ℂ (P p) = 1) → (∀ p, Module.finrank ℂ (P p)ᗮ = 1) →
    DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) (fun p => realPlane (e p) (P p)) →
    (∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
      VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F)) (signedBlock e J P 1) X Y Z x = 0) →
    LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (realPlane (e p) (P p))ᗮ) J ∧
    LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => realPlane (e p) (P p)) J

theorem constant_primitive_parallel
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (charts : closedLineCharts e J)
    (h : (1 : C(M,ℝ)) ∈ primitiveProfiles μ e J) :
    ∃ P, ParallelComplexDistribution 1 1 D e J P := by
  obtain ⟨_,_,P,hP,hQ,hreg,_,hc⟩ := h
  let K := fun p => realPlane (e p) (P p)
  have hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) K :=
    fun x => hreg x (by simp)
  obtain ⟨hl,hk⟩ := charts P hP hQ hK hc
  have hinv := fun p => realPlane_complex_invariant (e p) (P p) (J p) (heJ p)
  have hsq (p : M) (v : TR p) : J p (J p v) = -v := by
    apply (e p).injective
    rw [heJ,heJ,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  refine ⟨P,hP,hQ,hinv,hK,?_⟩
  exact parallel_of_one_closed_rescaling D hD hg J hJ hsq ω homega K hK hinv
    hl hk (a := 1) (b := -1) (by norm_num) hc

theorem parallel_constant_primitive
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    {P : ∀ p, Submodule ℂ (V p)} (dist : ParallelComplexDistribution 1 1 D e J P) :
    (1 : C(M,ℝ)) ∈ primitiveProfiles μ e J := by
  let K := fun p => realPlane (e p) (P p)
  have hskew (p : M) (v w : TR p) : inner ℝ (J p v) w = -inner ℝ (J p w) v := by
    rw [← homega,← homega,ω.skew p (J p v) (J p w)]
  refine ⟨fun x => zero_le_one,?_,P,dist.rank,dist.corank,fun x _ => dist.regular x,?_,?_⟩
  · simp [integral_const,probReal_univ]
  · intro Y Z x hY hZ
    let U := fun p => J p (Y p)
    let W := fun p => (K p).starProjection (U p)
    have hU : VecDiff (T% U) x := (hJ x).clm_bundle_apply hY
    have hW : VecDiff (T% W) x := (dist.regular x).clm_bundle_apply hU
    have ha : VecDiff (T% ((1:ℝ) • W)) x := hW.smul_const_section
    have hsub : VecDiff (T% (U-W)) x := mdifferentiableAt_sub_section hU hW
    have hb : VecDiff (T% ((-1:ℝ) • (U-W))) x := hsub.smul_const_section
    have hadd : VecDiff (T% ((1:ℝ) • W + (-1:ℝ) • (U-W))) x :=
      mdifferentiableAt_add_section ha hb
    exact MDifferentiableAt.inner_bundle (E := TR) (F := F) (b := id)
      (IB := 𝓘(ℝ,F)) (IM := 𝓘(ℝ,F)) (v := (1:ℝ) • W + (-1:ℝ) • (U-W)) (w := Z) hadd hZ
  · intro X Y Z x hX hY hZ
    exact cartanThree_block_fundamental_zero (I := 𝓘(ℝ,F)) D hD hg _ dist.regular
      dist.preserves J hskew dist.invariant
      (fun U p h => ⟨(hJ p).clm_bundle_apply h,hDJ U p h⟩) 1 (-1) X Y Z x hX hY hZ

/-- The full variational supremum detects existence of a parallel line,
without fixing either the direction or its maximizing level. -/
theorem primitive_score_iff_parallel
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (charts : closedLineCharts e J) (hK : IsCompact (primitiveProfiles μ e J))
    (hne : (primitiveProfiles μ e J).Nonempty) :
    cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)) = 1 ↔
      ∃ P, ParallelComplexDistribution 1 1 D e J P := by
  rw [compact_profile_score_eq_one hK hne (primitive_unit μ e J)]
  constructor
  · rintro ⟨g,hg',hg₁⟩
    have heq : g = (1 : C(M,ℝ)) := ContinuousMap.ext fun x => hg₁ x
    rw [heq] at hg'
    exact constant_primitive_parallel μ D hD hg e he J heJ hJ hDJ ω homega charts hg'
  · rintro ⟨P,dist⟩
    exact ⟨1,parallel_constant_primitive μ D hD hg e he J heJ hJ hDJ ω homega dist,fun x => rfl⟩

end CYDistortion
