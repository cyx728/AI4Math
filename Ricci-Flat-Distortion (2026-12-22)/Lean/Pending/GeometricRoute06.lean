module
public import Pending.MovingThreshold06
public import Pending.BundleProjection06
public import PeriodAttainment
import all TangentDeformation
import Mathlib.Tactic.Ring

/-! The same polynomial image is used for the real
tangent distribution, the determinant event, and the period curve. Periods
are linear coordinates on the quotient by the specified global potentials.
The surface atlas construction is still an input to the parallelism step. -/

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
attribute [local instance] real_plane_projectable tangent_root_projectable

/-- Data proved about a complex plane field. All differential statements are
on the real tangent bundle, even when the identifications e vary with p. -/
structure ParallelComplexDistribution (k l : ℕ) (D : CovariantDerivative 𝓘(ℝ,F) F TR)
    (e : ∀ p, TR p ≃ₗ[ℝ] V p) (J : (p : M) → TR p →L[ℝ] TR p)
    (P : ∀ p, Submodule ℂ (V p)) : Prop where
  rank : ∀ p, Module.finrank ℂ (P p) = k
  corank : ∀ p, Module.finrank ℂ (P p)ᗮ = l
  invariant : ∀ p x, x ∈ realPlane (e p) (P p) → J p x ∈ realPlane (e p) (P p)
  regular : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) (fun p => realPlane (e p) (P p))
  preserves : PreservesSubbundle D (fun p => realPlane (e p) (P p))

/-- The ordinary forward implication for a background connection preserving J.
It applies in particular to the distribution produced at the end of this file. -/
theorem ParallelComplexDistribution.period_attainment {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p)
    (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (P : ∀ p, Submodule ℂ (V p)) (dist : ParallelComplexDistribution k l D e J P)
    (u : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C)
    {U : Set C} (hU : U ∈ 𝓝 (period ((potentialSpace F M).mkQ (fun p v => ‖u p v‖^2))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      let A := fun p => orthogonalRescale (P p) (Real.exp r) (Real.exp (-(k : ℝ)*r/l))
      let g := fun p (v w : TR p) => (inner ℂ (A p (e p v)) (e p w)).re
      let E := planeDistortionEvent A k r
      let B := (∫ p, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A p)).re ∂μ)
        - 2 ^ (k+l)
      let κ := (potentialSpace F M).mkQ
        (splitDiagonal P u (Real.exp r) (Real.exp (-(k:ℝ)*r/l)))
      period κ ∈ U ∧ κ ≠ (potentialSpace F M).mkQ (fun p v => ‖u p v‖^2) ∧
      (∀ p v, ‖A p v - v‖ ≤ ε * ‖v‖) ∧
      (∀ p v, v ≠ 0 → 0 < g p v v) ∧
      (∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
        VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F)) (fun p v w => g p (J p v) w) X Y Z x = 0) ∧
      (∀ p (f : F ≃ₗ[ℂ] V p), (frameGram f (A p)).det = (frameGram f LinearMap.id).det) ∧
      (¬ ∃ f : M → ℝ, Continuous f ∧ ∀ p (v : F),
        (inner ℂ (A p (u p v)) (u p v)).re - ‖u p v‖^2 = chartLeviDiagonal f p v) ∧
      E = Set.univ ∧ 0 < B ∧ (mixedProfile k l 1 r - 2 ^ (k+l)) * μ.real E / B = 1 := by
  have hskew (p : M) (v w : TR p) : inner ℝ (J p v) w = -inner ℝ (J p w) v := by
    rw [← homega, ← homega, ω.skew p (J p v) (J p w)]
  exact parallel_distribution_period_attainment μ hk hl D hD hg e he J heJ hskew
    (fun U p h => ⟨(hJ p).clm_bundle_apply h,hDJ U p h⟩) P dist.rank dist.corank
    dist.regular dist.preserves u period hU hε

/-- The split fundamental form is a constant linear combination of the two
original Cartan forms. This argument needs no equation for the derivative of J. -/
theorem spectral_rescale_form
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (T J : (p : M) → TR p →L[ℝ] TR p)
    (hsym : ∀ p v w, inner ℝ (T p v) w = inner ℝ v (T p w))
    (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (ω η : CartanForm 𝓘(ℝ,F) M)
    (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (heta : ∀ p v w, η.value p v (J p w) = inner ℝ (T p v) w)
    (P : ∀ p, Submodule ℂ (V p)) (r u : ℝ)
    (hproj : ∀ p v, (realPlane (e p) (P p)).starProjection v = (r-u)⁻¹ • (T p v - u • v))
    (a b : ℝ) :
    (fun p (v w : TR p) => (inner ℂ (orthogonalRescale (P p) a b (e p (J p v))) (e p w)).re) =
      (fun p v w => ((a-b)*(r-u)⁻¹) * η.value p v w +
        (b-(a-b)*(r-u)⁻¹*u) * ω.value p v w) := by
  funext p v w
  have hsq : J p (J p v) = -v := by
    apply (e p).injective
    rw [heJ,heJ,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  have h₀ : inner ℝ (J p v) w = ω.value p v w := by
    rw [real_inner_comm,← homega,hsq,map_neg,ω.skew p w v,neg_neg]
  have h₁ : inner ℝ (T p (J p v)) w = η.value p v w := by
    rw [hsym,real_inner_comm,← heta,hsq,map_neg,η.skew p w v,neg_neg]
  rw [← identify_block_metric e he P a b p (J p v) w]
  unfold blockMetric blockScale
  simp only [hproj,inner_add_left,real_inner_smul_left,inner_sub_left,h₀,h₁]
  ring

/-- An exact curve, indexed by all positive parameters q, together with its
limit at zero. The estimate is uniform over all fibres. -/
@[expose] def ExactPeriodCurve (k l : ℕ)
    (e : ∀ p, TR p ≃ₗ[ℝ] V p) (J : (p : M) → TR p →L[ℝ] TR p)
    (P : ∀ p, Submodule ℂ (V p)) (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) : Prop :=
  Tendsto (fun q : ℝ => period ((potentialSpace F M).mkQ
      (splitDiagonal P frame (Real.exp q) (Real.exp (-(k:ℝ)*q/l))))) (𝓝 0)
    (𝓝 (period ((potentialSpace F M).mkQ (fun p v => ‖frame p v‖^2)))) ∧
  ∀ q : ℝ, 0 < q →
    let a := Real.exp q
    let b := Real.exp (-(k:ℝ)*q/l)
    let A := fun p => orthogonalRescale (P p) a b
    let g := fun p (v w : TR p) => (inner ℂ (A p (e p v)) (e p w)).re
    let E := planeDistortionEvent A k q
    let B := (∫ p, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A p)).re ∂μ)
      - 2 ^ (k+l)
    (potentialSpace F M).mkQ (splitDiagonal P frame a b) ≠
      (potentialSpace F M).mkQ (fun p v => ‖frame p v‖^2) ∧
    (∀ p v, ‖A p v - v‖ ≤ (|a-1| + |b-1|) * ‖v‖) ∧
    (∀ p v, v ≠ 0 → 0 < g p v v) ∧
    (∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
      VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F)) (fun p v w => g p (J p v) w) X Y Z x = 0) ∧
    (∀ p (f : F ≃ₗ[ℂ] V p), (frameGram f (A p)).det = (frameGram f LinearMap.id).det) ∧
    (∀ p, (A p).det = 1) ∧ E = Set.univ ∧ 0 < B ∧
    (mixedProfile k l 1 q - 2 ^ (k+l)) * μ.real E / B = 1

private theorem period_curve_of_closed_blocks {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p)
    (P : ∀ p, Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = k) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = l)
    (hc : ∀ (a b : ℝ) (X Y Z : (p : M) → TR p) (x : M),
      VecDiff (T% X) x → VecDiff (T% Y) x → VecDiff (T% Z) x →
      cartanThree (I := 𝓘(ℝ,F))
        (fun p v w => (inner ℂ (orthogonalRescale (P p) a b (e p (J p v))) (e p w)).re)
        X Y Z x = 0)
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    ExactPeriodCurve μ k l e J P frame period := by
  refine ⟨split_periods_tendsto period P frame k l,?_⟩
  intro q hq
  let a := Real.exp q
  let b := Real.exp (-(k:ℝ)*q/l)
  have hatt := split_curve_attains_midpoint μ hk hl P hP hQ hq
  refine ⟨different_potential_classes
    (A := splitDiagonal P frame a b) (B := fun p v => ‖frame p v‖^2)
    (split_metric_has_no_global_potential P (fun p => (hP p).symm ▸ hk)
      frame (Real.one_lt_exp_iff.mpr hq) b),
    fun p => rescale_uniform_bound (P p) a b,?_,hc a b,?_,hatt⟩
  · intro p v hv
    change 0 < (inner ℂ (orthogonalRescale (P p) a b (e p v)) (e p v)).re
    rw [← identify_block_metric e he P a b p v v]
    exact blockMetric_pos _ (Real.exp_pos _) (Real.exp_pos _) p hv
  · intro p f
    rw [frameGram_det,hatt.1 p,mul_one]

/-- The closed pencil is already available from the affine projection formula.
No regularity of the arbitrary pointwise matrix frames is used. -/
theorem affine_projector_exact_period_curve {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (T J : (p : M) → TR p →L[ℝ] TR p)
    (hsym : ∀ p v w, inner ℝ (T p v) w = inner ℝ v (T p w))
    (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (ω η : CartanForm 𝓘(ℝ,F) M)
    (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (heta : ∀ p v w, η.value p v (J p w) = inner ℝ (T p v) w)
    (P : ∀ p, Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = k) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = l)
    (r u : ℝ)
    (hproj : ∀ p v, (realPlane (e p) (P p)).starProjection v = (r-u)⁻¹ • (T p v - u • v))
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    ExactPeriodCurve μ k l e J P frame period := by
  refine period_curve_of_closed_blocks μ hk hl e he J P hP hQ ?_ frame period
  intro a b X Y Z x hX hY hZ
  rw [spectral_rescale_form e he T J hsym heJ ω η homega heta P r u hproj a b]
  exact cartan_form_mix η ω _ _ X Y Z x hX hY hZ

/-- The independent forward implication for the whole positive ray. It needs
neither a limiting tangent operator nor leaf charts. -/
theorem ParallelComplexDistribution.exact_period_curve {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (P : ∀ p, Submodule ℂ (V p)) (dist : ParallelComplexDistribution k l D e J P)
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    ExactPeriodCurve μ k l e J P frame period := by
  have hskew (p : M) (v w : TR p) : inner ℝ (J p v) w = -inner ℝ (J p w) v := by
    rw [← homega,← homega,ω.skew p (J p v) (J p w)]
  refine period_curve_of_closed_blocks μ hk hl e he J P dist.rank dist.corank ?_ frame period
  intro a b X Y Z x hX hY hZ
  have hm : blockMetric (fun p => realPlane (e p) (P p)) a b =
      (fun p (v w : TR p) => (inner ℂ (orthogonalRescale (P p) a b (e p v)) (e p w)).re) :=
    funext fun p => funext fun v => funext fun w => identify_block_metric e he P a b p v w
  have h := cartanThree_block_fundamental_zero (I := 𝓘(ℝ,F)) D hD hg _ dist.regular
    dist.preserves J hskew dist.invariant
    (fun U p h => ⟨(hJ p).clm_bundle_apply h,hDJ U p h⟩) a b X Y Z x hX hY hZ
  rw [hm] at h
  exact h

/-- A single nontrivial closed block rescaling suffices in the reverse direction.
The rescaled Cartan form is constructed here, including regularity on sections.
Only the two adapted atlases are used for the leaf argument. -/
theorem parallel_of_one_closed_rescaling
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (J : (p : M) → TR p →L[ℝ] TR p) (hJ : TangentEndDifferentiable J)
    (hsq : ∀ p v, J p (J p v) = -v)
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (K : (p : M) → Submodule ℝ (TR p)) [∀ p, (K p).HasOrthogonalProjection]
    (hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) K)
    (hinv : ∀ p v, v ∈ K p → J p v ∈ K p)
    (atlasL : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (K p)ᗮ) J)
    (atlasK : LeafDiskAtlas (I := 𝓘(ℝ,F)) K J)
    {a b : ℝ} (hab : a ≠ b)
    (hc : ∀ (X Y Z : (p : M) → TR p) (x : M),
      VecDiff (T% X) x → VecDiff (T% Y) x → VecDiff (T% Z) x →
      cartanThree (I := 𝓘(ℝ,F)) (fun p v w => blockMetric K a b p (J p v) w)
        X Y Z x = 0) :
    PreservesSubbundle D K := by
  have hs (p : M) (v w : TR p) : inner ℝ (J p v) w = -inner ℝ (J p w) v := by
    rw [← homega,← homega,ω.skew p (J p v) (J p w)]
  let T := fun p => a • (K p).starProjection + b •
    (ContinuousLinearMap.id ℝ (TR p) - (K p).starProjection)
  have hsym (p : M) (v w : TR p) : inner ℝ (T p v) w = inner ℝ v (T p w) := by
    calc
      _ = blockMetric K a b p w v := blockMetric_symmetric K a b p v w
      _ = inner ℝ v (T p w) := real_inner_comm v (T p w)
  let η : CartanForm 𝓘(ℝ,F) M :=
    { value := fun p => (blockMetricCLM K a b p).comp (J p)
      skew := by
        intro p v w
        change blockMetric K a b p (J p v) w = -blockMetric K a b p (J p w) v
        have comm (z : TR p) : (K p).starProjection (J p z) = J p ((K p).starProjection z) :=
          starProjection_commutes_of_skew_preserving (K p) (J p) (hs p) (hinv p) z
        rw [blockMetric_orthogonal_sum,blockMetric_orthogonal_sum,comm v,comm w,
          ← map_sub,← map_sub,hs p ((K p).starProjection v) ((K p).starProjection w),
          hs p (v - (K p).starProjection v) (w - (K p).starProjection w)]
        ring
      smooth := by
        intro Y Z x hY hZ
        let U := fun p => J p (Y p)
        let W := fun p => (K p).starProjection (U p)
        have hU : VecDiff (T% U) x := (hJ x).clm_bundle_apply hY
        have hW : VecDiff (T% W) x := (hK x).clm_bundle_apply hU
        have ha : VecDiff (T% (a • W)) x := hW.smul_const_section
        have hsub : VecDiff (T% (U-W)) x := mdifferentiableAt_sub_section hU hW
        have hb : VecDiff (T% (b • (U-W))) x := hsub.smul_const_section
        have hadd : VecDiff (T% (a • W + b • (U-W))) x :=
          mdifferentiableAt_add_section ha hb
        exact MDifferentiableAt.inner_bundle (E := TR) (F := F) (b := id)
          (IB := 𝓘(ℝ,F)) (IM := 𝓘(ℝ,F)) (v := a • W + b • (U-W)) (w := Z) hadd hZ
      closed := hc }
  have heta (p : M) (v w : TR p) : η.value p v (J p w) = inner ℝ (T p v) w := by
    rw [η.skew]
    change -inner ℝ (T p (J p (J p w))) v = inner ℝ (T p v) w
    rw [hsq,map_neg,inner_neg_left,neg_neg,hsym p w v,real_inner_comm]
  refine parallel_of_spectral_forms D hD hg hK ω η hab hsq
    (fun _ p h => (hJ p).clm_bundle_apply h) homega heta hsym ?_ ?_ atlasL atlasK
  · intro p v hv
    change blockScale K a b p v = a • v
    simp [blockScale,(K p).starProjection_eq_self_iff.mpr hv]
  · intro p v hv
    change blockScale K a b p v = b • v
    simp [blockScale,(K p).starProjection_apply_eq_zero_iff.mpr hv]

private theorem parallel_of_closed_split_member (k l : ℕ)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (P : ∀ p, Submodule ℂ (V p))
    (hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) (fun p => realPlane (e p) (P p)))
    (atlasL : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (realPlane (e p) (P p))ᗮ) J)
    (atlasK : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => realPlane (e p) (P p)) J)
    {q : ℝ} (hq : 0 < q)
    (hc : ∀ (X Y Z : (p : M) → TR p) (x : M),
      VecDiff (T% X) x → VecDiff (T% Y) x → VecDiff (T% Z) x →
      cartanThree (I := 𝓘(ℝ,F)) (fun p v w =>
        (inner ℂ (orthogonalRescale (P p) (Real.exp q) (Real.exp (-(k:ℝ)*q/l))
          (e p (J p v))) (e p w)).re) X Y Z x = 0) :
    PreservesSubbundle D (fun p => realPlane (e p) (P p)) := by
  let K := fun p => realPlane (e p) (P p)
  have hsq (p : M) (v : TR p) : J p (J p v) = -v := by
    apply (e p).injective
    rw [heJ,heJ,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  let a := Real.exp q
  let b := Real.exp (-(k:ℝ)*q/l)
  have hab : a ≠ b := by
    have hle : -(k:ℝ)*q/l ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hq.le)
      (Nat.cast_nonneg _)
    exact (Real.exp_lt_exp.mpr (hle.trans_lt hq)).ne'
  have hm : blockMetric K a b =
      (fun p (v w : TR p) => (inner ℂ (orthogonalRescale (P p) a b (e p v)) (e p w)).re) :=
    funext fun p => funext fun v => funext fun w => identify_block_metric e he P a b p v w
  refine parallel_of_one_closed_rescaling D hD hg J hJ hsq ω homega K hK
    (fun p => realPlane_complex_invariant (e p) (P p) (J p) (heJ p)) atlasL atlasK hab ?_
  rw [hm]
  exact hc

/-- Fixed-distribution criterion on a surface admitting the two leaf atlases.
This equivalence concerns the explicit split family. No assertion that an
arbitrary sequence admits a normalized limit is made here. -/
theorem fixed_distribution_iff_exact_period_curve {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (P : ∀ p, Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = k) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = l)
    (hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) (fun p => realPlane (e p) (P p)))
    (atlasL : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (realPlane (e p) (P p))ᗮ) J)
    (atlasK : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => realPlane (e p) (P p)) J)
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    PreservesSubbundle D (fun p => realPlane (e p) (P p)) ↔
      ExactPeriodCurve μ k l e J P frame period := by
  have hinv (p : M) := realPlane_complex_invariant (e p) (P p) (J p) (heJ p)
  constructor
  · intro hpar
    exact ParallelComplexDistribution.exact_period_curve μ hk hl D hD hg e he J hJ hDJ
      ω homega P ⟨hP,hQ,hinv,hK,hpar⟩ frame period
  · intro curve
    exact parallel_of_closed_split_member k l D hD hg e he J heJ hJ ω homega P hK
      atlasL atlasK (q := 1) zero_lt_one (curve.2 1 zero_lt_one).2.2.2.1

/-- Approaching the bound in a *specified* split pencil. Its closedness is
tested on vector fields and the event is the actual plane distortion event.
The definition does not demand exact equality or full event volume. -/
@[expose] def ApproachableSplit (k l : ℕ)
    (e : ∀ p, TR p ≃ₗ[ℝ] V p) (J : (p : M) → TR p →L[ℝ] TR p)
    (P : ∀ p, Submodule ℂ (V p)) (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) : Prop :=
  ∀ U ∈ 𝓝 (period ((potentialSpace F M).mkQ (fun p v => ‖frame p v‖^2))),
    ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧ q < ε ∧
      let a := Real.exp q
      let b := Real.exp (-(k:ℝ)*q/l)
      let A := fun p => orthogonalRescale (P p) a b
      let E := planeDistortionEvent A k q
      let B := (∫ p, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A p)).re ∂μ)
        - 2 ^ (k+l)
      period ((potentialSpace F M).mkQ (splitDiagonal P frame a b)) ∈ U ∧
      (∀ p v, ‖A p v - v‖ ≤ ε * ‖v‖) ∧
      (∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
        VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F))
          (fun p v w => (inner ℂ (A p (e p (J p v))) (e p w)).re) X Y Z x = 0) ∧
      0 < B ∧ 1 - ε ≤ (mixedProfile k l 1 q - 2 ^ (k+l)) * μ.real E / B

/-- For a fixed regular split family, approximation is equivalent to
parallelism. The reverse implication uses only one of the admissible closed
rescalings. The unrestricted spectral sequence is treated separately below. -/
theorem fixed_split_approachable_iff_parallel {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (P : ∀ p, Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = k) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = l)
    (hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) (fun p => realPlane (e p) (P p)))
    (atlasL : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (realPlane (e p) (P p))ᗮ) J)
    (atlasK : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => realPlane (e p) (P p)) J)
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    ApproachableSplit μ k l e J P frame period ↔
      PreservesSubbundle D (fun p => realPlane (e p) (P p)) := by
  constructor
  · intro near
    obtain ⟨q,hq,_,_,_,hc,_⟩ := near Set.univ univ_mem 1 zero_lt_one
    exact parallel_of_closed_split_member k l D hD hg e he J heJ hJ ω homega P hK
      atlasL atlasK hq hc
  · intro hpar U hU ε hε
    have dist : ParallelComplexDistribution k l D e J P :=
      ⟨hP,hQ,fun p => realPlane_complex_invariant (e p) (P p) (J p) (heJ p),hK,hpar⟩
    obtain ⟨q,hq,hsmall,hper,_,hclose,_,hc,_,_,_,hB,heq⟩ :=
      ParallelComplexDistribution.period_attainment μ hk hl D hD hg e he J heJ hJ hDJ
        ω homega P dist frame period hU hε
    exact ⟨q,hq,hsmall,hper,hclose,hc,hB,(sub_le_self 1 hε.le).trans_eq heq.symm⟩

variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

/-- From a uniformly converging sequence of normalized spectra to one parallel
complex distribution and its exact period curve. The chart input concerns
only the two actual spectral distributions when the ranks and range identity
have been proved. It supplies no optimal permutation, limiting threshold,
parallelism, differentiability of spectral projections, or closed split form. -/
theorem moving_threshold_geometric_route {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (d s : ℕ → ℝ) (h : ℕ → C(M, (Fin k ⊕ Fin l) → ℝ))
    (w : C(M, (Fin k ⊕ Fin l) → ℝ))
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0) (hs : ∀ j, 0 ≤ s j)
    (hw : Tendsto h atTop (𝓝 w)) (hbal : ∀ j x, ∑ i, h j x i = 0)
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) *
        μ.real {x | s j ≤ spectralAmplitude (h j x)} /
        (∫ x, midpointQuotient (d j) (h j x) ∂μ)) atTop (𝓝 1))
    {n : ℕ} (S : ∀ p, Module.End ℂ (V p)) (hS : ∀ p, (S p).IsSymmetric)
    (hn : ∀ p, Module.finrank ℂ (V p) = n)
    (perm : ∀ _ : M, (Fin k ⊕ Fin l) ≃ Fin n)
    (labels : ∀ p i, (hS p).eigenvalues (hn p) (perm p i) = w p i)
    (hne : ∃ p, S p ≠ 0)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v z, inner ℝ v z = (inner ℂ (e p v) (e p z)).re)
    (T : (p : M) → TR p →L[ℝ] TR p) (hT : TangentEndDifferentiable T)
    (hTS : ∀ p v, e p (T p v) = S p (e p v))
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (ω η : CartanForm 𝓘(ℝ,F) M)
    (homega : ∀ p v z, ω.value p v (J p z) = inner ℝ v z)
    (heta : ∀ p v z, η.value p v (J p z) = inner ℝ (T p v) z)
    (charts : ∀ r u : ℝ, r ≠ u →
      (∀ p, Module.finrank ℂ (LinearMap.range (rootProjector (S p) r u)) = k) →
      (∀ p, LinearMap.range (rootProjector (S p) r u) = Module.End.eigenspace (S p) (r : ℂ)) →
      Nonempty (LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (tangentRootPlane e S r u p)ᗮ) J) ∧
      Nonempty (LeafDiskAtlas (I := 𝓘(ℝ,F)) (tangentRootPlane e S r u) J))
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    ∃ t r u : ℝ, 0 < t ∧ r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      Tendsto s atTop (𝓝 t) ∧
      Tendsto (fun j => μ.real {x | s j ≤ spectralAmplitude (h j x)})
        atTop (𝓝 (μ.real Set.univ)) ∧
      let P := fun p => LinearMap.range (rootProjector (S p) r u)
      let K := tangentRootPlane e S r u
      (∀ p, spectralAmplitude (w p) = t ∧ P p = Module.End.eigenspace (S p) (r : ℂ) ∧
        Module.finrank ℝ (K p) = 2*k ∧ Module.finrank ℝ (K p)ᗮ = 2*l ∧
        (∀ v, v ∈ K p ↔ T p v = r • v) ∧ (∀ v, v ∈ (K p)ᗮ ↔ T p v = u • v)) ∧
      ParallelComplexDistribution k l D e J P ∧ ExactPeriodCurve μ k l e J P frame period := by
  obtain ⟨t,r,u,ht,hru,hr,hu,hlim,hmass,hall⟩ :=
    moving_threshold_projector (μ := μ) hk hl d s h w hd hd₀ hs hw hbal near S hS hn perm labels hne
  let P := fun p => LinearMap.range (rootProjector (S p) r u)
  have hP (p : M) : Module.finrank ℂ (P p) = k := (hall p).2.2.1
  have hQ (p : M) : Module.finrank ℂ (P p)ᗮ = l := by
    have hc : k + l = n := by simpa using Fintype.card_congr (perm p)
    exact Submodule.finrank_add_finrank_orthogonal' (by rw [hP,hn,hc])
  have hrange (p : M) : LinearMap.range (rootProjector (S p) r u) =
      Module.End.eigenspace (S p) (r : ℂ) := (hall p).2.2.2.1
  have hblock (p : M) := root_tangent_fibre (e p) (he p) (T p) (S p)
    (hS p) (hTS p) hru (hrange p)
  obtain ⟨⟨atlasL⟩,⟨atlasK⟩⟩ := charts r u hru hP hrange
  have hreg := rank_projector_differentiable e he T hT S hS hTS hru hrange
  have hpar := rank_projector_parallel D hD hg e he T hT S hS hTS J heJ hJ ω η
    homega heta hru hrange atlasL atlasK
  refine ⟨t,r,u,ht,hru,hr,hu,hlim,hmass,?_,
    ⟨hP,hQ,fun p => realPlane_complex_invariant (e p) (P p) (J p) (heJ p),hreg,hpar⟩,
    affine_projector_exact_period_curve μ hk hl e he T J
      (fun p => real_symmetric_of_complex (e p) (he p) (T p) (S p) (hS p) (hTS p))
      heJ ω η homega heta P hP hQ r u (fun p => (hblock p).1) frame period⟩
  intro p
  refine ⟨(hall p).1,hrange p,?_,?_,(hblock p).2.1,(hblock p).2.2⟩
  · change Module.finrank ℝ (realPlane (e p) (P p)) = 2*k
    rw [real_plane_finrank,hP]
  · change Module.finrank ℝ (realPlane (e p) (P p))ᗮ = 2*l
    rw [real_plane_orthogonal (e p) (he p),real_plane_finrank,hQ]

end CYDistortion
