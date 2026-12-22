module

public import SharpDeformation
public import TangentDeformation

public section
namespace CYDistortion

section Point

variable {R V : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A complex plane regarded as a real distribution via a fibre identification. -/
@[expose] noncomputable def realPlane (e : R ≃ₗ[ℝ] V) (P : Submodule ℂ V) : Submodule ℝ R :=
  (P.restrictScalars ℝ).comap e.toLinearMap

/-- The real orthogonal projector agrees with the Hermitian projector.
Only the identification of the original inner products is required. -/
theorem identify_plane_projection (e : R ≃ₗ[ℝ] V)
    (hg : ∀ u w, inner ℝ u w = (inner ℂ (e u) (e w)).re)
    (P : Submodule ℂ V) [(realPlane e P).HasOrthogonalProjection] (v : R) :
    e ((realPlane e P).starProjection v) = P.starProjection (e v) := by
  let p := P.starProjection (e v)
  have hp : e.symm p ∈ realPlane e P := by
    change e (e.symm p) ∈ P
    rw [e.apply_symm_apply]
    exact P.starProjection_apply_mem _
  have hq : v - e.symm p ∈ (realPlane e P)ᗮ := by
    apply ((realPlane e P).mem_orthogonal _).mpr
    intro w hw
    have h : inner ℂ (e w) (e v - p) = 0 :=
      (P.mem_orthogonal _).mp (P.sub_starProjection_mem_orthogonal (e v)) (e w) hw
    rw [hg, map_sub, e.apply_symm_apply, h, Complex.zero_re]
  rw [(realPlane e P).eq_starProjection_of_mem_orthogonal hp hq, e.apply_symm_apply]

theorem realPlane_complex_invariant (e : R ≃ₗ[ℝ] V) (P : Submodule ℂ V)
    (J : R →L[ℝ] R) (hJ : ∀ u, e (J u) = Complex.I • e u) :
    ∀ u ∈ realPlane e P, J u ∈ realPlane e P := by
  intro u hu
  change e (J u) ∈ P
  rw [hJ]
  exact P.smul_mem _ hu

end Point

/-- The scaled real metric used in the connection computation and the relative
complex operator used in the determinant computations are the same metric. -/
theorem identify_block_metric {X : Type*} {R V : X → Type*}
    [∀ p, NormedAddCommGroup (R p)] [∀ p, InnerProductSpace ℝ (R p)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [∀ p, FiniteDimensional ℂ (V p)]
    (e : ∀ p, R p ≃ₗ[ℝ] V p)
    (hg : ∀ p u w, inner ℝ u w = (inner ℂ (e p u) (e p w)).re)
    (P : ∀ p, Submodule ℂ (V p)) [∀ p, (realPlane (e p) (P p)).HasOrthogonalProjection]
    (a b : ℝ) (p : X) (u w : R p) :
    blockMetric (fun x => realPlane (e x) (P x)) a b p u w =
      (inner ℂ (orthogonalRescale (P p) a b (e p u)) (e p w)).re := by
  unfold blockMetric blockScale
  rw [hg p, map_add, map_smul, map_smul, map_sub,
    identify_plane_projection (e p) (hg p) (P p), rescale_apply_projections,
    Submodule.starProjection_orthogonal_val]

section Manifold

open MeasureTheory Bundle
open scoped Manifold ContDiff Bundle
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [IsManifold 𝓘(ℝ,F) 2 M] [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))

/-- A single deformation on a tangent bundle. Complex Hermitian fibres are
identified with the real tangent spaces by e. The frame u is used only for
the obstruction to a global potential. The conclusion uses the actual metric
pairing obtained from the relative endomorphism, also in the Cartan identity. -/
theorem parallel_distribution_nearby_attainment {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hT : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p (v w : TR p), inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p)
    (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hs : ∀ (p : M) (v w : TR p), inner ℝ (J p v) w = -inner ℝ (J p w) v)
    (hJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      VecDiff (T% (fun y => J y (U y))) p ∧
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (P : ∀ p, Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = k) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = l)
    [∀ p, (realPlane (e p) (P p)).HasOrthogonalProjection]
    (hreg : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) (fun p => realPlane (e p) (P p)))
    (hpar : PreservesSubbundle D (fun p => realPlane (e p) (P p)))
    (u : ∀ p, F ≃ₗ[ℂ] V p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      let A := fun p => orthogonalRescale (P p) (Real.exp r) (Real.exp (-(k : ℝ)*r/l))
      let g := fun p (v w : TR p) => (inner ℂ (A p (e p v)) (e p w)).re
      let E := planeDistortionEvent A k r
      let B := (∫ p, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A p)).re ∂μ)
        - 2 ^ (k+l)
      (∀ p v, ‖A p v - v‖ ≤ ε * ‖v‖) ∧
      (∀ p v, v ≠ 0 → 0 < g p v v) ∧
      (∀ (X Y Z : (p : M) → TR p) (x : M), VecDiff (T% X) x → VecDiff (T% Y) x →
        VecDiff (T% Z) x → cartanThree (I := 𝓘(ℝ,F)) (fun p v w => g p (J p v) w) X Y Z x = 0) ∧
      (∀ p (f : F ≃ₗ[ℂ] V p), (frameGram f (A p)).det = (frameGram f LinearMap.id).det) ∧
      (¬ ∃ f : M → ℝ, Continuous f ∧ ∀ p (v : F),
        (inner ℂ (A p (u p v)) (u p v)).re - ‖u p v‖^2 = chartLeviDiagonal f p v) ∧
      E = Set.univ ∧ 0 < B ∧ (mixedProfile k l 1 r - 2 ^ (k+l)) * μ.real E / B = 1 := by
  obtain ⟨r,hr,hsmall,hclose,hrest⟩ := nearby_split_curve μ hk hl P hP hQ u hε
  let a := Real.exp r
  let b := Real.exp (-(k : ℝ)*r/l)
  let K := fun p => realPlane (e p) (P p)
  have hmetric : blockMetric K a b =
      (fun p (v w : TR p) => (inner ℂ (orthogonalRescale (P p) a b (e p v)) (e p w)).re) :=
    funext fun p => funext fun v => funext fun w => identify_block_metric e he P a b p v w
  refine ⟨r,hr,hsmall,hclose,?_,?_,hrest⟩
  · intro p v hv
    have hp := blockMetric_pos K (Real.exp_pos r) (Real.exp_pos (-(k : ℝ)*r/l)) p hv
    change 0 < blockMetric K a b p v v at hp
    rw [hmetric] at hp
    exact hp
  · intro X Y Z x hX hY hZ
    have h := cartanThree_block_fundamental_zero (I := 𝓘(ℝ,F)) D hT hg K hreg hpar J hs
      (fun p => realPlane_complex_invariant (e p) (P p) (J p) (heJ p)) hJ
      a b X Y Z x hX hY hZ
    rw [hmetric] at h
    exact h

end Manifold
end CYDistortion
