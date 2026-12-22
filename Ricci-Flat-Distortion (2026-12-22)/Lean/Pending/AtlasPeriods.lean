module
public import PeriodAttainment
public import Pending.SpectralLeaf

public section
open Filter
open scoped Topology
namespace CYDistortion

section Manifold

open MeasureTheory Bundle
open scoped Manifold Bundle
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

/-- Given a two-root self-adjoint deformation with adapted disk atlases on
a surface, recover the parallel distribution and produce the actual exact
rescaling pencil in the quotient by global potentials. -/
theorem spectral_atlas_period_attainment {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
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
    (T : (p : M) → TR p →L[ℝ] TR p)
    (ω η : CartanForm 𝓘(ℝ,F) M) {a b : ℝ} (hab : a ≠ b)
    (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (heta : ∀ p v w, η.value p v (J p w) = inner ℝ (T p v) w)
    (hsym : ∀ p v w, inner ℝ (T p v) w = inner ℝ v (T p w))
    (hk' : ∀ p v, v ∈ realPlane (e p) (P p) → T p v = a • v)
    (hl' : ∀ p v, v ∈ (realPlane (e p) (P p))ᗮ → T p v = b • v)
    (atlasL : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (realPlane (e p) (P p))ᗮ) J)
    (atlasK : LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => realPlane (e p) (P p)) J)
    (u : ∀ p, F ≃ₗ[ℂ] V p)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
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
  have hsq (p : M) (v : TR p) : J p (J p v) = -v := by
    apply (e p).injective
    rw [heJ, heJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have hpar := parallel_of_spectral_forms D hT hg hreg ω η hab hsq
    (fun X x h => (hJ X x h).1) homega heta hsym hk' hl' atlasL atlasK
  exact parallel_distribution_period_attainment μ hk hl D hT hg e he J heJ hs hJ P hP hQ
    hreg hpar u period hU hε

end Manifold
end CYDistortion
