module
public import Pending.SurfaceSecant06
import all TangentDeformation
import Mathlib.Tactic.NormNum

/-! Geometry of the surface secant. The continuous family is a family
of lengths of normalized primitive harmonic representatives. The varying
metric amplitude itself does not have to lie in a compact family.
The two leaf atlases are still required for the spectral distributions. -/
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


variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

theorem surface_periods_parallel {Y Θ : Type*} [TopologicalSpace Y] [TopologicalSpace Θ]
    [FirstCountableTopology Θ] {K : Set Θ} (hK : IsCompact K)
    (f : Y × Θ → C(M,ℝ)) (hf : Continuous f)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {θ : ℕ → Θ} (hθ : ∀ j, θ j ∈ K)
    {a : ℕ → C(M,ℝ)} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ j, Secant.SurfacePeriods μ (d j) (a j) (f (y j,θ j)))
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (near : Tendsto (fun j => c j * μ.real {p | c j ≤ a j p} / d j) atTop (𝓝 1))
    (w : Θ → C(M, (Fin 1 ⊕ Fin 1) → ℝ))
    (hzero : ∀ z ∈ K, ∀ p, ∑ i, w z p i = 0)
    (hunit : ∀ z ∈ K, (∫ p, ∑ i, (w z p i)^2 ∂μ) = 1)
    (hf₀ : ∀ z ∈ K, ∀ p, f (y₀,z) p = Real.sqrt 2 * spectralAmplitude (w z p))
    (S : Θ → ∀ p, Module.End ℂ (V p))
    (hS : ∀ z p, (S z p).IsSymmetric)
    (hn : ∀ p, Module.finrank ℂ (V p) = 2)
    (perm : ∀ _ : M, (Fin 1 ⊕ Fin 1) ≃ Fin 2)
    (labels : ∀ z ∈ K, ∀ p i, (hS z p).eigenvalues (hn p) (perm p i) = w z p i)
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v z, inner ℝ v z = (inner ℂ (e p v) (e p z)).re)
    (T : Θ → (p : M) → TR p →L[ℝ] TR p) (hT : ∀ z ∈ K, TangentEndDifferentiable (T z))
    (hTS : ∀ z ∈ K, ∀ p v, e p (T z p v) = S z p (e p v))
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (ω : CartanForm 𝓘(ℝ,F) M) (η : Θ → CartanForm 𝓘(ℝ,F) M)
    (homega : ∀ p v z, ω.value p v (J p z) = inner ℝ v z)
    (heta : ∀ z ∈ K, ∀ p v u, (η z).value p v (J p u) = inner ℝ (T z p v) u)
    (charts : ∀ z ∈ K, ∀ r u : ℝ, r ≠ u →
      (∀ p, Module.finrank ℂ (LinearMap.range (rootProjector (S z p) r u)) = 1) →
      (∀ p, LinearMap.range (rootProjector (S z p) r u) = Module.End.eigenspace (S z p) (r : ℂ)) →
      Nonempty (LeafDiskAtlas (I := 𝓘(ℝ,F)) (fun p => (tangentRootPlane e (S z) r u p)ᗮ) J) ∧
      Nonempty (LeafDiskAtlas (I := 𝓘(ℝ,F)) (tangentRootPlane e (S z) r u) J))
    (frame : ∀ p, F ≃ₗ[ℂ] V p)
    (period : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C) :
    ∃ z ∈ K, ∃ r u : ℝ, r ≠ u ∧
      let P := fun p => LinearMap.range (rootProjector (S z p) r u)
      (∀ p, P p = Module.End.eigenspace (S z p) (r : ℂ)) ∧
      ParallelComplexDistribution 1 1 D e J P ∧ ExactPeriodCurve μ 1 1 e J P frame period := by
  obtain ⟨z,hz,φ,hφ,_,hlim⟩ := Secant.surface_subsequence hK f hf hy hθ hd h
  have heq (p : M) : f (y₀,z) p =
      Real.sqrt (((1:ℕ):ℝ)+((1:ℕ):ℝ)^2/((1:ℕ):ℝ)) * spectralAmplitude (w z p) := by
    rw [hf₀ z hz p]
    norm_num
  have hdiff (j : ℕ) : Continuous (fun p => Real.sqrt (a (φ j) p / d (φ j)) -
      f (y₀,z) p) :=
    ((a (φ j)).continuous.div_const _).sqrt.sub (f (y₀,z)).continuous
  have hi (j : ℕ) := ((hdiff j).pow 2).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hm (j : ℕ) := (hdiff j).measurable
  simp_rw [heq] at hlim hm hi
  obtain ⟨_,r,u,_,hru,_,_,hfib,dist,curve⟩ :=
    l2_geometric_route μ (k := 1) (l := 1) (by decide) (by decide)
      (fun j p => a (φ j) p) (d ∘ φ) (c ∘ φ) (fun j => (h (φ j)).pos) (fun j => hc _)
      (near.comp hφ.tendsto_atTop) (w z) (hzero z hz) (hunit z hz) hm hi hlim
      (S z) (hS z) hn perm (labels z hz) D hD hg e he (T z) (hT z hz)
      (hTS z hz) J heJ hJ ω (η z) homega (heta z hz) (charts z hz) frame period
  exact ⟨z,hz,r,u,hru,fun p => (hfib p).2.1,dist,curve⟩

end CYDistortion
