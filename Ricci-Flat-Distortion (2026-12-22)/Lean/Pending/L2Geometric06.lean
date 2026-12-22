module
public import Pending.GeometricRoute06
public import Pending.L2Projector06
import all TangentDeformation
import Mathlib.Tactic.Ring

/-! This route uses only convergence in mean square of the normalized
event amplitude. The finite quotients have variable thresholds and the
limit need not be taken at any continuity point of a distribution. -/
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


theorem cofinal_of_event_ratio {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (a : ℕ → X → ℝ) (b c : ℕ → ℝ)
    (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j)
    (near : Tendsto (fun j => c j * ν.real {x | c j ≤ a j x} / b j) atTop (𝓝 1)) :
    cofinalLevels ν (fun j x => Real.sqrt (a j x / b j)) := by
  intro q hq N
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp near).1 q hq)
  let j := max N K
  have ht := div_pos (hc j) (hb j)
  refine ⟨j, le_max_left _ _, Real.sqrt (c j / b j), Real.sqrt_pos.2 ht, ?_⟩
  have he : {x | Real.sqrt (c j / b j) ≤ Real.sqrt (a j x / b j)} =
      {x | c j ≤ a j x} := by
    ext x
    simp only [Set.mem_setOf_eq, Real.sqrt_le_sqrt_iff' ht, div_le_div_iff_of_pos_right (hb j)]
  unfold levelCharge
  rw [Real.sq_sqrt ht.le, he,div_mul_eq_mul_div]
  exact hK j (le_max_right _ _)

variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

/-- Here a is the pointwise cost of the observed maximal distortion, c the
threshold cost, and b the integrated midpoint deficit. The limit field is
normalized by its integrated squared trace norm. -/
theorem l2_geometric_route {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (a : ℕ → M → ℝ) (b c : ℕ → ℝ)
    (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j)
    (near : Tendsto (fun j => c j * μ.real {x | c j ≤ a j x} / b j) atTop (𝓝 1))
    (w : C(M, (Fin k ⊕ Fin l) → ℝ))
    (hzero : ∀ p, ∑ i, w p i = 0)
    (hunit : (∫ p, ∑ i, (w p i)^2 ∂μ) = 1)
    (hm : ∀ j, Measurable (fun p => Real.sqrt (a j p / b j) -
      Real.sqrt ((k:ℝ)+(k:ℝ)^2/l)*spectralAmplitude (w p)))
    (hi : ∀ j, Integrable (fun p => (Real.sqrt (a j p / b j) -
      Real.sqrt ((k:ℝ)+(k:ℝ)^2/l)*spectralAmplitude (w p))^2) μ)
    (hlim : Tendsto (fun j => ∫ p, (Real.sqrt (a j p / b j) -
      Real.sqrt ((k:ℝ)+(k:ℝ)^2/l)*spectralAmplitude (w p))^2 ∂μ) atTop (𝓝 0))
    {n : ℕ} (S : ∀ p, Module.End ℂ (V p)) (hS : ∀ p, (S p).IsSymmetric)
    (hn : ∀ p, Module.finrank ℂ (V p) = n)
    (perm : ∀ _ : M, (Fin k ⊕ Fin l) ≃ Fin n)
    (labels : ∀ p i, (hS p).eigenvalues (hn p) (perm p i) = w p i)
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
      let P := fun p => LinearMap.range (rootProjector (S p) r u)
      let K := tangentRootPlane e S r u
      (∀ p, spectralAmplitude (w p) = t ∧ P p = Module.End.eigenspace (S p) (r : ℂ) ∧
        Module.finrank ℝ (K p) = 2*k ∧ Module.finrank ℝ (K p)ᗮ = 2*l ∧
        (∀ v, v ∈ K p ↔ T p v = r • v) ∧ (∀ v, v ∈ (K p)ᗮ ↔ T p v = u • v)) ∧
      ParallelComplexDistribution k l D e J P ∧ ExactPeriodCurve μ k l e J P frame period := by
  have hco := cofinal_of_event_ratio a b c hb hc near
  obtain ⟨t,r,u,ht,hru,hr,hu,hall⟩ :=
    l2_threshold_projector (μ := μ) hk hl (fun j p => Real.sqrt (a j p / b j)) w
      hzero hunit hm hi hlim hco S hS hn perm labels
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
  refine ⟨t,r,u,ht,hru,hr,hu,?_,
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
