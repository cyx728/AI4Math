module
public import Pending.SmoothGap07
public import Pending.CutoffPeriods07
import all TangentDeformation

/-! For smooth backgrounds with two explicit holonomy actions, every score
is strictly below one. Under cutoff convergence the scores have limit one.
In particular a uniform positive deficit along the family is impossible. -/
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
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))
attribute [local instance] real_plane_projectable


open Secant K3Holonomy
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Witness data at a smooth member. The definition does not involve
a supremum, a limiting sequence, or absence of a parallel line. -/
@[expose] def twoLoopData (B : RiemannianBundle TR) (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : Prop :=
  letI := B
  ∃ (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F TR) (D : CovariantDerivative 𝓘(ℝ,F) F TR)
    (ω : CartanForm 𝓘(ℝ,F) M) (length : C(E × M,ℝ)) (p : M) (frame : V p ≃ₗ[ℂ] K3Holonomy.C2),
    D.torsion = 0 ∧
    CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D) ∧
    (∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re) ∧
    (∀ p v, e p (J p v) = Complex.I • e p v) ∧ TangentEndDifferentiable J ∧
    (∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v)) ∧
    (∀ p v w, ω.value p v (J p w) = inner ℝ v w) ∧ closedLineCharts e J ∧
    (∀ f, f ∈ primitiveProfiles μ e J ↔ ∃ v : E, ‖v‖ = 1 ∧ ∀ x, f x = length (v,x)) ∧
    RealizesLoop D e p frame phase ∧ RealizesLoop D e p frame turn

variable (B : ℕ → RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x))
  (e : ℕ → ∀ p : M, TangentSpace 𝓘(ℝ,F) p ≃ₗ[ℝ] V p)
  (J : ℕ → (p : M) → TangentSpace 𝓘(ℝ,F) p →L[ℝ] TangentSpace 𝓘(ℝ,F) p)

@[expose] def smoothProfiles (j : ℕ) : Set C(M,ℝ) :=
  letI := B j
  primitiveProfiles μ (e j) (J j)

theorem strict_scores_tend_to_one
    (data : ∀ j, twoLoopData μ E (B j) (e j) (J j))
    (H : ℕ → LineForm V) (Z : ℕ → ℕ → LineForm V) (c : ℕ → ℝ) (flat : ℕ → M → ℝ)
    (hh : ∀ j, (H j).z ∈ smoothProfiles μ B e J j)
    (ht : ∀ j x, (H j).t x = 0) (hz : ∀ m j x, 0 ≤ (Z m j).z x)
    (he : ∀ m j, (∫ x, polar (H j) (Z m j) x ∂μ) =
      ∫ x, polar (H j) (resolvedClass (H j) (c j)) x ∂μ)
    (hb : ∀ m, ∃ C : ℝ, ∀ j, ∀ᵐ x ∂μ, ‖(Z m j).z x‖ ≤ C)
    (hl : ∀ m, ∀ᵐ x ∂μ, Tendsto (fun j => (Z m j).z x) atTop (𝓝 (flat m x)))
    (hm : ∀ m, AEStronglyMeasurable (flat m) μ)
    (hf : ∃ C : ℝ, ∀ m, ∀ᵐ x ∂μ, ‖flat m x‖ ≤ C)
    (hend : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, flat m x = 1) :
    let Q := fun j => cutoffFamilyScore μ (profileFunctions (smoothProfiles μ B e J j))
    (∀ j, Q j < 1) ∧ Tendsto Q atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 1 - ε < Q j := by
  have hu (j : ℕ) : unitProfiles μ (smoothProfiles μ B e J j) := by
    letI := B j
    obtain ⟨hs,_⟩ := data j
    letI := hs
    exact primitive_unit μ (e j) (J j)
  have hlim := (boundary_by_cutoff_periods (smoothProfiles μ B e J) H Z c flat
    hu hh ht hz he hb hl hm hf hend).2
  refine ⟨?_,hlim,fun ε hε => hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))⟩
  intro j
  letI := B j
  obtain ⟨hs,D,ω,length,p,frame,hD,hg,hei,heJ,hJ,hDJ,homega,charts,hL,ha,hb'⟩ := data j
  letI := hs
  exact (strict_interior_of_loops μ D hD hg (e j) hei (J j) heJ hJ hDJ ω homega
    charts length hL ⟨_,hh j⟩ p frame ha hb').2.1

end CYDistortion
