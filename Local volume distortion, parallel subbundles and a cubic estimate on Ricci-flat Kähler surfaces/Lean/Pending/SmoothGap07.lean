module
public import Pending.MainSurface07
public import Pending.LoopObstruction07
public import Pending.ProfileGraph07
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict interior gap from two loop actions, including an explicit uniform
lower bound on the weighted moment for every comparison at the same metric. -/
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


open Secant K3Holonomy
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

theorem strict_interior_of_loops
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
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (length : C(E × M,ℝ))
    (h : ∀ f, f ∈ primitiveProfiles μ e J ↔ ∃ v : E, ‖v‖ = 1 ∧ ∀ p, f p = length (v,p))
    (hne : (primitiveProfiles μ e J).Nonempty)
    (p : M) (frame : V p ≃ₗ[ℂ] K3Holonomy.C2)
    (hphase : RealizesLoop D e p frame phase) (hturn : RealizesLoop D e p frame turn) :
    ¬nearAtSurface μ e J ∧
    cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)) < 1 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℝ) (A H : LineForm V) (q : C(M,ℝ)),
      ClosedComparison μ e J d A H q → ε ≤ weightedMoment μ d A q := by
  have hK := compact_profiles_of_sphere _ length h
  have ho := no_parallel_line_of_loops D hg e J p frame hphase hturn
  have hn := (surface_equivalences μ D hD hg e he J heJ hJ hDJ ω homega charts hK).1
  have hp := primitive_score_iff_parallel μ D hD hg e he J heJ hJ hDJ ω homega charts hK hne
  let Q := cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J))
  have hQ : Q < 1 := by
    obtain ⟨f,hf⟩ := hne
    have hm : (f : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨_,hf,rfl⟩
    exact lt_of_le_of_ne (cutoff_family_bounds hm (primitive_unit μ e J).to_family).1
      (fun heq => ho (hp.mp heq))
  have hpos : 0 < 1-Q := sub_pos.mpr hQ
  refine ⟨fun t => ho (hn.mp t),hQ,(1-Q)^3/27,by positivity,?_⟩
  intro d A H q hpair
  have hb : (1-Q)^3 ≤ 27 * weightedMoment μ d A q := global_moment_bound μ hpair
  linarith only [hb]

end CYDistortion
