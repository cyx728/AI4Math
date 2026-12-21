module
public import Events09
import Mathlib.Tactic.NormNum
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

universe u v w
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type v} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [IsManifold 𝓘(ℝ,F) 2 M] [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  {V : M → Type w} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))
attribute [local instance] real_plane_projectable


open Secant
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]


variable {e : ∀ p, TangentSpace 𝓘(ℝ,F) (M := M) p ≃ₗ[ℝ] V p} {J : (p : M) → TangentSpace 𝓘(ℝ,F) (M := M) p →L[ℝ] TangentSpace 𝓘(ℝ,F) (M := M) p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}


theorem raw_gap09 (h : RawComparison μ e J d A H) :
    (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 ≤
      (24/5)*weightedMoment μ d A (normalizedLineProfile d H) :=
  global_moment_bound_improved μ (RawComparison.normalize μ h)

/- Ratios over every background and raw comparison in the given universes.
There is no compactness premise on the set of profiles. -/
@[expose] def comparisonRatios09 : Set ℝ :=
  {x | ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : FiniteDimensional ℂ F) (_ : FiniteDimensional ℝ F) (_ : CompleteSpace F)
    (M : Type v) (_ : TopologicalSpace M) (_ : ChartedSpace F M) (_ : CompactSpace M)
    (_ : Nonempty M) (_ : IsManifold 𝓘(ℝ,F) 2 M) (_ : MeasurableSpace M)
    (μ : Measure M) (_ : IsProbabilityMeasure μ)
    (_ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x))
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x))
    (V : M → Type w) (_ : ∀ p, NormedAddCommGroup (V p)) (_ : ∀ p, InnerProductSpace ℂ (V p))
    (_ : ∀ p, FiniteDimensional ℂ (V p)) (_ : OpensMeasurableSpace M)
    (_ : PreconnectedSpace M) (_ : μ.IsOpenPosMeasure)
    (e : ∀ p, TangentSpace 𝓘(ℝ,F) (M := M) p ≃ₗ[ℝ] V p)
    (J : (p : M) → TangentSpace 𝓘(ℝ,F) p →L[ℝ] TangentSpace 𝓘(ℝ,F) p)
    (d : ℝ) (A H : LineForm V), RawComparison μ e J d A H ∧
    0 < weightedMoment μ d A (normalizedLineProfile d H) ∧
    x = (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 /
      weightedMoment μ d A (normalizedLineProfile d H)}

@[expose] noncomputable def comparisonK09 : ℝ :=
  sSup (insert 0 comparisonRatios09.{u,v,w})

theorem raw_mem_ratios09 (h : RawComparison μ e J d A H)
    (hp : 0 < weightedMoment μ d A (normalizedLineProfile d H)) :
    (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 /
      weightedMoment μ d A (normalizedLineProfile d H) ∈ comparisonRatios09.{u,v,w} :=
  ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    μ,inferInstance,inferInstance,inferInstance,V,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,e,J,d,A,H,h,hp,rfl⟩

theorem ratio_bound09 {x : ℝ} (hx : x ∈ comparisonRatios09.{u,v,w}) : x ≤ 24/5 := by
  rcases hx with ⟨F,f₁,f₂,f₃,f₄,f₅,M,m₁,m₂,m₃,m₄,m₅,m₆,μ,μ₁,g₁,g₂,V,v₁,v₂,v₃,
    mo,mc,mp,e,J,d,A,H,h,hp,rfl⟩
  exact (div_le_iff₀ hp).mpr (raw_gap09 μ h)

theorem comparisonK_bounds09 : 0 ≤ comparisonK09.{u,v,w} ∧
    comparisonK09.{u,v,w} ≤ 24/5 ∧ comparisonK09.{u,v,w} < 6 := by
  have hu : ∀ x ∈ insert (0:ℝ) comparisonRatios09.{u,v,w}, x ≤ 24/5 := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · norm_num
    exact ratio_bound09 h
  have hk : comparisonK09.{u,v,w} ≤ 24/5 :=
    csSup_le (Set.insert_nonempty _ _) hu
  exact ⟨le_csSup ⟨24/5,hu⟩ (Set.mem_insert _ _),hk,hk.trans_lt (by norm_num)⟩

theorem comparisonK_le_iff09 {k : ℝ} (hk : 0 ≤ k) :
    comparisonK09.{u,v,w} ≤ k ↔ ∀ x ∈ comparisonRatios09.{u,v,w}, x ≤ k := by
  constructor
  · intro h x hx
    have hb : BddAbove (insert (0:ℝ) comparisonRatios09.{u,v,w}) := by
      refine ⟨24/5,?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl|h'
      · norm_num
      exact ratio_bound09 h'
    exact (le_csSup hb (Set.mem_insert_of_mem _ hx)).trans h
  · intro h
    apply csSup_le (Set.insert_nonempty _ _)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx'
    · exact hk
    exact h x hx'

end CYDistortion
