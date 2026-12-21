module
public import Pending.ExactRay07
public import Pending.RealLineEvent07
import all TangentDeformation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed background criterion for the whole comparison class.
No direction, uniform limit, or parallel splitting is preselected. -/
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
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

/-- c is cosh of the log threshold minus one. All c > 0 are admissible.
The half-trace cutoff describes the two-sided event in complex dimension two. -/
@[expose] def nearAtSurface (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : Prop :=
  ∃ (d c : ℕ → ℝ) (A H : ℕ → LineForm V) (q : ℕ → C(M,ℝ)),
    (∀ j, ClosedComparison μ e J (d j) (A j) (H j) (q j)) ∧
    Tendsto d atTop (𝓝 0) ∧ (∀ j, 0 < c j) ∧
    Tendsto (fun j => c j * μ.real (lineEventAt e (A j) (stretchRoot (c j))) / d j)
      atTop (𝓝 1)

@[expose] noncomputable def weightedMoment (d : ℝ) (A : LineForm V) (q : C(M,ℝ)) : ℝ :=
  (1+d)*((∫ p, (A.t p-1)/d*(q p)^2 ∂μ)-1)

@[expose] def smallWeightedMoment (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℝ) (A H : LineForm V) (q : C(M,ℝ)),
    ClosedComparison μ e J d A H q ∧ weightedMoment μ d A q < ε

theorem nearAtSurface.has_constant {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} (hK : IsCompact (primitiveProfiles μ e J))
    (hnear : nearAtSurface μ e J) : (1 : C(M,ℝ)) ∈ primitiveProfiles μ e J := by
  obtain ⟨d,c,A,H,q,h,hd,hc,near⟩ := hnear
  simp_rw [fun j => ClosedComparison.event μ (h j) (hc j)] at near
  let K : Set (Unit × C(M,ℝ)) := Set.univ ×ˢ primitiveProfiles μ e J
  have hu : ∀ z ∈ K, (∀ p, 0 ≤ z.2 p) ∧ (∫ p, (z.2 p)^2 ∂μ) = 1 :=
    fun z hz => primitive_unit μ e J z.2 hz.2
  have ht : Tendsto (fun _ : ℕ => ()) atTop (𝓝 ()) := tendsto_const_nhds
  have hlim := limiting_constant (K := K) (isCompact_univ.prod hK) hu ht
    (a := fun j => (A j).t-1) (q := q) hd
    (fun j => Classical.choice (ClosedComparison.periods μ (h j)).1)
    (fun j => ⟨Set.mem_univ _,(ClosedComparison.periods μ (h j)).2⟩) c hc near
  exact hlim.2

theorem global_moment_bound {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)} (h : ClosedComparison μ e J d A H q) :
    (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 ≤
      27 * weightedMoment μ d A q := by
  obtain ⟨⟨p⟩,hq⟩ := ClosedComparison.periods μ h
  have hmem : (q : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨q,hq,rfl⟩
  have hb := p.global_gap hmem (primitive_unit μ e J).to_family
  unfold weightedMoment
  rw [← mul_assoc]
  exact hb

theorem smallWeightedMoment.has_constant {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} (hK : IsCompact (primitiveProfiles μ e J))
    (h : smallWeightedMoment μ e J) : (1 : C(M,ℝ)) ∈ primitiveProfiles μ e J := by
  obtain ⟨d,A,H,q,hpair,_⟩ := h 1 zero_lt_one
  have hq := (ClosedComparison.periods μ hpair).2
  let Q := cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J))
  have hm : (q : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨q,hq,rfl⟩
  have hle : Q ≤ 1 := (cutoff_family_bounds hm (primitive_unit μ e J).to_family).1
  have heq : Q = 1 := by
    refine le_antisymm hle ?_
    by_contra! hl
    have hp : 0 < 1-Q := sub_pos.mpr hl
    obtain ⟨b,B,L,f,hb,ht⟩ := h ((1-Q)^3/27) (by positivity)
    have hu : (1-Q)^3 ≤ 27 * weightedMoment μ b B f := global_moment_bound μ hb
    linarith only [hu,ht]
  obtain ⟨g,hg,hg₁⟩ :=
    (compact_profile_score_eq_one hK ⟨q,hq⟩ (primitive_unit μ e J)).mp heq
  have he : g = (1 : C(M,ℝ)) := ContinuousMap.ext fun x => hg₁ x
  rwa [he] at hg

theorem parallel_near_and_zero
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
    nearAtSurface μ e J ∧
    (∀ d : ℝ, 0 < d → ∃ A : LineForm V,
      ClosedComparison μ e J d A A 1 ∧ weightedMoment μ d A 1 = 0) := by
  have ray := fun d hd => parallel_ray μ D hD hg e he J heJ hJ hDJ ω homega dist (d := d) hd
  constructor
  · obtain ⟨d,_,hd,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    let A := fun j => rayForm P dist.rank dist.corank (d j)
    refine ⟨d,d,A,A,fun _ => 1,fun j => (ray _ (hd j)).1,hlim,hd,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards with j
    have hcmp : ClosedComparison μ e J (d j) (A j) (A j) 1 := (ray _ (hd j)).1
    rw [ClosedComparison.event μ hcmp (hd j)]
    exact (ray _ (hd j)).2.1.symm
  · intro d hd
    exact ⟨rayForm P dist.rank dist.corank d,(ray d hd).1,(ray d hd).2.2⟩

/-- Three equivalent tests at a fixed background. The comparison class
requires a closed constant-trace representative of the same periods. -/
theorem surface_equivalences
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (charts : closedLineCharts e J) (hK : IsCompact (primitiveProfiles μ e J)) :
    (nearAtSurface μ e J ↔ ∃ P, ParallelComplexDistribution 1 1 D e J P) ∧
    (smallWeightedMoment μ e J ↔ ∃ P, ParallelComplexDistribution 1 1 D e J P) ∧
    (smallWeightedMoment μ e J → ∀ d : ℝ, 0 < d → ∃ A : LineForm V,
      ClosedComparison μ e J d A A 1 ∧ weightedMoment μ d A 1 = 0) := by
  have back := constant_primitive_parallel μ D hD hg e he J heJ hJ hDJ ω homega charts
  have forth := fun P dist => parallel_near_and_zero μ D hD hg e he J heJ hJ hDJ
    ω homega (P := P) dist
  have attain (h : smallWeightedMoment μ e J) : ∀ d : ℝ, 0 < d → ∃ A : LineForm V,
      ClosedComparison μ e J d A A 1 ∧ weightedMoment μ d A 1 = 0 := by
    obtain ⟨P,hP⟩ := back (smallWeightedMoment.has_constant μ hK h)
    exact (forth P hP).2
  refine ⟨⟨fun h => back (nearAtSurface.has_constant μ hK h),?_⟩,
    ⟨fun h => back (smallWeightedMoment.has_constant μ hK h),?_⟩,attain⟩
  · rintro ⟨P,hP⟩
    exact (forth P hP).1
  · rintro ⟨P,hP⟩ ε hε
    obtain ⟨A,hA,heq⟩ := (forth P hP).2 1 zero_lt_one
    exact ⟨1,A,A,1,hA,heq.trans_lt hε⟩
end CYDistortion
