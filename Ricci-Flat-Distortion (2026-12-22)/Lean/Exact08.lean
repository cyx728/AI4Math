module
public import Gap08
public import Pending.Approach07
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact vanishing tests the actual eigenline of the representative.
Compactness of the entire family of profiles is unnecessary for this test. -/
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


theorem RawComparison.gap_six {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} {d : ℝ} {A H : LineForm V}
    (h : RawComparison μ e J d A H) :
    (1-cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J)))^3 ≤
      6 * weightedMoment μ d A (normalizedLineProfile d H) :=
  global_moment_bound_six μ (RawComparison.normalize μ h)

theorem ClosedComparison.constant_of_zero {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}
    (h : ClosedComparison μ e J d A H q) (hz : weightedMoment μ d A q = 0) :
    q = (1 : C(M,ℝ)) := by
  obtain ⟨⟨p⟩,_⟩ := ClosedComparison.periods μ h
  have ht : (∫ x, triangular (q x) ∂μ) ≤ weightedMoment μ d A q := p.triangular_floor
  rw [hz] at ht
  have hc := continuous_triangular q
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hn : (fun _ : M => (0:ℝ)) ≤ᵐ[μ] (fun x => triangular (q x)) :=
    Eventually.of_forall (fun x => by change 0 ≤ triangular (q x); unfold triangular; positivity)
  have he := Measure.eq_of_ae_eq
    ((integral_eq_iff_of_ae_le (integrable_const _) hi hn).mp
      (le_antisymm (integral_mono_ae (integrable_const _) hi hn) (by rw [integral_zero]; exact ht)))
    continuous_const hc
  apply ContinuousMap.ext
  intro x
  have hr : (1-(q x)^2)^2/(1+(q x)^2) = 0 := (congrFun he x).symm
  have ha := (div_eq_zero_iff.mp hr).resolve_right (by positivity)
  have hh : 1-(q x)^2 = 0 := sq_eq_zero_iff.mp ha
  change q x = 1
  nlinarith [h.nonnegative x]

theorem zero_forces_representative_parallel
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
    {d : ℝ} {A H : LineForm V} (h : RawComparison μ e J d A H)
    (hz : weightedMoment μ d A (normalizedLineProfile d H) = 0) :
    ParallelComplexDistribution 1 1 D e J H.P := by
  have hc := RawComparison.normalize μ h
  have hq := ClosedComparison.constant_of_zero μ hc hz
  rw [hq] at hc
  let K := fun p => realPlane (e p) (H.P p)
  have hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) K :=
    fun x => hc.regularOffZero x (by simp)
  obtain ⟨hl,hk⟩ := charts H.P H.rank H.corank hK hc.primitiveClosed.2
  have hinv := fun p => realPlane_complex_invariant (e p) (H.P p) (J p) (heJ p)
  have hsq (p : M) (v : TR p) : J p (J p v) = -v := by
    apply (e p).injective
    rw [heJ,heJ,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  refine ⟨H.rank,H.corank,hinv,hK,?_⟩
  exact parallel_of_one_closed_rescaling D hD hg J hJ hsq ω homega K hK hinv
    hl hk (a := 1) (b := -1) (by norm_num) hc.primitiveClosed.2

theorem exact_moment_iff_parallel
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (charts : closedLineCharts e J) {d : ℝ} (hd : 0 < d) :
    (∃ A H : LineForm V, RawComparison μ e J d A H ∧
      weightedMoment μ d A (normalizedLineProfile d H) = 0) ↔
      ∃ P, ParallelComplexDistribution 1 1 D e J P := by
  constructor
  · rintro ⟨A,H,h,hz⟩
    exact ⟨H.P,zero_forces_representative_parallel μ D hD hg e he J heJ hJ hDJ ω homega charts h hz⟩
  · rintro ⟨P,hP⟩
    obtain ⟨A,hc,hz⟩ := (parallel_near_and_zero μ D hD hg e he J heJ hJ hDJ ω homega hP).2 d hd
    refine ⟨A,A,ClosedComparison.to_raw μ hc,?_⟩
    rw [← ClosedComparison.profile_eq μ hc]
    exact hz

end CYDistortion
