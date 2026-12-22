module
public import Pending.MovingSurface07
public import Pending.Normalize07
import all TangentDeformation
import Mathlib.Tactic.Choose

/-! Statement in terms of the observed metric alone. The defect is its
integrated half trace minus one. No primitive profile, normalized limit,
choice of eigenline of a limit, or independent defect sequence is supplied.
Admissibility still asks for a closed representative of constant half trace. -/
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


open Secant
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]

@[expose] noncomputable def meanDefect (A : LineForm V) : ℝ :=
  (∫ p, A.t p ∂μ) - 1

section Single
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]

theorem ClosedComparison.mean_defect {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}
    (h : ClosedComparison μ e J d A H q) : meanDefect μ A = d := by
  unfold meanDefect
  rw [h.common.1]
  simp_rw [h.traceRep]
  rw [integral_const,probReal_univ,one_smul,add_sub_cancel_left]

@[expose] def admissibleMetric (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) (A : LineForm V) : Prop :=
  ∃ H, RawComparison μ e J (meanDefect μ A) A H
end Single

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [FirstCountableTopology Y]
  (B : Y → RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x))
  (e : Y → ∀ p : M, TangentSpace 𝓘(ℝ,F) p ≃ₗ[ℝ] V p)
  (J : Y → (p : M) → TangentSpace 𝓘(ℝ,F) p →L[ℝ] TangentSpace 𝓘(ℝ,F) p)

@[expose] def approachable (y₀ : Y) : Prop :=
  ∃ (y : ℕ → Y) (A : ℕ → LineForm V) (c : ℕ → ℝ),
    Tendsto y atTop (𝓝 y₀) ∧ Tendsto (fun j => meanDefect μ (A j)) atTop (𝓝 0) ∧
    (∀ j, 0 < c j) ∧
    (∀ j, letI := B (y j)
          admissibleMetric μ (e (y j)) (J (y j)) (A j)) ∧
    Tendsto (fun j => letI := B (y j)
                      c j * μ.real (lineEventAt (e (y j)) (A j) (stretchRoot (c j))) /
                        meanDefect μ (A j)) atTop (𝓝 1)

theorem approachable_iff_movingNear (y₀ : Y)
    (hB : ∀ y, letI := B y; IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F TR) :
    approachable μ B e J y₀ ↔ movingNear μ B e J y₀ := by
  constructor
  · rintro ⟨y,A,c,hy,hd,hc,hA,ht⟩
    have hx (j : ℕ) : letI := B (y j)
                      ∃ H q, ClosedComparison μ (e (y j)) (J (y j))
                        (meanDefect μ (A j)) (A j) H q := by
      letI := B (y j)
      letI := hB (y j)
      obtain ⟨H,hH⟩ := hA j
      exact ⟨H,RawComparison.to_closed μ hH⟩
    choose H q h using hx
    exact ⟨y,fun j => meanDefect μ (A j),c,A,H,q,hy,hd,hc,h,ht⟩
  · rintro ⟨y,d,c,A,H,q,hy,hd,hc,hcomp,ht⟩
    have he : d = fun j => meanDefect μ (A j) := by
      funext j
      letI := B (y j)
      letI := hB (y j)
      exact (ClosedComparison.mean_defect μ (hcomp j)).symm
    subst d
    refine ⟨y,A,c,hy,hd,hc,?_,ht⟩
    intro j
    letI := B (y j)
    letI := hB (y j)
    exact ⟨H j, ClosedComparison.to_raw μ (hcomp j)⟩

/-- A moving comparison criterion over any parameter space admitting a
continuous finite-dimensional family of normalized primitive lengths. -/
theorem approachable_iff_parallel (y₀ : Y)
    (hB : ∀ y, letI := B y; IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F TR)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (length : C((Y × E) × M,ℝ))
    (hL : ∀ y f, (y,f) ∈ profileGraph μ B e J ↔
      ∃ v : E, ‖v‖ = 1 ∧ ∀ x, f x = length ((y,v),x)) :
    letI := B y₀
    letI := hB y₀
    ∀ (D : CovariantDerivative 𝓘(ℝ,F) F TR) (_ : D.torsion = 0)
      (_ : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
      (_ : ∀ p v w, inner ℝ v w = (inner ℂ (e y₀ p v) (e y₀ p w)).re)
      (_ : ∀ p v, e y₀ p (J y₀ p v) = Complex.I • e y₀ p v)
      (_ : TangentEndDifferentiable (J y₀))
      (_ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
        ∀ v, D (fun y => J y₀ y (U y)) p v = J y₀ p (D U p v))
      (ω : CartanForm 𝓘(ℝ,F) M) (_ : ∀ p v w, ω.value p v (J y₀ p w) = inner ℝ v w)
      (_ : closedLineCharts (e y₀) (J y₀)),
    approachable μ B e J y₀ ↔ ∃ P, ParallelComplexDistribution 1 1 D (e y₀) (J y₀) P := by
  letI := B y₀
  letI := hB y₀
  intro D hD hg he heJ hJ hDJ ω homega charts
  have hK := compactOver.of_sphere (G := profileGraph μ B e J) length hL
  exact (approachable_iff_movingNear μ B e J y₀ hB).trans
    (movingNear_iff_parallel μ B e J y₀ hB hK D hD hg he heJ hJ hDJ ω homega charts)

/-- Arbitrarily near saturation forces exact saturation on the *entire*
manifold at every positive defect in the limiting background. -/
theorem approachable_iff_every_defect (y₀ : Y)
    (hB : ∀ y, letI := B y; IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F TR)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (length : C((Y × E) × M,ℝ))
    (hL : ∀ y f, (y,f) ∈ profileGraph μ B e J ↔
      ∃ v : E, ‖v‖ = 1 ∧ ∀ x, f x = length ((y,v),x)) :
    letI := B y₀
    letI := hB y₀
    ∀ (D : CovariantDerivative 𝓘(ℝ,F) F TR) (_ : D.torsion = 0)
      (_ : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
      (_ : ∀ p v w, inner ℝ v w = (inner ℂ (e y₀ p v) (e y₀ p w)).re)
      (_ : ∀ p v, e y₀ p (J y₀ p v) = Complex.I • e y₀ p v)
      (_ : TangentEndDifferentiable (J y₀))
      (_ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
        ∀ v, D (fun y => J y₀ y (U y)) p v = J y₀ p (D U p v))
      (ω : CartanForm 𝓘(ℝ,F) M) (_ : ∀ p v w, ω.value p v (J y₀ p w) = inner ℝ v w)
      (_ : closedLineCharts (e y₀) (J y₀)),
    approachable μ B e J y₀ ↔ ∀ d : ℝ, 0 < d → ∃ A : LineForm V,
      admissibleMetric μ (e y₀) (J y₀) A ∧ meanDefect μ A = d ∧
      lineEventAt (e y₀) A (stretchRoot d) = Set.univ := by
  letI := B y₀
  letI := hB y₀
  intro D hD hg he heJ hJ hDJ ω homega charts
  constructor
  · intro hn d hd
    obtain ⟨P,hP⟩ := (approachable_iff_parallel μ B e J y₀ hB length hL
      D hD hg he heJ hJ hDJ ω homega charts).mp hn
    let A := rayForm P hP.rank hP.corank d
    have hc : ClosedComparison μ (e y₀) (J y₀) d A A 1 :=
      (parallel_ray μ D hD hg (e y₀) he (J y₀) heJ hJ hDJ ω homega hP hd).1
    have ha := ClosedComparison.mean_defect μ hc
    refine ⟨A,⟨A,?_⟩,ha,?_⟩
    · rw [ha]
      exact ClosedComparison.to_raw μ hc
    · rw [ClosedComparison.event μ hc hd]
      apply Set.eq_univ_of_forall
      intro p
      change d ≤ 1+d-1
      rw [add_sub_cancel_left]
  · intro hall
    obtain ⟨d,_,hd,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    choose A hadm hmean hevent using fun j => hall _ (hd j)
    have hm : (fun j => meanDefect μ (A j)) = d := funext hmean
    refine ⟨fun _ => y₀,A,d,tendsto_const_nhds,hm.symm ▸ hlim,hd,hadm,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards with j
    change (1:ℝ) = d j * μ.real (lineEventAt (e y₀) (A j) (stretchRoot (d j))) /
      meanDefect μ (A j)
    rw [hevent j,hmean j,probReal_univ,mul_one,div_self (hd j).ne']

end CYDistortion
