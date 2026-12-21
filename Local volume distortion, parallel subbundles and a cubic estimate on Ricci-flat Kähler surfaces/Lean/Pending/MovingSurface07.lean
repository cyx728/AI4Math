module
public import Pending.MainSurface07
public import Pending.ProfileGraph07
import all TangentDeformation

/-! Vary the Riemannian background as well as the comparison form.
The spectral profile is selected by the period comparison at each index.
Only the background at the limit needs a connection and adapted charts. -/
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
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [FirstCountableTopology Y]
  (B : Y → RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x))
  (e : Y → ∀ p : M, TangentSpace 𝓘(ℝ,F) p ≃ₗ[ℝ] V p)
  (J : Y → (p : M) → TangentSpace 𝓘(ℝ,F) p →L[ℝ] TangentSpace 𝓘(ℝ,F) p)

@[expose] def profileGraph : Set (Y × C(M,ℝ)) :=
  {z | letI := B z.1
       z.2 ∈ primitiveProfiles μ (e z.1) (J z.1)}

@[expose] def movingNear (y₀ : Y) : Prop :=
  ∃ (y : ℕ → Y) (d c : ℕ → ℝ) (A H : ℕ → LineForm V) (q : ℕ → C(M,ℝ)),
    Tendsto y atTop (𝓝 y₀) ∧ Tendsto d atTop (𝓝 0) ∧ (∀ j, 0 < c j) ∧
    (∀ j, letI := B (y j)
          ClosedComparison μ (e (y j)) (J (y j)) (d j) (A j) (H j) (q j)) ∧
    Tendsto (fun j => letI := B (y j)
                      c j * μ.real (lineEventAt (e (y j)) (A j) (stretchRoot (c j))) / d j)
      atTop (𝓝 1)

theorem movingNear.has_constant {y₀ : Y}
    (hB : ∀ y, letI := B y; IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F TR)
    (hgraph : compactOver (profileGraph μ B e J)) (hn : movingNear μ B e J y₀) :
    (y₀,(1 : C(M,ℝ))) ∈ profileGraph μ B e J := by
  obtain ⟨y,d,c,A,H,q,hy,hd,hc,hcomp,ht⟩ := hn
  have hu : ∀ z ∈ profileGraph μ B e J,
      (∀ p, 0 ≤ z.2 p) ∧ (∫ p, (z.2 p)^2 ∂μ) = 1 := by
    intro z hz
    letI := B z.1
    letI := hB z.1
    exact primitive_unit μ (e z.1) (J z.1) z.2 hz
  have hm (j : ℕ) : Nonempty (SurfacePeriods μ (d j) ((A j).t - 1) (q j)) ∧
      (y j,q j) ∈ profileGraph μ B e J := by
    letI := B (y j)
    letI := hB (y j)
    exact ClosedComparison.periods μ (hcomp j)
  have hK := hgraph _ hy.isCompact_insert_range
  suffices (y₀,(1 : C(M,ℝ))) ∈
      {z | z.1 ∈ insert y₀ (Set.range y) ∧ z ∈ profileGraph μ B e J} from this.2
  refine limiting_constant hK (fun z hz => hu z hz.2) hy (a := fun j => (A j).t - 1) (q := q) hd
    (fun j => Classical.choice (hm j).1)
    (fun j => ⟨Set.mem_insert_of_mem _ (Set.mem_range_self j), (hm j).2⟩) c hc ?_
  apply ht.congr'
  filter_upwards with j
  letI := B (y j)
  letI := hB (y j)
  change c j * μ.real (lineEventAt (e (y j)) (A j) (stretchRoot (c j))) / d j = _
  rw [ClosedComparison.event μ (hcomp j) (hc j)] <;> rfl

/-- The sequence in the reverse implication may keep its first metric fixed. -/
theorem movingNear_iff_parallel (y₀ : Y)
    (hB : ∀ y, letI := B y; IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F TR)
    (hgraph : compactOver (profileGraph μ B e J)) :
    letI := B y₀
    letI := hB y₀
    ∀
      (D : CovariantDerivative 𝓘(ℝ,F) F TR) (_ : D.torsion = 0)
      (_ : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
      (_ : ∀ p v w, inner ℝ v w = (inner ℂ (e y₀ p v) (e y₀ p w)).re)
      (_ : ∀ p v, e y₀ p (J y₀ p v) = Complex.I • e y₀ p v)
      (_ : TangentEndDifferentiable (J y₀))
      (_ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
        ∀ v, D (fun y => J y₀ y (U y)) p v = J y₀ p (D U p v))
      (ω : CartanForm 𝓘(ℝ,F) M) (_ : ∀ p v w, ω.value p v (J y₀ p w) = inner ℝ v w)
      (_ : closedLineCharts (e y₀) (J y₀)),
    movingNear μ B e J y₀ ↔ ∃ P, ParallelComplexDistribution 1 1 D (e y₀) (J y₀) P := by
  letI := B y₀
  letI := hB y₀
  intro D hD hg he heJ hJ hDJ ω homega charts
  constructor
  · intro hn
    exact constant_primitive_parallel μ D hD hg (e y₀) he (J y₀) heJ hJ hDJ ω homega
      charts (movingNear.has_constant μ B e J hB hgraph hn)
  · rintro ⟨P,hP⟩
    obtain ⟨d,c,A,H,q,hc,hd,hl,ht⟩ :=
      (parallel_near_and_zero μ D hD hg (e y₀) he (J y₀) heJ hJ hDJ ω homega hP).1
    exact ⟨fun _ => y₀,d,c,A,H,q,tendsto_const_nhds,hd,hl,hc,ht⟩

end CYDistortion
