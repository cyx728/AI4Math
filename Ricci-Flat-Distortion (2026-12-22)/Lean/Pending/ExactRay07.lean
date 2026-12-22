module
public import Pending.ClosedPair07
public import Pending.SecantRigidity07
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parallelism gives a genuine ray of closed positive determinant-one
forms, with a representative, every period test and every threshold
computed on the same real tangent bundle. -/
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

theorem parallel_closed_blocks
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    {P : ∀ p, Submodule ℂ (V p)} (dist : ParallelComplexDistribution 1 1 D e J P)
    (a b : ℝ) :
    closedOnSections (fun p v w =>
      blockMetric (fun x => realPlane (e x) (P x)) a b p (J p v) w) := by
  let K := fun p => realPlane (e p) (P p)
  have hskew (p : M) (v w : TR p) : inner ℝ (J p v) w = -inner ℝ (J p w) v := by
    rw [← homega,← homega,ω.skew p (J p v) (J p w)]
  constructor
  · intro Y Z x hY hZ
    let U := fun p => J p (Y p)
    let W := fun p => (K p).starProjection (U p)
    have hU : VecDiff (T% U) x := (hJ x).clm_bundle_apply hY
    have hW : VecDiff (T% W) x := (dist.regular x).clm_bundle_apply hU
    have ha : VecDiff (T% (a • W)) x := hW.smul_const_section
    have hsub : VecDiff (T% (U-W)) x := mdifferentiableAt_sub_section hU hW
    have hb : VecDiff (T% (b • (U-W))) x := hsub.smul_const_section
    have hadd : VecDiff (T% (a • W + b • (U-W))) x :=
      mdifferentiableAt_add_section ha hb
    exact MDifferentiableAt.inner_bundle (E := TR) (F := F) (b := id)
      (IB := 𝓘(ℝ,F)) (IM := 𝓘(ℝ,F)) (v := a • W + b • (U-W)) (w := Z) hadd hZ
  · intro X Y Z x hX hY hZ
    exact cartanThree_block_fundamental_zero (I := 𝓘(ℝ,F)) D hD hg _ dist.regular
      dist.preserves J hskew dist.invariant
      (fun U p h => ⟨(hJ p).clm_bundle_apply h,hDJ U p h⟩) a b X Y Z x hX hY hZ

@[expose] noncomputable def rayForm (P : ∀ p, Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = 1) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = 1)
    (d : ℝ) : LineForm V :=
  ⟨P,hP,hQ,ContinuousMap.const M (1+d),ContinuousMap.const M (Real.sqrt ((1+d)^2-1))⟩

theorem parallel_ray
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    {P : ∀ p, Submodule ℂ (V p)} (dist : ParallelComplexDistribution 1 1 D e J P)
    {d : ℝ} (hd : 0 < d) :
    let A := rayForm P dist.rank dist.corank d
    ClosedComparison μ e J d A A 1 ∧
    d * μ.real {p | d ≤ A.t p-1} / d = 1 ∧
    (1+d)*((∫ p, (A.t p-1)/d * ((1 : C(M,ℝ)) p)^2 ∂μ)-1) = 0 := by
  let N := Real.sqrt ((1+d)^2-1)
  let A := rayForm P dist.rank dist.corank d
  have hn : 0 ≤ (1+d)^2-1 := by nlinarith
  have ht (p : M) : A.t p = 1+d := rfl
  have hz (p : M) : A.z p = N := rfl
  have hdet (p : M) : (A.t p)^2-(A.z p)^2 = 1 := by
    rw [ht,hz,show N^2 = (1+d)^2-1 from Real.sq_sqrt hn]
    ring
  have hcl := parallel_closed_blocks D hD hg e he J heJ hJ hDJ ω homega dist
  have hclose : closedOnSections (lineFundamental e J A) :=
    hcl (1+d+N) (1+d-N)
  have hpolar : polar A A = (fun _ => 1) :=
    funext fun p => (polar_self A p).trans (hdet p)
  have hf (p : M) : A.t p-1=d := by rw [ht]; ring
  change ClosedComparison μ e J d A A 1 ∧ d * μ.real {p | d ≤ A.t p-1} / d = 1 ∧
    (1+d)*((∫ p, (A.t p-1)/d * ((1 : C(M,ℝ)) p)^2 ∂μ)-1) = 0
  refine ⟨⟨fun p => by rw [ht]; positivity,fun p => by rw [hz]; exact Real.sqrt_nonneg _,hdet,
    ⟨Classical.arbitrary M,by rw [ht]; linarith⟩,hclose,hclose,
    ⟨rfl,fun _ _ => rfl⟩,by rw [hpolar]; exact continuous_const,ht,?_,
    fun _ => zero_le_one,fun x _ => dist.regular x,hcl 1 (-1)⟩,?_,?_⟩
  · intro p
    change N = N * 1
    rw [mul_one]
  · have hu : {p | d ≤ A.t p-1} = Set.univ :=
      Set.eq_univ_of_forall fun p => (hf p).symm.le
    rw [hu,probReal_univ,mul_one,div_self hd.ne']
  · simp [hf,hd.ne',integral_const,probReal_univ]

end CYDistortion
