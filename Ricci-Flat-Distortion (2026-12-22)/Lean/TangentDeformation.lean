module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import ParallelForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

section ParallelMetric

open Bundle NormedSpace
open scoped Manifold ContDiff

namespace CYDistortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

/-- The covariant derivative of a differentiable section valued in K remains
in K at every point and in every tangent direction. -/
def PreservesSubbundle (cov : CovariantDerivative I F V) (K : ∀ x, Submodule ℝ (V x)) : Prop :=
  ∀ (σ : ∀ x, V x) (x : M) (ξ : TangentSpace I x), MDiffAt (T% σ) x →
    (∀ y, σ y ∈ K y) → cov σ x ξ ∈ K x

variable (K : ∀ x, Submodule ℝ (V x)) [∀ x, (K x).HasOrthogonalProjection]

/-- Ordinary differentiability of the field of orthogonal projectors in the
endomorphism bundle; this is a regularity condition on the subbundle. -/
def DifferentiableProjector : Prop :=
  MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] F))
    (fun x : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => V y →L[ℝ] V y) x (K x).starProjection)

variable {K} (cov : CovariantDerivative I F V)

omit [IsManifold I 1 M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V] in
private theorem diff_project_section (hK : DifferentiableProjector (I := I) (F := F) K)
    {σ : ∀ x, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (fun y => (K y).starProjection (σ y))) x :=
  (hK x).clm_bundle_apply hσ

/-- A metric connection preserving a differentiable subbundle preserves its
orthogonal complement. The test section is obtained by projecting an actual
local extension of an arbitrary vector in the subbundle. -/
theorem preserves_orthogonal (hcov : cov.IsMetricCompatible)
    (hK : DifferentiableProjector (I := I) (F := F) K) (hpres : PreservesSubbundle cov K) :
    PreservesSubbundle cov (fun y => (K y)ᗮ) := by
  intro τ x ξ hτ hval
  apply ((K x).mem_orthogonal _).mpr
  intro w hw
  let σ := fun y => (K y).starProjection ((FiberBundle.extend F w) y)
  have hσ : MDiffAt (T% σ) x := diff_project_section hK (FiberBundle.mdifferentiableAt_extend I F w)
  have hσK (y : M) : σ y ∈ K y := (K y).starProjection_apply_mem _
  have hσx : σ x = w := by simp [σ, (K x).starProjection_eq_self_iff.mpr hw]
  have hzero : (fun y => inner ℝ (σ y) (τ y)) = fun _ => 0 :=
    funext (fun y => ((K y).mem_orthogonal _).mp (hval y) _ (hσK y))
  have hprod := hcov.mvfderiv_inner_eq (FiberBundle.extend E ξ) hσ hτ
  simp only [FiberBundle.extend_apply_self] at hprod
  rw [hzero, mvfderiv_const, zero_apply,
    ((K x).mem_orthogonal _).mp (hval x) _ (hpres σ x ξ hσ hσK), zero_add, hσx] at hprod
  exact hprod.symm

/-- The orthogonal projector commutes with covariant differentiation of
every differentiable section in every tangent direction. -/
theorem cov_project_section (hcov : cov.IsMetricCompatible)
    (hK : DifferentiableProjector (I := I) (F := F) K) (hpres : PreservesSubbundle cov K)
    {σ : ∀ x, V x} {x : M} (hσ : MDiffAt (T% σ) x) (ξ : TangentSpace I x) :
    cov (fun y => (K y).starProjection (σ y)) x ξ = (K x).starProjection (cov σ x ξ) := by
  let p := fun y => (K y).starProjection (σ y)
  have hp : MDiffAt (T% p) x := diff_project_section hK hσ
  have hq : MDiffAt (T% (σ-p)) x := mdifferentiableAt_sub_section hσ hp
  have h₁ := hpres p x ξ hp (fun y => (K y).starProjection_apply_mem _)
  have h₂ := preserves_orthogonal cov hcov hK hpres (σ-p) x ξ hq
    (fun y => (K y).sub_starProjection_mem_orthogonal _)
  have hsum := congrArg (fun L : TangentSpace I x →L[ℝ] V x => L ξ)
    (cov.isCovariantDerivativeOn.add hp hq)
  rw [add_sub_cancel p σ] at hsum
  change cov σ x ξ = cov p x ξ + cov (σ-p) x ξ at hsum
  apply Eq.symm
  apply (K x).eq_starProjection_of_mem_orthogonal h₁
  rw [hsum, add_sub_cancel_left]
  exact h₂

variable (K)

/-- Multiplication by α on the subbundle and β on its orthogonal complement. -/
@[expose] noncomputable def blockScale (α β : ℝ) (x : M) (u : V x) : V x :=
  α • (K x).starProjection u + β • (u - (K x).starProjection u)

/-- The scaled bilinear form, evaluated on two vectors at the same point. -/
@[expose] noncomputable def blockMetric (α β : ℝ) (x : M) (u w : V x) : ℝ :=
  inner ℝ (blockScale K α β x u) w

omit [TopologicalSpace M] in
/-- Orthogonality eliminates the cross terms in the new metric. -/
theorem blockMetric_orthogonal_sum (α β : ℝ) (x : M) (u w : V x) :
    blockMetric K α β x u w =
      α * inner ℝ ((K x).starProjection u) ((K x).starProjection w) +
      β * inner ℝ (u - (K x).starProjection u) (w - (K x).starProjection w) := by
  have h₁ := ((K x).mem_orthogonal _).mp ((K x).sub_starProjection_mem_orthogonal w)
    _ ((K x).starProjection_apply_mem u)
  have h₂ := (K x).starProjection_inner_eq_zero u _ ((K x).starProjection_apply_mem w)
  rw [inner_sub_right] at h₁
  unfold blockMetric blockScale
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, h₂, sub_zero,
    sub_eq_zero.mp h₁]

omit [TopologicalSpace M] in
theorem blockMetric_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : M) {u : V x} (hu : u ≠ 0) : 0 < blockMetric K α β x u u := by
  rw [blockMetric_orthogonal_sum]
  by_cases hp : (K x).starProjection u = 0
  · rw [hp, sub_zero, inner_zero_left, mul_zero, zero_add]
    exact mul_pos hβ (real_inner_self_pos.mpr hu)
  · exact add_pos_of_pos_of_nonneg (mul_pos hα (real_inner_self_pos.mpr hp))
      (mul_nonneg hβ.le real_inner_self_nonneg)

omit [TopologicalSpace M] in
theorem blockMetric_symmetric (α β : ℝ) (x : M) (u w : V x) :
    blockMetric K α β x u w = blockMetric K α β x w u := by
  rw [blockMetric_orthogonal_sum, blockMetric_orthogonal_sum]
  congr 2 <;> apply real_inner_comm

variable {K}

/-- The full metric product rule for the scaled metric and the same covariant
derivative. Both sections only need differentiability at the point in question. -/
theorem blockMetric_covariant_product_rule (hcov : cov.IsMetricCompatible)
    (hK : DifferentiableProjector (I := I) (F := F) K) (hpres : PreservesSubbundle cov K)
    (α β : ℝ) {σ τ : ∀ x, V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (hτ : MDiffAt (T% τ) x) (ξ : TangentSpace I x) :
    d% (fun y => blockMetric K α β y (σ y) (τ y)) x ξ =
      blockMetric K α β x (cov σ x ξ) (τ x) + blockMetric K α β x (σ x) (cov τ x ξ) := by
  let p := fun y => (K y).starProjection (σ y)
  let q := σ - p
  have hp : MDiffAt (T% p) x := diff_project_section hK hσ
  have hq : MDiffAt (T% q) x := mdifferentiableAt_sub_section hσ hp
  have hpa : MDiffAt (T% (α • p)) x := hp.smul_const_section
  have hqb : MDiffAt (T% (β • q)) x := hq.smul_const_section
  have hsum : MDiffAt (T% (α • p + β • q)) x := mdifferentiableAt_add_section hpa hqb
  have hD := congrArg (fun L : TangentSpace I x →L[ℝ] V x => L ξ)
    (cov.isCovariantDerivativeOn.add hpa hqb)
  rw [cov.isCovariantDerivativeOn.smul_const α hp, cov.isCovariantDerivativeOn.smul_const β hq] at hD
  have hsplit : p+q = σ := by dsimp [q]; abel
  have hparts := congrArg (fun L : TangentSpace I x →L[ℝ] V x => L ξ)
    (cov.isCovariantDerivativeOn.add hp hq)
  rw [hsplit] at hparts
  change cov σ x ξ = cov p x ξ + cov q x ξ at hparts
  have hc₁ : cov p x ξ = (K x).starProjection (cov σ x ξ) :=
    cov_project_section cov hcov hK hpres hσ ξ
  have hc₂ : cov q x ξ = cov σ x ξ - (K x).starProjection (cov σ x ξ) := by
    rw [← hc₁, hparts]
    abel
  change cov (α • p + β • q) x ξ = α • cov p x ξ + β • cov q x ξ at hD
  rw [hc₁, hc₂] at hD
  have hpair := hcov.mvfderiv_inner_eq (FiberBundle.extend E ξ) hsum hτ
  simp only [FiberBundle.extend_apply_self] at hpair
  change d% (fun y => inner ℝ ((α • p + β • q) y) (τ y)) x ξ = _ 
  rw [hpair, hD]
  rfl

variable (K)

/-- The scaled metric as a genuine continuous bilinear map on each fiber. -/
@[expose] noncomputable def blockMetricCLM (α β : ℝ) (x : M) : V x →L[ℝ] V x →L[ℝ] ℝ :=
  (innerSL ℝ).comp (α • (K x).starProjection +
    β • (ContinuousLinearMap.id ℝ (V x) - (K x).starProjection))

omit [TopologicalSpace M] in
@[simp] theorem blockMetricCLM_apply (α β : ℝ) (x : M) (u w : V x) :
    blockMetricCLM K α β x u w = blockMetric K α β x u w := rfl

omit [TopologicalSpace M] in
/-- Uniform fiberwise coercivity gives the same topology for the scaled metric. -/
theorem blockMetric_coercive (α β : ℝ) (x : M) (u : V x) :
    min α β * ‖u‖^2 ≤ blockMetric K α β x u u := by
  have hid : blockMetric K 1 1 x u u = ‖u‖^2 := by
    simp only [blockMetric, blockScale, one_smul, add_sub_cancel, real_inner_self_eq_norm_sq]
  have hp : inner ℝ ((K x).starProjection u) ((K x).starProjection u) +
      inner ℝ (u-(K x).starProjection u) (u-(K x).starProjection u) = ‖u‖^2 := by
    simpa only [blockMetric_orthogonal_sum, one_mul] using hid
  rw [← hp, mul_add, blockMetric_orthogonal_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) real_inner_self_nonneg)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) real_inner_self_nonneg)

/-- The scaled positive metric on the existing vector bundle, with compatibility
with the original fiber topology verified through the explicit coercivity bound. -/
noncomputable def blockRiemannianMetric (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Bundle.RiemannianMetric V where
  inner := blockMetricCLM K α β
  symm := blockMetric_symmetric K α β
  pos := fun x _ hu => blockMetric_pos K hα hβ x hu
  continuousAt x := ((blockMetricCLM K α β x).continuous.clm_apply continuous_id).continuousAt
  isVonNBounded x := by
    let m := min α β
    have hm : 0 < m := lt_min hα hβ
    apply Bornology.IsVonNBounded.subset _
      (NormedSpace.isVonNBounded_ball ℝ (V x) (Real.sqrt (1/m)))
    intro u hu
    change blockMetric K α β x u u < 1 at hu
    rw [Metric.mem_ball, dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (div_nonneg zero_le_one hm.le)]
    apply (lt_div_iff₀ hm).mpr
    simpa only [m, mul_comm (‖u‖^2)] using (blockMetric_coercive K α β x u).trans_lt hu

omit [IsManifold I 1 M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- The metric evaluated on smooth sections is smooth whenever the original
metric and the field of orthogonal projectors are smooth. -/
theorem blockMetric_smooth_sections [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [IsContMDiffRiemannianBundle I ∞ F V] (α β : ℝ)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => V y →L[ℝ] V y) x (K x).starProjection))
    (σ τ : ∀ x, V x) (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    CMDiff ∞ (fun x => blockMetric K α β x (σ x) (τ x)) := by
  let p := fun y => (K y).starProjection (σ y)
  have hp : CMDiff ∞ (T% p) := hP.clm_bundle_apply hσ
  have ha : CMDiff ∞ (T% (α • p)) := hp.const_smul_section
  have hb : CMDiff ∞ (T% (β • (σ-p))) := (hσ.sub_section hp).const_smul_section
  exact (ha.add_section hb).inner_bundle hτ

/-- The scaled metric tensor is smooth as a section of the bundle of continuous
bilinear forms. In a local trivialization it is the composition of the original
metric tensor with αP + β(1-P). -/
theorem blockMetricCLM_smooth [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [hmetric : IsContMDiffRiemannianBundle I ∞ F V] (α β : ℝ)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => V y →L[ℝ] V y) x (K x).starProjection)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (blockMetricCLM K α β x)) := by
  obtain ⟨g, hg, hgval⟩ := hmetric.exists_contMDiff
  have hg' (y : M) : (innerSL ℝ : V y →L[ℝ] V y →L[ℝ] ℝ) = g y := by
    ext u w
    exact hgval y u w
  intro x
  let p := fun y => ContinuousLinearMap.inCoordinates F V F V x y x y (K y).starProjection
  have hp : CMDiffAt ∞ p x := ((contMDiffAt_hom_bundle _).mp (hP x)).2
  have ha : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M => α) x := contMDiffAt_const
  have hb : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun _ : M => β) x := contMDiffAt_const
  have hid : CMDiffAt ∞ (fun _ : M => ContinuousLinearMap.id ℝ F) x := contMDiffAt_const
  have hc : CMDiffAt ∞ (fun y => α • p y + β • (ContinuousLinearMap.id ℝ F - p y)) x :=
    (ha.smul hp).add (hb.smul (hid.sub hp))
  have hcoord := ((contMDiffAt_hom_bundle _).mp (hg x)).2.clm_comp hc
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, hcoord.congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  apply ContinuousLinearMap.ext
  intro u
  simp only [blockMetricCLM, hg', p, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_add, map_sub, map_smul,
    Trivialization.symmL_continuousLinearMapAt _ hy]

/-- A genuine smooth Riemannian metric in mathlib's bundled formulation. -/
noncomputable def smoothBlockRiemannianMetric [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [IsContMDiffRiemannianBundle I ∞ F V] (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x : M => TotalSpace.mk' (F →L[ℝ] F) (E := fun y => V y →L[ℝ] V y) x (K x).starProjection)) :
    Bundle.ContMDiffRiemannianMetric I ∞ F V where
  inner := blockMetricCLM K α β
  symm := blockMetric_symmetric K α β
  pos := fun x _ hu => blockMetric_pos K hα hβ x hu
  isVonNBounded := (blockRiemannianMetric K α β hα hβ).isVonNBounded
  contMDiff := blockMetricCLM_smooth K α β hP

end CYDistortion

end ParallelMetric

section SplitKahlerForm

open Bundle NormedSpace
open scoped Manifold ContDiff Bundle
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000
namespace CYDistortion

/-- A skew endomorphism preserving a real subspace also respects its
orthogonal splitting. This applies to the complex structure of a Hermitian space. -/
theorem starProjection_commutes_of_skew_preserving
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : Submodule ℝ F) [P.HasOrthogonalProjection] (J : F →L[ℝ] F)
    (hs : ∀ v w, inner ℝ (J v) w = -inner ℝ (J w) v)
    (hP : ∀ v ∈ P, J v ∈ P) (v : F) :
    P.starProjection (J v) = J (P.starProjection v) := by
  apply P.eq_starProjection_of_mem_orthogonal (hP _ (P.starProjection_apply_mem v))
  rw [← map_sub]
  apply (P.mem_orthogonal _).mpr
  intro w hw
  rw [real_inner_comm, hs, (P.mem_orthogonal _).mp (P.sub_starProjection_mem_orthogonal v)
    _ (hP w hw), neg_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [FiniteDimensional ℝ E] [CompleteSpace E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

local notation "TM" => TangentSpace I (M := M)

/-- On an actual tangent bundle, independent constant scaling along a parallel
complex distribution and its orthogonal complement gives a closed fundamental form.
The input on the distribution is preservation of its sections, and J is the
parallel skew endomorphism of the background metric. -/
theorem cartanThree_block_fundamental_zero
    (D : CovariantDerivative I E TM) (hT : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := I) (F := E) (V := TM) (by exact D))
    (K : (p : M) → Submodule ℝ (TM p)) [∀ p, (K p).HasOrthogonalProjection]
    (hK : DifferentiableProjector (I := I) (F := E) K) (hDK : PreservesSubbundle D K)
    (J : (p : M) → TM p →L[ℝ] TM p)
    (hs : ∀ (p : M) (v w : TM p), inner ℝ (J p v) w = -inner ℝ (J p w) v)
    (hinv : ∀ p v, v ∈ K p → J p v ∈ K p)
    (hJ : ∀ (U : ((y : M) → TM y)) (p : M), MDiffAt (T% U) p →
      MDiffAt (T% (fun y => J y (U y))) p ∧
        ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (a b : ℝ) (X Y Z : ((y : M) → TM y)) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    cartanThree (I := I) (fun p v w => blockMetric K a b p (J p v) w) X Y Z x = 0 := by
  let S := fun p => a • (K p).starProjection + b •
    (ContinuousLinearMap.id ℝ (TM p) - (K p).starProjection)
  let form := fun p => (innerSL ℝ (E := TM p)).comp ((S p).comp (J p))
  refine cartanThree_zero_of_parallel D hT form ?_ ?_ X Y Z x hX hY hZ
  · intro p v w
    change blockMetric K a b p (J p v) w = -blockMetric K a b p (J p w) v
    have hcomm (z : TM p) : (K p).starProjection (J p z) = J p ((K p).starProjection z) :=
      starProjection_commutes_of_skew_preserving (K p) (J p) (hs p) (hinv p) z
    rw [blockMetric_orthogonal_sum, blockMetric_orthogonal_sum, hcomm v, hcomm w,
      ← map_sub, ← map_sub, hs p ((K p).starProjection v) ((K p).starProjection w),
      hs p (v - (K p).starProjection v) (w - (K p).starProjection w)]
    ring
  · intro U V p hU hV v
    obtain ⟨hJU, hDJ⟩ := hJ U p hU
    have h := blockMetric_covariant_product_rule (I := I) (F := E) (V := TM)
      (by exact D) hg hK hDK a b hJU hV v
    rw [hDJ] at h
    exact h

end CYDistortion

end SplitKahlerForm
