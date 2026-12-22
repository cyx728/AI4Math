module
public import K3Holonomy
public import Pending.GeometricRoute06
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all TangentDeformation

/-! The transport hypothesis is formulated entirely in terms of paths,
local extensions of their transported fields, and the covariant derivative.
No hypothesis asserts that transport preserves a candidate plane. -/
public section
open Bundle Filter Module
open scoped Topology Manifold Bundle
namespace CYDistortion.K3Holonomy
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 2000000

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ,F) 2 M]
  [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ,F) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun p : M => TangentSpace 𝓘(ℝ,F) p)]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))

/-- At each point of the unit interval the transported field agrees with
a section differentiable there and having zero covariant derivative in the
actual velocity of the curve. The agreement is one-sided at the endpoints. -/
@[expose] def ParallelAlong (D : CovariantDerivative 𝓘(ℝ,F) F TR)
    (γ : ℝ → M) (W : (t : ℝ) → TR (γ t)) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,F) γ t ∧
    ∃ U : (p : M) → TR p, VecDiff (T% U) (γ t) ∧
      (∀ᶠ s in 𝓝[Set.Icc (0:ℝ) 1] t, W s = U (γ s)) ∧
      D U (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) γ t (1:ℝ)) = 0

/-- Concatenation keeps track of both the base point and the transported
vector. Corners are allowed between segments. -/
inductive TransportChain (D : CovariantDerivative 𝓘(ℝ,F) F TR) :
    (p : M) → TR p → (q : M) → TR q → Prop where
  | segment (γ : ℝ → M) (W : (t : ℝ) → TR (γ t)) (h : ParallelAlong D γ W) :
      TransportChain D (γ 0) (W 0) (γ 1) (W 1)
  | append {p q r : M} {v : TR p} {w : TR q} {z : TR r}
      (h₁ : TransportChain D p v q w) (h₂ : TransportChain D q w r z) :
      TransportChain D p v r z

section Transport
variable (D : CovariantDerivative 𝓘(ℝ,F) F (TangentSpace 𝓘(ℝ,F) (M := M)))
  (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F)
    (V := TangentSpace 𝓘(ℝ,F) (M := M)) (by exact D))
  (K : (p : M) → Submodule ℝ (TangentSpace 𝓘(ℝ,F) p))
  [∀ p, (K p).HasOrthogonalProjection]
  (hK : DifferentiableProjector (I := 𝓘(ℝ,F)) (F := F) K)
  (hpar : PreservesSubbundle D K)

/-- Distance squared to the candidate plane in the true tangent metric. -/
@[expose] noncomputable def normalSq (p : M) (v : TR p) : ℝ :=
  ‖v - (K p).starProjection v‖^2

theorem normalSq_eq_zero (p : M) (v : TR p) : normalSq K p v = 0 ↔ v ∈ K p := by
  rw [normalSq,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm]
  exact (K p).starProjection_eq_self_iff

include hg hK hpar

private theorem normalSq_local_deriv (γ : ℝ → M) (U : (p : M) → TR p) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,F) γ t) (hU : VecDiff (T% U) (γ t))
    (hDU : D U (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) γ t (1:ℝ)) = 0) :
    HasDerivAt (fun s => normalSq K (γ s) (U (γ s))) 0 t := by
  let v : TR (γ t) := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) γ t (1:ℝ)
  let P := fun p => (K p).starProjection (U p)
  let R := U - P
  have hp : VecDiff (T% P) (γ t) := (hK (γ t)).clm_bundle_apply hU
  have hr : VecDiff (T% R) (γ t) := mdifferentiableAt_sub_section hU hp
  have hp₀ : D P (γ t) v = 0 := by
    have hp' := cov_project_section (I := 𝓘(ℝ,F)) (F := F) (V := TR)
      (by exact D) hg hK hpar hU v
    exact hp'.trans (by rw [show D U (γ t) v = 0 from hDU,map_zero])
  have hr₀ : D R (γ t) v = 0 := by
    have h := congrArg (fun A : TR (γ t) →L[ℝ] TR (γ t) => A v)
      (D.isCovariantDerivativeOn.add hp hr)
    change D (P + (U - P)) (γ t) v = D P (γ t) v + D R (γ t) v at h
    rw [add_sub_cancel,show D U (γ t) v = 0 from hDU,hp₀,zero_add] at h
    exact h.symm
  let φ : M → ℝ := fun p => inner ℝ (R p) (R p)
  have hd : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) φ (γ t) :=
    MDifferentiableAt.inner_bundle (E := TR) (F := F) (b := id)
      (IB := 𝓘(ℝ,F)) (IM := 𝓘(ℝ,F)) (v := R) (w := R) hr hr
  have hzero : mvfderiv 𝓘(ℝ,F) φ (γ t) v = 0 := by
    have hm := hg.mvfderiv_inner_eq (FiberBundle.extend F v) hr hr
    simp only [FiberBundle.extend_apply_self] at hm
    change mvfderiv 𝓘(ℝ,F) φ (γ t) v =
      inner ℝ (D R (γ t) v) (R (γ t)) + inner ℝ (R (γ t)) (D R (γ t) v) at hm
    rw [hr₀,inner_zero_left,inner_zero_right,zero_add] at hm
    exact hm
  have hchain : fderiv ℝ (φ ∘ γ) t 1 = 0 := by
    have hc := mfderiv_comp_apply t hd hγ (1:ℝ)
    rw [mfderiv_eq_fderiv] at hc
    exact hc.trans hzero
  have hd' : DifferentiableAt ℝ (φ ∘ γ) t :=
    mdifferentiableAt_iff_differentiableAt.mp (hd.comp t hγ)
  have hh := hd'.hasFDerivAt.hasDerivAt
  rw [hchain] at hh
  have heq : (φ ∘ γ) = (fun s => normalSq K (γ s) (U (γ s))) := by
    funext s
    exact real_inner_self_eq_norm_sq (R (γ s))
  rwa [heq] at hh

/-- The residual derivative vanishes along each segment, including the
one-sided derivatives at the endpoints. -/
theorem normalSq_derivWithin (γ : ℝ → M) (W : (t : ℝ) → TR (γ t))
    (h : ParallelAlong D γ W) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => normalSq K (γ s) (W s)) 0 (Set.Icc (0:ℝ) 1) t := by
  obtain ⟨hγ,U,hU,he,hDU⟩ := h t ht
  have hd := normalSq_local_deriv D hg K hK hpar γ U t hγ hU hDU
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [he] with s hs
  exact congrArg (normalSq K (γ s)) hs

theorem normalSq_segment (γ : ℝ → M) (W : (t : ℝ) → TR (γ t))
    (h : ParallelAlong D γ W) : normalSq K (γ 1) (W 1) = normalSq K (γ 0) (W 0) := by
  let f := fun s => normalSq K (γ s) (W s)
  have hd := normalSq_derivWithin D hg K hK hpar γ W h
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
    fun t ht => (hd t ht).continuousWithinAt
  obtain ⟨_,_,hm⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one hc
    (fun t ht => (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  rw [sub_zero,div_one] at hm
  exact sub_eq_zero.mp hm.symm

theorem transport_chain_mem {p q : M} {v : TR p} {w : TR q}
    (h : TransportChain D p v q w) (hv : v ∈ K p) : w ∈ K q := by
  induction h with
  | segment γ W h =>
      exact (normalSq_eq_zero K _ _).mp
        ((normalSq_segment D hg K hK hpar γ W h).trans ((normalSq_eq_zero K _ _).mpr hv))
  | append _ _ ih₁ ih₂ => exact ih₂ (ih₁ hv)

end Transport

variable {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, InnerProductSpace ℂ (V p)] [∀ p, FiniteDimensional ℂ (V p)]
attribute [local instance] real_plane_projectable

/-- For each initial vector, a chain transports that vector to the prescribed
image in the given complex frame. A single loop working for all vectors
would in particular meet this condition. -/
@[expose] def RealizesLoop (D : CovariantDerivative 𝓘(ℝ,F) F TR)
    (e : ∀ p, TR p ≃ₗ[ℝ] V p) (p : M) (frame : V p ≃ₗ[ℂ] C2)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ v : V p, TransportChain D p ((e p).symm v) p
    ((e p).symm (frame.symm (A.mulVec (frame v))))

/-- Two specific loop actions rule out a parallel complex line. No claim
about realization of those loops by any particular K3 metric is needed
for the transport-to-eigenvector argument. -/
theorem no_parallel_line_of_loops (D : CovariantDerivative 𝓘(ℝ,F) F TR)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p) (J : (p : M) → TR p →L[ℝ] TR p)
    (p : M) (frame : V p ≃ₗ[ℂ] C2)
    (hphase : RealizesLoop D e p frame phase) (hturn : RealizesLoop D e p frame turn) :
    ¬ ∃ P : ∀ q, Submodule ℂ (V q), ParallelComplexDistribution 1 1 D e J P := by
  rintro ⟨P,dist⟩
  let K := fun q => realPlane (e q) (P q)
  obtain ⟨v,hv,hspan⟩ := finrank_eq_one_iff'.mp (dist.rank p)
  have hv₀ : (v : V p) ≠ 0 := Subtype.coe_injective.ne hv
  have hv' : frame v.val ≠ 0 := by
    intro hz
    exact hv₀ (frame.injective (hz.trans (map_zero frame).symm))
  have hstart : (e p).symm v.val ∈ K p := by
    change e p ((e p).symm v.val) ∈ P p
    rw [LinearEquiv.apply_symm_apply]
    exact v.property
  have eigen (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : RealizesLoop D e p frame A) :
      ∃ a : ℂ, a • frame v.val = A.mulVec (frame v.val) := by
    have hw := transport_chain_mem D hg K dist.regular dist.preserves (hA v.val) hstart
    change e p ((e p).symm (frame.symm (A.mulVec (frame v.val)))) ∈ P p at hw
    rw [LinearEquiv.apply_symm_apply] at hw
    obtain ⟨a,ha⟩ := hspan ⟨_,hw⟩
    have he : a • v.val = frame.symm (A.mulVec (frame v.val)) := congrArg Subtype.val ha
    exact ⟨a,by rw [← map_smul,he,LinearEquiv.apply_symm_apply]⟩
  obtain ⟨a,ha⟩ := eigen phase hphase
  obtain ⟨b,hb⟩ := eigen turn hturn
  exact no_common_eigenvector _ hv' a b ha hb

end CYDistortion.K3Holonomy
