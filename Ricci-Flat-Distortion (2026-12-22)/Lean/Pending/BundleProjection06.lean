module

public import Eigenbundle
public import MetricIdentification
public import Pending.SpectralLeaf
import all TangentDeformation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Draft, not compiled. The real operator T is a differentiable section of
End(TM). Its complex Hermitian matrix S is expressed in possibly unrelated
fibre identifications e. No eigenvectors or derivatives of e are used. -/

public section
open Bundle Filter MeasureTheory
open scoped Topology Manifold Bundle
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2600000

section Fibre
variable {R V : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A real model of a complex subspace automatically admits orthogonal projection. -/
theorem real_plane_projectable (e : R ≃ₗ[ℝ] V) (P : Submodule ℂ V) :
    (realPlane e P).HasOrthogonalProjection := by
  letI : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  letI : FiniteDimensional ℝ R := FiniteDimensional.of_injective e.toLinearMap e.injective
  infer_instance

attribute [local instance] real_plane_projectable

/-- Realification preserves the actual fibre, doubling its dimension. -/
theorem real_plane_finrank (e : R ≃ₗ[ℝ] V) (P : Submodule ℂ V) :
    Module.finrank ℝ (realPlane e P) = 2 * Module.finrank ℂ P := by
  let L : ↥(realPlane e P) ≃ₗ[ℝ] ↥P :=
    { toFun := fun v => ⟨e v.val, v.property⟩
      invFun := fun w => ⟨e.symm w.val, by
        change e (e.symm w.val) ∈ P
        rw [e.apply_symm_apply]
        exact w.property⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.val)
      map_add' := fun v w => Subtype.ext (map_add e v.val w.val)
      map_smul' := fun c v => Subtype.ext (map_smul e c v.val) }
  exact L.finrank_eq.trans (finrank_real_of_complex P)

theorem real_plane_orthogonal (e : R ≃ₗ[ℝ] V)
    (he : ∀ v w, inner ℝ v w = (inner ℂ (e v) (e w)).re)
    (P : Submodule ℂ V) : (realPlane e P)ᗮ = realPlane e Pᗮ := by
  ext v
  change v ∈ (realPlane e P)ᗮ ↔ e v ∈ Pᗮ
  rw [← (realPlane e P).starProjection_apply_eq_zero_iff,
    ← P.starProjection_apply_eq_zero_iff, ← identify_plane_projection e he P v]
  constructor
  · intro h
    rw [h,map_zero]
  · intro h
    exact e.injective (h.trans (map_zero e).symm)

theorem real_symmetric_of_complex (e : R ≃ₗ[ℝ] V)
    (he : ∀ v w, inner ℝ v w = (inner ℂ (e v) (e w)).re)
    (T : R →L[ℝ] R) (S : Module.End ℂ V) (hS : S.IsSymmetric)
    (hTS : ∀ v, e (T v) = S (e v)) (v w : R) :
    inner ℝ (T v) w = inner ℝ v (T w) := by
  rw [he,he,hTS,hTS,hS (e v) (e w)]

/-- The complex root polynomial computed in an arbitrary fibre identification
agrees with an affine real polynomial in the actual tangent operator. -/
theorem root_real_formula (e : R ≃ₗ[ℝ] V) (T : R →L[ℝ] R) (S : Module.End ℂ V)
    (hTS : ∀ v, e (T v) = S (e v)) (r u : ℝ) (v : R) :
    rootProjector S r u (e v) = e ((r-u)⁻¹ • (T v - u • v)) := by
  simp only [rootProjector,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    ← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.coe_smul,map_smul,map_sub,hTS]

/-- From the range identity already supplied by near_ratio_rank_projector,
derive the *orthogonal* projector and both real eigenspaces. -/
theorem root_tangent_fibre (e : R ≃ₗ[ℝ] V)
    (he : ∀ v w, inner ℝ v w = (inner ℂ (e v) (e w)).re)
    (T : R →L[ℝ] R) (S : Module.End ℂ V) (hS : S.IsSymmetric)
    (hTS : ∀ v, e (T v) = S (e v)) {r u : ℝ} (hru : r ≠ u)
    (hrange : LinearMap.range (rootProjector S r u) = Module.End.eigenspace S (r : ℂ)) :
    let K := realPlane e (LinearMap.range (rootProjector S r u))
    (∀ v, K.starProjection v = (r-u)⁻¹ • (T v - u • v)) ∧
    (∀ v, v ∈ K ↔ T v = r • v) ∧
    (∀ v, v ∈ Kᗮ ↔ T v = u • v) := by
  let K := realPlane e (LinearMap.range (rootProjector S r u))
  let P := fun v => (r-u)⁻¹ • (T v - u • v)
  have hd := sub_ne_zero.mpr hru
  have hm (v : R) : v ∈ K ↔ T v = r • v := by
    change e v ∈ LinearMap.range (rootProjector S r u) ↔ _
    rw [hrange,Module.End.mem_eigenspace_iff,← hTS,Complex.coe_smul,
      ← map_smul,e.injective.eq_iff]
  have hp (v : R) : P v ∈ K := by
    change e (P v) ∈ LinearMap.range (rootProjector S r u)
    exact ⟨e v,root_real_formula e T S hTS r u v⟩
  have hsym := real_symmetric_of_complex e he T S hS hTS
  have hproj (v : R) : K.starProjection v = P v := by
    apply K.eq_starProjection_of_mem_orthogonal (hp v)
    apply (K.mem_orthogonal _).mpr
    intro w hw
    have hpair : inner ℝ w (P v) = inner ℝ w v := by
      dsimp only [P]
      rw [real_inner_smul_right,inner_sub_right,← hsym,(hm w).mp hw,
        real_inner_smul_left,real_inner_smul_right,← sub_mul,← mul_assoc,
        inv_mul_cancel₀ hd,one_mul]
    rw [inner_sub_right,hpair,sub_self]
  refine ⟨hproj,hm,?_⟩
  intro v
  change v ∈ Kᗮ ↔ _
  rw [← K.starProjection_apply_eq_zero_iff,hproj]
  change (r-u)⁻¹ • (T v - u • v) = 0 ↔ _
  rw [smul_eq_zero_iff_right (inv_ne_zero hd),sub_eq_zero]

end Fibre

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M => TangentSpace I p)]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

local notation "TM" => TangentSpace I (M := M)

/-- Regularity is imposed on the original operator, before any spectral choice. -/
@[expose] def TangentEndDifferentiable (T : (p : M) → TM p →L[ℝ] TM p) : Prop :=
  MDifferentiable I (I.prod 𝓘(ℝ, E →L[ℝ] E))
    (fun p : M => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun q => TM q →L[ℝ] TM q) p (T p))

/-- Local expression in the endomorphism bundle. In a common trivialization
the identity endomorphism is the constant identity on the model fibre. -/
theorem differentiable_projector_of_affine_formula
    (T : (p : M) → TM p →L[ℝ] TM p) (hT : TangentEndDifferentiable T)
    (K : (p : M) → Submodule ℝ (TM p)) [∀ p, (K p).HasOrthogonalProjection]
    (r u : ℝ)
    (hP : ∀ p v, (K p).starProjection v = (r-u)⁻¹ • (T p v - u • v)) :
    DifferentiableProjector (I := I) (F := E) K := by
  intro x
  let A := fun y => ContinuousLinearMap.inCoordinates E TM E TM x y x y (T y)
  have hA : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) A x :=
    ((mdifferentiableAt_hom_bundle _).mp (hT x)).2
  have hid : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E)
      (fun _ : M => ContinuousLinearMap.id ℝ E) x := mdifferentiableAt_const
  have hh : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E)
      (fun y => (r-u)⁻¹ • (A y - u • ContinuousLinearMap.id ℝ E)) x :=
    (hA.sub (hid.const_smul u)).const_smul (r-u)⁻¹
  apply (mdifferentiableAt_hom_bundle _).mpr
  refine ⟨mdifferentiableAt_id,hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt E TM x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  apply ContinuousLinearMap.ext
  intro v
  simp only [A,ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,hP,map_smul,map_sub,
    Trivialization.continuousLinearMapAt_symmL _ hy]

/-- The specific rank projector of the complex operator, as a real plane in TM. -/
@[expose] noncomputable def tangentRootPlane
    (e : ∀ p, TM p ≃ₗ[ℝ] V p) (S : ∀ p, Module.End ℂ (V p)) (r u : ℝ) (p : M) :
    Submodule ℝ (TM p) :=
  realPlane (e p) (LinearMap.range (rootProjector (S p) r u))

theorem tangent_root_projectable (e : ∀ p, TM p ≃ₗ[ℝ] V p)
    (S : ∀ p, Module.End ℂ (V p)) (r u : ℝ) (p : M) :
    (tangentRootPlane e S r u p).HasOrthogonalProjection :=
  real_plane_projectable (e p) _

attribute [local instance] tangent_root_projectable

theorem rank_projector_differentiable
    (e : ∀ p, TM p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (T : (p : M) → TM p →L[ℝ] TM p) (hT : TangentEndDifferentiable T)
    (S : ∀ p, Module.End ℂ (V p)) (hS : ∀ p, (S p).IsSymmetric)
    (hTS : ∀ p v, e p (T p v) = S p (e p v)) {r u : ℝ} (hru : r ≠ u)
    (hrange : ∀ p, LinearMap.range (rootProjector (S p) r u) =
      Module.End.eigenspace (S p) (r : ℂ)) :
    DifferentiableProjector (I := I) (F := E) (tangentRootPlane e S r u) :=
  differentiable_projector_of_affine_formula T hT _ r u
    (fun p => (root_tangent_fibre (e p) (he p) (T p) (S p) (hS p)
      (hTS p) hru (hrange p)).1)

/-- Feed the range identity to the Cartan argument without requiring
orthogonal projection regularity, the real block equations, or real symmetry. -/
theorem rank_projector_parallel [CompactSpace M]
    (D : CovariantDerivative I E TM) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := I) (F := E) (V := TM) (by exact D))
    (e : ∀ p, TM p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (T : (p : M) → TM p →L[ℝ] TM p) (hT : TangentEndDifferentiable T)
    (S : ∀ p, Module.End ℂ (V p)) (hS : ∀ p, (S p).IsSymmetric)
    (hTS : ∀ p v, e p (T p v) = S p (e p v))
    (J : (p : M) → TM p →L[ℝ] TM p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J) (ω η : CartanForm I M)
    (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (heta : ∀ p v w, η.value p v (J p w) = inner ℝ (T p v) w)
    {r u : ℝ} (hru : r ≠ u)
    (hrange : ∀ p, LinearMap.range (rootProjector (S p) r u) =
      Module.End.eigenspace (S p) (r : ℂ))
    (atlasL : LeafDiskAtlas (I := I) (fun p => (tangentRootPlane e S r u p)ᗮ) J)
    (atlasK : LeafDiskAtlas (I := I) (tangentRootPlane e S r u) J) :
    PreservesSubbundle D (tangentRootPlane e S r u) := by
  have hsq (p : M) (v : TM p) : J p (J p v) = -v := by
    apply (e p).injective
    rw [heJ,heJ,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  have hblock (p : M) := root_tangent_fibre (e p) (he p) (T p) (S p)
    (hS p) (hTS p) hru (hrange p)
  have hK := rank_projector_differentiable e he T hT S hS hTS hru hrange
  exact parallel_of_spectral_forms D hD hg hK ω η hru hsq
    (fun _ p h => (hJ p).clm_bundle_apply h) homega heta
    (fun p => real_symmetric_of_complex (e p) (he p) (T p) (S p) (hS p) (hTS p))
    (fun p v hv => ((hblock p).2.1 v).mp hv)
    (fun p v hv => ((hblock p).2.2 v).mp hv) atlasL atlasK

variable [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure] [CompactSpace M]

/-- From the moving quotient in near_ratio_rank_projector, construct the real
tangent distribution and prove the differentiability of its orthogonal
projector. Only the last implication is specific to the surface atlas.
The two leaf atlases must be built for the actual distributions returned
here. They are not asserted to exist by this theorem. -/
theorem near_ratio_tangent_projection {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {t : ℝ} (ht : 0 < t) (a : M → Fin k → ℝ) (b : M → Fin l → ℝ) (v : M → ℝ)
    (hv : Continuous (fun x => |v x|)) (hF : Integrable (tangentEnergy a b) μ)
    (hcont : Continuous (tangentEnergy a b))
    (h₃ : Continuous (fun x => (∑ i, (a x i)^3) + (∑ j, (b x j)^3)))
    (balance : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hmean : ∀ x, (∑ i, a x i) = (k : ℝ) * v x)
    (hpos : 0 < ∫ x, tangentEnergy a b x ∂μ)
    (d s : ℕ → ℝ) (f : ℕ → M → ℝ) (h : Fin k ⊕ Fin l → ℕ → M → ℝ) (bound : ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0) (hd₁ : ∀ j, |d j| ≤ 1)
    (hh : ∀ i j, Measurable (h i j)) (hM : ∀ j, ∀ᵐ x ∂μ, ∀ i, |h i j x| ≤ bound)
    (hhlim : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => h i j x) atTop (𝓝 (Sum.elim (a x) (b x) i)))
    (hf : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 |v x|)) (hs : Tendsto s atTop (𝓝 t))
    (hm : ∀ j, MeasurableSet {x | s j ≤ f j x})
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) * μ.real {x | s j ≤ f j x} /
        (∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ)) atTop (𝓝 1))
    {n : ℕ} (S : ∀ p, Module.End ℂ (V p))
    (hS : ∀ p, (S p).IsSymmetric) (hn : ∀ p, Module.finrank ℂ (V p) = n)
    (perm : ∀ _ : M, (Fin k ⊕ Fin l) ≃ Fin n)
    (ha : ∀ x i, (hS x).eigenvalues (hn x) (perm x (.inl i)) = a x i)
    (hb : ∀ x j, (hS x).eigenvalues (hn x) (perm x (.inr j)) = b x j)
    (e : ∀ p, TM p ≃ₗ[ℝ] V p)
    (he : ∀ p x y, inner ℝ x y = (inner ℂ (e p x) (e p y)).re)
    (T : (p : M) → TM p →L[ℝ] TM p) (hT : TangentEndDifferentiable T)
    (hTS : ∀ p x, e p (T p x) = S p (e p x))
    (J : (p : M) → TM p →L[ℝ] TM p) (heJ : ∀ p x, e p (J p x) = Complex.I • e p x) :
    ∃ r u : ℝ, r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      (∀ p,
        let P := LinearMap.range (rootProjector (S p) r u)
        Module.finrank ℂ P = k ∧ Module.finrank ℂ Pᗮ = l ∧
        Module.finrank ℝ (tangentRootPlane e S r u p) = 2*k ∧
        Module.finrank ℝ (tangentRootPlane e S r u p)ᗮ = 2*l ∧
        P = Module.End.eigenspace (S p) (r : ℂ) ∧
        Pᗮ = Module.End.eigenspace (S p) (u : ℂ)) ∧
      DifferentiableProjector (I := I) (F := E) (tangentRootPlane e S r u) ∧
      (∀ p x, x ∈ tangentRootPlane e S r u p → J p x ∈ tangentRootPlane e S r u p) ∧
      (∀ p x, (tangentRootPlane e S r u p).starProjection x =
        (r-u)⁻¹ • (T p x - u • x)) ∧
      (∀ p x, x ∈ tangentRootPlane e S r u p ↔ T p x = r • x) ∧
      (∀ p x, x ∈ (tangentRootPlane e S r u p)ᗮ ↔ T p x = u • x) ∧
      ∀ (D : CovariantDerivative I E TM), D.torsion = 0 →
        CovariantDerivative.IsMetricCompatible (I := I) (F := E) (V := TM) (by exact D) →
        TangentEndDifferentiable J → ∀ ω η : CartanForm I M,
        (∀ p x y, ω.value p x (J p y) = inner ℝ x y) →
        (∀ p x y, η.value p x (J p y) = inner ℝ (T p x) y) →
        LeafDiskAtlas (I := I) (fun p => (tangentRootPlane e S r u p)ᗮ) J →
        LeafDiskAtlas (I := I) (tangentRootPlane e S r u) J →
        PreservesSubbundle D (tangentRootPlane e S r u) := by
  obtain ⟨r,u,hru,hr,hu,hw⟩ := near_ratio_rank_projector hk hl ht a b v hv hF hcont h₃
    balance hmean hpos d s f h bound hd hd₀ hd₁ hh hM hhlim hf hs hm near S hS hn perm ha hb
  have hrange (p : M) : LinearMap.range (rootProjector (S p) r u) =
      Module.End.eigenspace (S p) (r : ℂ) := (hw p).2.1
  have hblock (p : M) := root_tangent_fibre (e p) (he p) (T p) (S p)
    (hS p) (hTS p) hru (hrange p)
  refine ⟨r,u,hru,hr,hu,?_,rank_projector_differentiable e he T hT S hS hTS hru hrange,
    fun p => realPlane_complex_invariant (e p) _ (J p) (heJ p),
    fun p => (hblock p).1,fun p => (hblock p).2.1,fun p => (hblock p).2.2,?_⟩
  · intro p
    let P := LinearMap.range (rootProjector (S p) r u)
    have hp : Module.finrank ℂ P = k := (hw p).1
    have hc : k + l = n := by simpa using Fintype.card_congr (perm p)
    have hq : Module.finrank ℂ Pᗮ = l :=
      Submodule.finrank_add_finrank_orthogonal' (by rw [hp,hn,hc])
    have hpk : Module.finrank ℝ (realPlane (e p) P) = 2*k := by
      rw [real_plane_finrank,hp]
    have hpl : Module.finrank ℝ (realPlane (e p) P)ᗮ = 2*l := by
      rw [real_plane_orthogonal (e p) (he p),real_plane_finrank,hq]
    refine ⟨hp,hq,hpk,hpl,hrange p,?_⟩
    change Pᗮ = Module.End.eigenspace (S p) (u : ℂ)
    ext z
    obtain ⟨x,rfl⟩ := (e p).surjective z
    change x ∈ realPlane (e p) Pᗮ ↔ _
    rw [← real_plane_orthogonal (e p) (he p) P,Module.End.mem_eigenspace_iff,
      ← hTS,Complex.coe_smul,← map_smul,(e p).injective.eq_iff]
    exact (hblock p).2.2 x
  · intro D hD hg hJ ω η homega heta atlasL atlasK
    exact rank_projector_parallel D hD hg e he T hT S hS hTS J heJ hJ ω η homega heta
      hru hrange atlasL atlasK

end Manifold
end CYDistortion
