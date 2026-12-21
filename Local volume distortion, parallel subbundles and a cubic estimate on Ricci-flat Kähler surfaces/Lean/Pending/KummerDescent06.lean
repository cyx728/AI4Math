module
public import Pending.KummerPeriodic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Draft, not compiled. Descent along a map defined on the torus and
locally biholomorphic on the free locus. The target has genuine complex
tangent spaces. No global resolution or Ricci-flat metric is postulated
by defining a new geometric type. -/

public section
open Filter MeasureTheory Matrix Bundle
open scoped Topology Manifold ComplexConjugate ComplexOrder ENNReal
namespace CYDistortion.Kummer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Z" => (Fin 2 → ℂ)
local notation "I₂" => 𝓘(ℂ, Z)

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Sesquilinear forms are conjugate linear in the first variable. -/
abbrev SesqSurface (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

@[expose] def StrictHermitian (H : SesqSurface V) : Prop :=
  H.IsSymm ∧ ∀ u, u ≠ 0 → 0 < H u u

@[expose] noncomputable def surfaceGram (e : Z ≃ₗ[ℂ] V) (H : SesqSurface V) :
    SurfaceMatrix :=
  let b := (Pi.basisFun ℂ (Fin 2)).map e
  LinearMap.toMatrix₂ b b H

theorem gram_sesq (e : Z ≃ₗ[ℂ] V) (H : SesqSurface V) (z : Z) :
    star z ⬝ᵥ (surfaceGram e H *ᵥ z) = H (e z) (e z) := by
  let b := (Pi.basisFun ℂ (Fin 2)).map e
  have he : b.equivFun.symm z = e z := by
    simp [b,Module.Basis.map_equivFun,Pi.basisFun_equivFun]
  change star z ⬝ᵥ (LinearMap.toMatrix₂ b b H *ᵥ z) = _
  rw [star_dotProduct_toMatrix₂_mulVec,he]

theorem gram_line_area (e : Z ≃ₗ[ℂ] V) (H : SesqSurface V) (z : Z) :
    lineArea (surfaceGram e H) z = (H (e z) (e z)).re := by
  exact congrArg Complex.re (gram_sesq e H z)

theorem gram_posDef (e : Z ≃ₗ[ℂ] V) {H : SesqSurface V} (h : StrictHermitian H) :
    (surfaceGram e H).PosDef := by
  let b := (Pi.basisFun ℂ (Fin 2)).map e
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · exact (LinearMap.isSymm_iff_isHermitian_toMatrix b).mp h.1
  · intro z hz
    rw [gram_sesq]
    exact h.2 _ (e.map_ne_zero_iff.mpr hz)

theorem sesq_real_smul (H : SesqSurface V) (c : ℂ) (w : V) :
    (H (c • w) (c • w)).re = Complex.normSq c * (H w w).re := by
  rw [H.map_smulₛₗ c w,starRingEnd_apply,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
  simp

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Z M]
local notation "TM" => TangentSpace I₂ (M := M)

/-- A fibrewise metric. Continuity and positivity will be required separately. -/
abbrev SurfaceField (M : Type*) [TopologicalSpace M] [ChartedSpace Z M] :=
  (p : M) → SesqSurface (TangentSpace I₂ p)

@[expose] noncomputable def tangentEnergy (g : SurfaceField M) (u : TangentBundle I₂ M) : ℝ :=
  (g u.1 u.2 u.2).re

@[expose] def tangentLineEvent (v : ℝ) (g k : SurfaceField M) : Set M :=
  {p | ∃ u : TM p, u ≠ 0 ∧
    (v*(g p u u).re ≤ (k p u u).re ∨ v*(k p u u).re ≤ (g p u u).re)}

theorem gram_event_iff (v : ℝ) (g k : SurfaceField M) {p : M}
    (e : Z ≃ₗ[ℂ] TM p) :
    (∃ z : Z, z ≠ 0 ∧
      (v * lineArea (surfaceGram e (g p)) z ≤ lineArea (surfaceGram e (k p)) z ∨
       v * lineArea (surfaceGram e (k p)) z ≤ lineArea (surfaceGram e (g p)) z)) ↔
      p ∈ tangentLineEvent v g k := by
  simp only [gram_line_area]
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨e z,e.map_ne_zero_iff.mpr hz,he⟩
  · rintro ⟨u,hu,he⟩
    refine ⟨e.symm u,e.symm.map_ne_zero_iff.mpr hu,?_⟩
    simpa only [e.apply_symm_apply] using he

variable [IsManifold I₂ 1 M]

/-- Continuous quadratic energies give a closed event. A local trivialization
and the compact model unit sphere make the estimate uniform in direction.
The proof includes equality on the threshold. -/
theorem closed_tangentLineEvent (v : ℝ) {g k : SurfaceField M}
    (hg : Continuous (tangentEnergy g)) (hk : Continuous (tangentEnergy k)) :
    IsClosed (tangentLineEvent v g k) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let e := trivializationAt Z (TangentSpace I₂ (M := M)) p
  have hbase : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let lift := fun y : M × Z => e.toOpenPartialHomeomorph.symm y
  let F := tangentEnergy g ∘ lift
  let G := tangentEnergy k ∘ lift
  let P := fun (y : M) (z : Z) => G (y,z) < v*F (y,z) ∧ F (y,z) < v*G (y,z)
  have he (y : M) (hy : y ∈ e.baseSet) (z : Z) :
      lift (y,z) = (⟨y,(e.continuousLinearEquivAt ℂ y hy).symm z⟩ : TangentBundle I₂ M) :=
    (e.mk_symm hy z).symm
  have hp' (z : Z) (hz : z ∈ Metric.sphere (0:Z) 1) : P p z := by
    have hz₀ : z ≠ 0 := by
      intro h
      simp [h] at hz
    let T := (e.continuousLinearEquivAt ℂ p hbase).symm
    have hne : T z ≠ 0 := fun h => hz₀ (T.injective (h.trans (map_zero T).symm))
    dsimp only [P,F,G,Function.comp_apply]
    rw [he p hbase]
    exact ⟨lt_of_not_ge (fun h => hp ⟨T z,hne,.inl h⟩),
      lt_of_not_ge (fun h => hp ⟨T z,hne,.inr h⟩)⟩
  have hunif : ∀ᶠ y in 𝓝 p, ∀ z ∈ Metric.sphere (0:Z) 1, P y z := by
    apply (isCompact_sphere (0:Z) 1).eventually_forall_of_forall_eventually
    intro z hz
    have hl : ContinuousAt lift (p,z) :=
      e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hbase)
    have hf : ContinuousAt F (p,z) := hg.continuousAt.comp hl
    have hh : ContinuousAt G (p,z) := hk.continuousAt.comp hl
    have hc : ContinuousAt (fun _ : M × Z => v) (p,z) := continuousAt_const
    exact (hh.eventually_lt (hc.mul hf) (hp' z hz).1).and
      (hf.eventually_lt (hc.mul hh) (hp' z hz).2)
  filter_upwards [e.open_baseSet.mem_nhds hbase,hunif] with y hy hb
  rintro ⟨w,hw,hbad⟩
  let L := e.continuousLinearEquivAt ℂ y hy
  let c : ℂ := (‖L w‖⁻¹ : ℂ)
  have hne : L w ≠ 0 := fun h => hw (L.injective (h.trans (map_zero L).symm))
  have hnorm : ‖c • L w‖ = 1 := norm_smul_inv_norm hne
  have hh := hb (c • L w) (by simpa only [Metric.mem_sphere,dist_zero_right] using hnorm)
  dsimp only [P,F,G,Function.comp_apply] at hh
  rw [he y hy] at hh
  have heq : (e.continuousLinearEquivAt ℂ y hy).symm (c • L w) = c • w := by
    change L.symm (c • L w) = _
    rw [map_smul,L.symm_apply_apply]
  rw [heq] at hh
  change (k y (c • w) (c • w)).re < v * (g y (c • w) (c • w)).re ∧
    (g y (c • w) (c • w)).re < v * (k y (c • w) (c • w)).re at hh
  simp only [sesq_real_smul,mul_left_comm v (Complex.normSq c)] at hh
  rcases hbad with h | h
  · exact hh.1.not_ge (mul_le_mul_of_nonneg_left h (Complex.normSq_nonneg c))
  · exact hh.2.not_ge (mul_le_mul_of_nonneg_left h (Complex.normSq_nonneg c))

/- The lift uses the actual quotient coordinates of the square lattice.
The values of ρ at its sixteen exceptional arguments are immaterial. -/
@[expose] noncomputable def torusLift (ρ : SquareTorus → M) (x : SquareTorus)
    (z : Z) : M := ρ (x + squareCover (z 0,z 1))

theorem squareCover_center : squareCover (0,0) = 0 := by
  funext j
  fin_cases j <;> simp [squareCover]

theorem torusLift_center (ρ : SquareTorus → M) (x : SquareTorus) :
    torusLift ρ x 0 = ρ x := by
  change ρ (x + squareCover (0,0)) = _
  rw [squareCover_center,add_zero]

/-- The only chart assumption on the resolution map is local on the free
locus. In particular the inverse derivative is not an input. -/
@[expose] def BiholomorphicOffFixed (ρ : SquareTorus → M) : Prop :=
  ∀ x, -x ≠ x → ∃ e : OpenPartialHomeomorph Z M, (0:Z) ∈ e.source ∧
    e.MDifferentiable I₂ I₂ ∧ torusLift ρ x =ᶠ[𝓝 (0:Z)] (fun z => e z)

@[expose] noncomputable def torusDerivative (ρ : SquareTorus → M) (x : SquareTorus) :
    Z →ₗ[ℂ] TM (torusLift ρ x 0) :=
  (mfderiv I₂ I₂ (torusLift ρ x) 0).toLinearMap

theorem torusDerivative_bijective {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ)
    {x : SquareTorus} (hx : -x ≠ x) : Function.Bijective (torusDerivative ρ x) := by
  obtain ⟨e,he,hmd,hgerm⟩ := hπ x hx
  have heq : mfderiv I₂ I₂ (torusLift ρ x) 0 = mfderiv I₂ I₂ e 0 :=
    hgerm.mfderiv_eq
  change Function.Bijective (mfderiv I₂ I₂ (torusLift ρ x) 0)
  rw [heq]
  exact hmd.mfderiv_bijective he

/-- On the free locus these are the Gram matrices of the actual
differentials of the lifted cover. Identity fills the exceptional points. -/
@[expose] noncomputable def torusGram (ρ : SquareTorus → M) (g : SurfaceField M)
    (x : SquareTorus) : SurfaceMatrix := by
  classical
  exact if h : -x ≠ x ∧ Function.Bijective (torusDerivative ρ x) then
    surfaceGram (LinearEquiv.ofBijective (torusDerivative ρ x) h.2)
      (g (torusLift ρ x 0)) else 1

theorem torusGram_fixed (ρ : SquareTorus → M) (g : SurfaceField M)
    {x : SquareTorus} (hx : -x = x) : torusGram ρ g x = 1 := by
  classical
  simp [torusGram,hx]

theorem torusGram_posDef (ρ : SquareTorus → M) {g : SurfaceField M}
    (hg : ∀ p, StrictHermitian (g p)) (x : SquareTorus) : (torusGram ρ g x).PosDef := by
  classical
  unfold torusGram
  split
  · exact gram_posDef _ (hg _)
  · exact Matrix.PosDef.one

theorem torusGram_det (ρ : SquareTorus → M) (g : SurfaceField M)
    (hd : ∀ x, -x ≠ x → (torusGram ρ g x).det = 1) (x : SquareTorus) :
    (torusGram ρ g x).det = 1 := by
  by_cases hx : -x = x
  · rw [torusGram_fixed ρ g hx,Matrix.det_one]
  · exact hd x hx

theorem torusGram_event_iff {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ)
    (v : ℝ) (g k : SurfaceField M) {x : SquareTorus} (hx : -x ≠ x) :
    x ∈ surfaceEvent v (torusGram ρ g) (torusGram ρ k) ↔
      ρ x ∈ tangentLineEvent v g k := by
  classical
  have hb := torusDerivative_bijective hπ hx
  let e := LinearEquiv.ofBijective (torusDerivative ρ x) hb
  have hfit : -x ≠ x ∧ Function.Bijective (torusDerivative ρ x) := ⟨hx,hb⟩
  simp only [surfaceEvent,Set.mem_ofPred_eq,torusGram,dif_pos hfit]
  exact (gram_event_iff v g k e).trans (by rw [torusLift_center])

theorem regular_torus_ae : ∀ᵐ x ∂squareMass, -x ≠ x := by
  filter_upwards [almost_every_regular_circle 0] with x hx
  simpa only [(periodic_axisStep 0).2,add_zero] using hx 0

theorem measurable_torusGram₀ {ρ : SquareTorus → M} {g : SurfaceField M} {r s : ℝ}
    (h : TorusPotential (torusGram ρ g) r s) :
    Measurable (fun x => (torusGram ρ g x 0 0).re) := by
  classical
  obtain ⟨f,hf,he⟩ := h
  have hm : MeasurableSet {x : SquareTorus | -x = x} :=
    (isClosed_eq continuous_neg continuous_id).measurableSet
  have hrep : (fun x => (torusGram ρ g x 0 0).re) =
      fun x => if -x = x then (1:ℝ) else r + (axisSecond f 0 x + axisSecond f 1 x)/4 := by
    funext x
    by_cases hx : -x = x
    · rw [if_pos hx,torusGram_fixed ρ g hx]
      simp
    · rw [if_neg hx]
      exact (he x hx).1
  rw [hrep]
  exact Measurable.ite hm measurable_const
    (measurable_const.add (((hf 0).1.add (hf 1).1).div_const 4))

variable [MeasurableSpace M] [BorelSpace M]

section Measurability
local notation "Circle₁" => AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A section of the lattice quotient, continuous at zero. No global
continuous choice of representatives is needed. -/
theorem squareCover_local_section :
    ∃ u : SquareTorus → Z, ContinuousAt u 0 ∧ u 0 = 0 ∧
      ∀ y, squareCover (u y 0,u y 1) = y := by
  let a : ℝ := -1/2
  have h₀ : (0 : ℝ) ∈ Set.Ico a (a + 1) := by norm_num [a,Set.mem_Ico]
  have ha : a ∈ Set.Ico a (a + 1) := by norm_num [a,Set.mem_Ico]
  have hne : (0 : Circle₁) ≠ (a : Circle₁) := by
    intro h
    have he : ((0 : ℝ) : Circle₁) = (a : Circle₁) := by simpa using h
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico h₀ ha).mp he
    norm_num [a] at this
  let C : Circle₁ → ℝ := fun z => (AddCircle.equivIco (1:ℝ) a z).val
  have hC₀ : C 0 = 0 := by
    simpa [C] using AddCircle.equivIco_coe_of_mem h₀
  have hC : ContinuousAt C 0 :=
    continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1:ℝ) a hne)
  have hc (i : Fin 4) : ContinuousAt (fun y : SquareTorus => C (y i)) 0 :=
    hC.comp (f := fun y : SquareTorus => y i) (x := 0) (continuous_apply i).continuousAt
  have hpair (i j : Fin 4) :
      ContinuousAt (fun y : SquareTorus => (⟨C (y i),C (y j)⟩ : ℂ)) 0 :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp ((hc i).prodMk (hc j))
  let u : SquareTorus → Z :=
    fun y => ![⟨C (y 0),C (y 1)⟩,⟨C (y 2),C (y 3)⟩]
  refine ⟨u,continuousAt_pi' ?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hpair 0 1
    · exact hpair 2 3
  · funext i
    fin_cases i <;> apply Complex.ext <;> simp [u,hC₀]
  · intro y
    funext i
    fin_cases i <;> simp [squareCover,u,C]

theorem continuousAt_free {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ)
    {x : SquareTorus} (hx : -x ≠ x) : ContinuousAt ρ x := by
  obtain ⟨e,he,_,hgerm⟩ := hπ x hx
  obtain ⟨u,hu,hu₀,hsec⟩ := squareCover_local_section
  have hl : ContinuousAt (torusLift ρ x) 0 := (e.continuousAt he).congr hgerm.symm
  have hh : ContinuousAt (fun y => u (y - x)) x := by
    have hux : ContinuousAt u (x - x) := by simpa using hu
    exact hux.comp (f := fun y : SquareTorus => y - x) (x := x)
      (continuousAt_id.sub continuousAt_const)
  have hcomp : ContinuousAt (torusLift ρ x) (u (x - x)) := by
    simpa only [sub_self,hu₀] using hl
  apply (hcomp.comp (f := fun y => u (y - x)) (x := x) hh).congr
  exact Eventually.of_forall fun y => by
    change ρ (x + squareCover (u (y-x) 0,u (y-x) 1)) = ρ y
    rw [hsec,add_comm,sub_add_cancel]

theorem measurable_off_fixed {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ) :
    Measurable ρ := by
  have hfin : Set.Finite {x : SquareTorus | -x = x} :=
    Set.finite_coe_iff.mp (Finite.of_equiv (Fin 4 → Fin 2) fixedPointsEquiv)
  apply measurable_of_measurable_on_compl_finite _ hfin
  apply Continuous.measurable
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (continuousAt_free hπ (x := y.val) y.property).comp continuousAt_subtype_val

end Measurability

theorem pushed_squareMass_prob {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ) :
    IsProbabilityMeasure (squareMass.map ρ) :=
  Measure.isProbabilityMeasure_map (measurable_off_fixed hπ).aemeasurable

/-- Changing the arbitrary extension on the deleted set does not change
the pushforward measure. -/
theorem pushforward_extension_independent {ρ ψ : SquareTorus → M}
    (he : ∀ x, -x ≠ x → ρ x = ψ x) : squareMass.map ρ = squareMass.map ψ :=
  Measure.map_congr (regular_torus_ae.mono he)

theorem pushed_line_event_mass {ρ : SquareTorus → M}
    (hπ : BiholomorphicOffFixed ρ) (v : ℝ) {g k : SurfaceField M}
    (hg : Continuous (tangentEnergy g)) (hk : Continuous (tangentEnergy k)) :
    squareMass.real (surfaceEvent v (torusGram ρ g) (torusGram ρ k)) =
      (squareMass.map ρ).real (tangentLineEvent v g k) := by
  rw [map_measureReal_apply_of_aemeasurable (measurable_off_fixed hπ).aemeasurable
    (closed_tangentLineEvent v hg hk).measurableSet]
  apply measureReal_congr
  filter_upwards [regular_torus_ae] with x hx
  exact propext (torusGram_event_iff hπ v g k hx)

/-- Conditions on each pair of metrics, pointwise in the degeneration
parameter. They involve neither the line event nor any asymptotic bounds. -/
@[expose] def PulledPair (ρ : SquareTorus → M) (v t : ℝ) (g k : SurfaceField M) : Prop :=
      let a := v*(1+t^2)^2
      let R := Real.sqrt (1+(t^3)^2)
      Continuous (tangentEnergy g) ∧ Continuous (tangentEnergy k) ∧
      (∀ p, StrictHermitian (g p)) ∧ (∀ p, StrictHermitian (k p)) ∧
      (∀ x, -x ≠ x → (torusGram ρ g x).det = 1) ∧
      (∀ x, -x ≠ x → (torusGram ρ k x).det = 1) ∧
      TorusPotential (torusGram ρ g) R R ∧ TorusPotential (torusGram ρ k) (R*a) (R/a)

/-- Boundary saturation for the target line event with pushforward
probability, with no event or mean identities assumed. The geometric input
still needed is a locally biholomorphic map on the free locus, determinant
normalization there and periodic potentials for the actual pulled-back
diagonal coefficients. The denominator is still the explicit model slice. -/
theorem pushed_boundary_limit {ρ : SquareTorus → M}
    (hπ : BiholomorphicOffFixed ρ) {v : ℝ} (hv : 1 < v)
    (g k : ℝ → SurfaceField M)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, PulledPair ρ v t (g t) (k t)) :
    Tendsto (fun t : ℝ =>
      kummerMidpointDeficit v * (squareMass.map ρ).real (tangentLineEvent v (g t) (k t)) /
        ((intersectionSlice (exceptionalPath 1 (t^3))
          (exceptionalPath (v*(1+t^2)^2) (t^3))-1)/2)) (𝓝[>] 0) (𝓝 1) := by
  refine (periodic_boundary_limit hv (fun t => torusGram ρ (g t))
    (fun t => torusGram ρ (k t)) ?_).congr' ?_
  · filter_upwards [h] with t ht
    unfold PulledPair at ht
    obtain ⟨_,_,hg,hk,hdg,hdk,hpg,hpk⟩ := ht
    exact ⟨torusGram_posDef ρ hg,torusGram_posDef ρ hk,
      torusGram_det ρ _ hdg,torusGram_det ρ _ hdk,hpg,hpk,
      measurableSet_lt (measurable_torusGram₀ hpk)
        (measurable_const.mul (measurable_torusGram₀ hpg))⟩
  · filter_upwards [h] with t ht
    unfold PulledPair at ht
    obtain ⟨hg,hk,_⟩ := ht
    rw [pushed_line_event_mass hπ v hg hk]

section Identification

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The geometric fibre condition on the complement of the fixed points.
The values of the extension at fixed points are unrestricted. -/
@[expose] def FreeDoubleFibres (ρ : SquareTorus → M) : Prop :=
  ∀ x y, -x ≠ x → -y ≠ y → (ρ x = ρ y ↔ x = y ∨ -x = y)

/-- A local volume computation still to be made for a proposed target
probability. In a sufficiently small chart in one sheet, its pullback is
twice ordinary Haar volume. There is no assumption on the mass of the
exceptional curves, and no choice of a global fundamental domain. -/
@[expose] def LocalDoubleDensity (ρ : SquareTorus → M) (μ : Measure M) : Prop :=
  ∀ x, -x ≠ x → ∃ V : Set SquareTorus, IsOpen V ∧ x ∈ V ∧
    ∀ s, MeasurableSet s → s ⊆ V → μ (ρ '' s) = 2 * squareMass s

theorem isOpen_free_image {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ)
    {U : Set SquareTorus} (ho : IsOpen U) (hf : ∀ x ∈ U, -x ≠ x) :
    IsOpen (ρ '' U) := by
  have hc : Continuous (fun z : Z => squareCover (z 0,z 1)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (AddCircle.continuous_mk' (1:ℝ)).comp
        (Complex.continuous_re.comp (continuous_apply 0))
    · exact (AddCircle.continuous_mk' (1:ℝ)).comp
        (Complex.continuous_im.comp (continuous_apply 0))
    · exact (AddCircle.continuous_mk' (1:ℝ)).comp
        (Complex.continuous_re.comp (continuous_apply 1))
    · exact (AddCircle.continuous_mk' (1:ℝ)).comp
        (Complex.continuous_im.comp (continuous_apply 1))
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨e,he,_,hgerm⟩ := hπ x (hf x hx)
  have heq : e (0:Z) = ρ x := hgerm.eq_of_nhds.symm.trans (torusLift_center ρ x)
  have hstart : x + squareCover ((0:Z) 0,(0:Z) 1) ∈ U := by
    change x + squareCover (0,0) ∈ U
    rwa [squareCover_center,add_zero]
  have hN : ∀ᶠ z : Z in 𝓝 0, x + squareCover (z 0,z 1) ∈ U :=
    (continuous_const.add hc).continuousAt.eventually (ho.mem_nhds hstart)
  have hV : ∀ᶠ z in 𝓝 (0:Z), e z ∈ ρ '' U := by
    filter_upwards [hN,hgerm] with z hz hz'
    exact ⟨_,hz,hz'⟩
  rw [← heq]
  have hback : Tendsto e.symm (𝓝 (e (0:Z))) (𝓝 (0:Z)) := by
    have h := (e.continuousAt_symm (e.map_source he)).tendsto
    rwa [e.left_inv he] at h
  filter_upwards [hback.eventually hV,e.open_target.mem_nhds (e.map_source he)] with y hy hy'
  rwa [e.right_inv hy'] at hy

theorem squareMass_preimage_neg {s : Set SquareTorus} (hs : MeasurableSet s) :
    squareMass (Neg.neg ⁻¹' s) = squareMass s := by
  let f := s.indicator (1 : SquareTorus → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  let G := fun x y : SquareTorus => f (x - y)
  have hG : Measurable (Function.uncurry G) :=
    hf.comp (measurable_fst.sub measurable_snd)
  have h₁ (x : SquareTorus) :
      (∫⁻ y, G x y ∂squareMass) = ∫⁻ y, f (-y) ∂squareMass := by
    simpa only [G,neg_sub] using
      lintegral_sub_right_eq_self (μ := squareMass) (fun y => f (-y)) x
  have h₂ (y : SquareTorus) :
      (∫⁻ x, G x y ∂squareMass) = ∫⁻ x, f x ∂squareMass :=
    lintegral_sub_right_eq_self (μ := squareMass) f y
  have hswap := lintegral_lintegral_swap (μ := squareMass) (ν := squareMass)
    (f := G) hG.aemeasurable
  simp_rw [h₁,h₂,lintegral_const,measure_univ,mul_one] at hswap
  have he : (fun y => f (-y)) = (Neg.neg ⁻¹' s).indicator (1 : SquareTorus → ℝ≥0∞) := by
    funext y
    by_cases hy : -y ∈ s
    · have hy' : y ∈ Neg.neg ⁻¹' s := hy
      simp only [f,Set.indicator_of_mem hy,Set.indicator_of_mem hy',Pi.one_apply]
    · have hy' : y ∉ Neg.neg ⁻¹' s := hy
      simp only [f,Set.indicator_of_notMem hy,Set.indicator_of_notMem hy']
  rw [he,lintegral_indicator_one (measurable_neg hs)] at hswap
  exact hswap.trans (lintegral_indicator_one hs)

/-- The mass of any Borel test set, restricted to a small quotient chart,
counts the two disjoint sheets. The second sheet is provided by negation. -/
theorem pushed_chart_mass {ρ : SquareTorus → M} (hπ : BiholomorphicOffFixed ρ)
    (hfib : FreeDoubleFibres ρ) {U : Set SquareTorus} (ho : IsOpen U)
    (hsep : ∀ x ∈ U, -x ∉ U) {S : Set M} (hS : MeasurableSet S) :
    (squareMass.map ρ) (S ∩ ρ '' U) = 2 * squareMass (U ∩ ρ ⁻¹' S) := by
  have hfree (x) (hx : x ∈ U) : -x ≠ x := fun h => hsep x hx (h.symm ▸ hx)
  have hm := measurable_off_fixed hπ
  rw [Measure.map_apply hm (hS.inter (isOpen_free_image hπ ho hfree).measurableSet)]
  let T := U ∩ ρ ⁻¹' S
  have hT : MeasurableSet T := ho.measurableSet.inter (hm hS)
  let V : Set SquareTorus := T ∪ (Neg.neg ⁻¹' T)
  have hpre : ρ ⁻¹' (S ∩ ρ '' U) =ᵐ[squareMass] V := by
    filter_upwards [regular_torus_ae] with x hx
    apply propext
    have hinv : ρ (-x) = ρ x :=
      (hfib (-x) x (by rw [neg_neg]; exact Ne.symm hx) hx).mpr (.inr (neg_neg x))
    constructor
    · rintro ⟨hs,y,hy,he⟩
      rcases (hfib x y hx (hfree y hy)).mp he.symm with h | h
      · exact Or.inl ⟨h.symm ▸ hy,hs⟩
      · exact Or.inr ⟨h.symm ▸ hy,show ρ (-x) ∈ S by rwa [hinv]⟩
    · rintro (⟨hu,hs⟩ | ⟨hu,hs⟩)
      · exact ⟨hs,x,hu,rfl⟩
      · exact ⟨show ρ x ∈ S by rw [← hinv]; exact hs,-x,hu,hinv⟩
  have hd : Disjoint T (Neg.neg ⁻¹' T) :=
    Set.disjoint_left.mpr fun x hx hn => hsep x hx.1 hn.1
  rw [measure_congr hpre]
  unfold V
  rw [measure_union hd (measurable_neg hT),squareMass_preimage_neg hT,two_mul]

/-- Local single-sheet density determines the measure globally. Countability
is obtained on the source torus. Probability normalization forces the
remaining target set to be null, even for an arbitrary extension of ρ. -/
theorem measure_eq_pushed {ρ : SquareTorus → M}
    (hπ : BiholomorphicOffFixed ρ) (hfib : FreeDoubleFibres ρ)
    {μ : Measure M} [IsProbabilityMeasure μ] (hvol : LocalDoubleDensity ρ μ) :
    μ = squareMass.map ρ := by
  classical
  let _ := pushed_squareMass_prob hπ
  let F := {x : SquareTorus // -x ≠ x}
  have charts (a : F) : ∃ U : Set SquareTorus, IsOpen U ∧ a.val ∈ U ∧
      IsOpen (ρ '' U) ∧ μ.restrict (ρ '' U) = (squareMass.map ρ).restrict (ρ '' U) := by
    obtain ⟨V,hV,hx,hden⟩ := hvol a.val a.property
    obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := t2_separation a.property
    let U := V ∩ (B ∩ Neg.neg ⁻¹' A)
    have ho : IsOpen U := hV.inter (hB.inter (hA.preimage continuous_neg))
    have hsep (x) (h : x ∈ U) : -x ∉ U :=
      fun k => Set.disjoint_left.mp hd h.2.2 k.2.1
    have hfree (x) (h : x ∈ U) : -x ≠ x := fun he => hsep x h (he.symm ▸ h)
    refine ⟨U,ho,⟨hx,hb,ha⟩,isOpen_free_image hπ ho hfree,?_⟩
    apply Measure.ext
    intro S hS
    rw [Measure.restrict_apply hS,Measure.restrict_apply hS,pushed_chart_mass hπ hfib ho hsep hS]
    have heq : ρ '' (U ∩ ρ ⁻¹' S) = S ∩ ρ '' U := by
      ext y
      constructor
      · rintro ⟨x,⟨hu,hs⟩,rfl⟩
        exact ⟨hs,x,hu,rfl⟩
      · rintro ⟨hs,x,hu,rfl⟩
        exact ⟨x,⟨hu,hs⟩,rfl⟩
    rw [← heq]
    exact hden _ (ho.measurableSet.inter (measurable_off_fixed hπ hS)) (fun _ h => h.1.1)
  choose U ho hx hi he using charts
  obtain ⟨I,hI,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  let W : Set M := ⋃ i ∈ I, ρ '' U i
  have hW : MeasurableSet W :=
    (isOpen_iUnion fun i : F => isOpen_iUnion fun _ : i ∈ I => hi i).measurableSet
  have heq : μ.restrict W = (squareMass.map ρ).restrict W :=
    (Measure.restrict_biUnion_congr (t := fun i => ρ '' U i) hI).mpr fun i _ => he i
  have hfull : ∀ᵐ y ∂(squareMass.map ρ), y ∈ W := by
    apply (ae_map_iff (p := fun y => y ∈ W) (measurable_off_fixed hπ).aemeasurable hW).mpr
    filter_upwards [regular_torus_ae] with x h
    have hxU : x ∈ ⋃ i ∈ I, U i := by
      rw [hcov]
      exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
    obtain ⟨i,hi',hx'⟩ := Set.mem_iUnion₂.mp hxU
    exact Set.mem_iUnion₂.mpr ⟨i,hi',x,hx',rfl⟩
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at heq
  have hμ : ∀ᵐ y ∂μ, y ∈ W := by
    apply (mem_ae_iff_prob_eq_one hW).mpr
    rw [← Measure.restrict_apply_univ,heq,measure_univ]
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at heq

/-- Any subset missed by the regular sheets is null. In particular the
set itself need not come with a measurability or codimension proof. -/
theorem missed_set_null {ρ : SquareTorus → M}
    (hπ : BiholomorphicOffFixed ρ) (hfib : FreeDoubleFibres ρ)
    {μ : Measure M} [IsProbabilityMeasure μ] (hvol : LocalDoubleDensity ρ μ)
    {E : Set M} (hE : ∀ x, -x ≠ x → ρ x ∉ E) : μ E = 0 := by
  let U := {x : SquareTorus | -x ≠ x}
  have ho : IsOpen U := isOpen_ne_fun continuous_neg continuous_id
  have hi : IsOpen (ρ '' U) := isOpen_free_image hπ ho (fun _ hx => hx)
  have hsub : E ⊆ (ρ '' U)ᶜ := by
    rintro _ hy ⟨x,hx,rfl⟩
    exact hE x hx hy
  apply measure_mono_null hsub
  rw [measure_eq_pushed hπ hfib hvol,Measure.map_apply (measurable_off_fixed hπ)
    hi.measurableSet.compl,Set.preimage_compl]
  apply mem_ae_iff.mp
  exact regular_torus_ae.mono fun x hx => ⟨x,hx,rfl⟩

/-- The probability on the target can be chosen independently and verified
in local coordinates. No global measure identity is supplied. -/
theorem local_density_boundary_limit {ρ : SquareTorus → M}
    (hπ : BiholomorphicOffFixed ρ) (hfib : FreeDoubleFibres ρ)
    {μ : Measure M} [IsProbabilityMeasure μ] (hvol : LocalDoubleDensity ρ μ)
    {v : ℝ} (hv : 1 < v) (g k : ℝ → SurfaceField M)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, PulledPair ρ v t (g t) (k t)) :
    Tendsto (fun t : ℝ =>
      kummerMidpointDeficit v * μ.real (tangentLineEvent v (g t) (k t)) /
        ((intersectionSlice (exceptionalPath 1 (t^3))
          (exceptionalPath (v*(1+t^2)^2) (t^3))-1)/2)) (𝓝[>] 0) (𝓝 1) := by
  rw [measure_eq_pushed hπ hfib hvol]
  exact pushed_boundary_limit hπ hv g k h

/-- The four terms in the coefficient of the square of a (1,1)-form in
complex dimension two, in the convention ω = (i/2) Σ gᵢⱼ dzᵢ ∧ d(conj zⱼ).
The top form is ω², with no division by 2!. -/
@[expose] noncomputable def topSquareDensity (A : SurfaceMatrix) : ℝ≥0∞ :=
  ENNReal.ofReal ((A 0 0 * A 1 1 - A 0 1 * A 1 0 +
    (A 1 1 * A 0 0 - A 1 0 * A 0 1)).re)

theorem topSquareDensity_of_det_one {A : SurfaceMatrix} (hd : A.det = 1) :
    topSquareDensity A = 2 := by
  rw [Matrix.det_fin_two] at hd
  unfold topSquareDensity
  rw [mul_comm (A 1 1) (A 0 0),mul_comm (A 1 0) (A 0 1),hd]
  norm_num

/-- Local integration rule in a lifted coordinate patch. Verifying it for a
specific geometric volume remains a separate change-of-variables task. -/
@[expose] def LocalTopSquare (ρ : SquareTorus → M) (g : SurfaceField M) (μ : Measure M) : Prop :=
  ∀ x, -x ≠ x → ∃ V : Set SquareTorus, IsOpen V ∧ x ∈ V ∧
    ∀ s, MeasurableSet s → s ⊆ V → μ (ρ '' s) =
      ∫⁻ y in s, topSquareDensity (torusGram ρ g y) ∂squareMass

theorem density_of_top_square {ρ : SquareTorus → M} {g : SurfaceField M} {μ : Measure M}
    (hvol : LocalTopSquare ρ g μ) (hd : ∀ x, -x ≠ x → (torusGram ρ g x).det = 1) :
    LocalDoubleDensity ρ μ := by
  intro x hx
  obtain ⟨V,hV,ha,he⟩ := hvol x hx
  refine ⟨V,hV,ha,?_⟩
  intro s hs hsub
  have hden (y) : topSquareDensity (torusGram ρ g y) = 2 :=
    topSquareDensity_of_det_one (torusGram_det ρ g hd y)
  rw [he s hs hsub]
  simp only [hden,setLIntegral_const]

/-- Even the target measure may vary with the parameter. The same
pushforward is forced for each probability by the chart integration rule
and the determinant normalization of the first member of the pair. -/
theorem top_square_boundary_limit {ρ : SquareTorus → M}
    (hπ : BiholomorphicOffFixed ρ) (hfib : FreeDoubleFibres ρ)
    {v : ℝ} (hv : 1 < v) (g k : ℝ → SurfaceField M) (μ : ℝ → Measure M)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, PulledPair ρ v t (g t) (k t) ∧
      IsProbabilityMeasure (μ t) ∧ LocalTopSquare ρ (g t) (μ t)) :
    Tendsto (fun t : ℝ =>
      kummerMidpointDeficit v * (μ t).real (tangentLineEvent v (g t) (k t)) /
        ((intersectionSlice (exceptionalPath 1 (t^3))
          (exceptionalPath (v*(1+t^2)^2) (t^3))-1)/2)) (𝓝[>] 0) (𝓝 1) := by
  refine (pushed_boundary_limit hπ hv g k (h.mono fun _ ht => ht.1)).congr' ?_
  filter_upwards [h] with t ht
  obtain ⟨hp,hm,hvol⟩ := ht
  let _ := hm
  unfold PulledPair at hp
  obtain ⟨_,_,_,_,hd,_⟩ := hp
  rw [measure_eq_pushed hπ hfib (density_of_top_square hvol hd)]

end Identification
end CYDistortion.Kummer
