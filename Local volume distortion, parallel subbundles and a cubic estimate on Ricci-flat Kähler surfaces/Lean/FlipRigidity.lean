module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public section
open Bundle NormedSpace
open scoped Manifold Topology Bundle

namespace CYDistortion

section Fibre

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The signed spectral operator, equal to +1 and -1 on the two blocks. -/
noncomputable def signedSpectrum (a b : ℝ) (T : Module.End ℝ E) : Module.End ℝ E :=
  (2 / (a - b)) • T + (-(a + b) / (a - b)) • LinearMap.id

/-- The annihilating polynomial (T-aI)(T-bI)=0 produces the two
eigencomponents without assuming a prior eigenspace splitting. -/
theorem split_of_two_roots {a b : ℝ} (hab : a ≠ b) (T : Module.End ℝ E)
    (hpoly : ∀ v, T (T v - b • v) - a • (T v - b • v) = 0) (v : E) :
    ∃ p q, v = p + q ∧ T p = a • p ∧ T q = b • q := by
  let p := (a-b)⁻¹ • (T v - b • v)
  have hp : T p = a • p := by
    dsimp only [p]
    rw [map_smul, sub_eq_zero.mp (hpoly v), smul_comm (a-b)⁻¹ a]
  have hscale : (a-b) • p = T v - b • v := by
    dsimp only [p]
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hab), one_smul]
  have hT : T v = (a-b) • p + b • v := by rw [hscale, sub_add_cancel]
  refine ⟨p, v-p, by abel, hp, ?_⟩
  rw [map_sub, hp, hT, sub_smul, smul_sub]
  abel

theorem signedSpectrum_on_blocks {a b : ℝ} (hab : a ≠ b) (T : Module.End ℝ E) :
    (∀ v, T v = a • v → signedSpectrum a b T v = v) ∧
    (∀ v, T v = b • v → signedSpectrum a b T v = -v) := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  constructor
  · intro v hv
    simp only [signedSpectrum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hv, smul_smul, ← add_smul]
    have hs : 2 / (a-b) * a + -(a+b)/(a-b) = 1 := by field_simp; ring
    rw [hs, one_smul]
  · intro v hv
    simp only [signedSpectrum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hv, smul_smul, ← add_smul]
    have hs : 2 / (a-b) * b + -(a+b)/(a-b) = -1 := by field_simp; ring
    rw [hs, neg_one_smul]

/-- The product with the original complex structure recovers the negative
spectral sign, so its invariant blocks are exactly the two spectral blocks. -/
theorem original_times_flip (a b : ℝ) (T J : Module.End ℝ E)
    (hJ : ∀ v, J (J v) = -v) (v : E) :
    J ((J.comp (signedSpectrum a b T)) v) = -signedSpectrum a b T v :=
  hJ _

/-- Inverting the affine change of endomorphism turns any sign eigensection
back into an eigensection of the original Hermitian operator. -/
theorem spectral_value_of_signed_eigenvector {a b : ℝ} (hab : a ≠ b)
    (T : Module.End ℝ E) (v : E) (c : ℝ) (hc : signedSpectrum a b T v = c • v) :
    T v = ((a-b)/2*c + (a+b)/2) • v := by
  have h₁ : (a-b)/2*(2/(a-b)) = 1 := by field_simp [sub_ne_zero.mpr hab]
  have h₂ : (a-b)/2*(-(a+b)/(a-b)) + (a+b)/2 = 0 := by
    field_simp [sub_ne_zero.mpr hab]; ring
  calc
    T v = ((a-b)/2) • signedSpectrum a b T v + ((a+b)/2) • v := by
      simp only [signedSpectrum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_add, smul_smul, add_assoc, ← add_smul, h₁, h₂, one_smul, zero_smul, add_zero]
    _ = _ := by rw [hc, smul_smul, add_smul]

/-- A commuting complex structure composed with the spectral sign is again a
complex structure, orthogonal for the original bilinear metric. -/
theorem orthogonal_flipped_complex_structure {a b : ℝ} (hab : a ≠ b)
    (T J : Module.End ℝ E) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hpoly : ∀ v, T (T v - b • v) - a • (T v - b • v) = 0)
    (hself : ∀ v w, g (T v) w = g v (T w))
    (hcomm : ∀ v, T (J v) = J (T v))
    (hJ : ∀ v, J (J v) = -v) (horth : ∀ v w, g (J v) (J w) = g v w) :
    let R := signedSpectrum a b T
    let L := J.comp R
    (∀ v, L (L v) = -v) ∧ (∀ v w, g (L v) (L w) = g v w) := by
  let R := signedSpectrum a b T
  change (∀ v, J (R (J (R v))) = -v) ∧ (∀ v w, g (J (R v)) (J (R w)) = g v w)
  have hblocks := signedSpectrum_on_blocks hab T
  have hR (v : E) : R (R v) = v := by
    obtain ⟨p, q, hv, hp, hq⟩ := split_of_two_roots hab T hpoly v
    rw [hv, map_add, hblocks.1 p hp, hblocks.2 q hq, map_add, map_neg,
      hblocks.1 p hp, hblocks.2 q hq, neg_neg]
  have hRJ (v : E) : R (J v) = J (R v) := by
    simp [R, signedSpectrum, hcomm, map_add]
  have hRadj (v w : E) : g (R v) w = g v (R w) := by
    simp [R, signedSpectrum, map_add, hself]
  constructor
  · intro v
    rw [hRJ, hR, hJ]
  · intro v w
    rw [horth, hRadj, hR]

end Fibre

section Exterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fundamental two-form of the flipped structure in real coordinates. -/
noncomputable def flippedTwoForm (a b : ℝ) (ω η : E → E [⋀^Fin 2]→L[ℝ] ℝ) :
    E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  (2 / (a-b)) • η + (-(a+b) / (a-b)) • ω

theorem flippedTwoForm_closed_at (a b : ℝ) (ω η : E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (x : E) (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x)
    (hdω : extDeriv ω x = 0) (hdη : extDeriv η x = 0) :
    extDeriv (flippedTwoForm a b ω η) x = 0 := by
  unfold flippedTwoForm
  rw [extDeriv_add (hη.const_smul _) (hω.const_smul _), extDeriv_smul,
      extDeriv_smul, hdω, hdη, smul_zero, smul_zero, add_zero]

/-- The explicitly closed linear combination really represents the metric
paired with the flipped complex structure, in each chart fibre. -/
theorem flippedTwoForm_is_fundamental (a b : ℝ) (ω η : E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (x : E) (T J : Module.End ℝ E) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ v w, ω x ![v,w] = g (J v) w)
    (hη : ∀ v w, η x ![v,w] = g (J (T v)) w) (v w : E) :
    flippedTwoForm a b ω η x ![v,w] = g (J (signedSpectrum a b T v)) w := by
  simp [flippedTwoForm, signedSpectrum, hω, hη, map_add]

end Exterior

section Connection

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Connection-level characterization of a smooth parallel endomorphism:
it acts on differentiable sections and commutes with covariant differentiation. -/
def IsParallelEndomorphism (cov : CovariantDerivative I F V)
    (J : ∀ x, Module.End ℝ (V x)) : Prop :=
  ∀ (σ : ∀ x, V x) (x : M), MDiffAt (T% σ) x →
    MDiffAt (T% (fun y => J y (σ y))) x ∧
    ∀ v, cov (fun y => J y (σ y)) x v = J x (cov σ x v)

/-- If two endomorphisms are parallel, local eigensections of their product
remain in the same eigenspace after covariant differentiation in any direction.
For the Kähler flip one takes the product of J with the Sekigawa-parallel J'. -/
theorem covariantDerivative_preserves_product_eigenspaces (cov : CovariantDerivative I F V)
    (J L : ∀ x, Module.End ℝ (V x))
    (hJ : IsParallelEndomorphism cov J) (hL : IsParallelEndomorphism cov L)
    (σ : ∀ x, V x) (x : M) (hσ : MDiffAt (T% σ) x) (c : ℝ)
    (heig : ∀ᶠ y in 𝓝 x, J y (L y (σ y)) = c • σ y) (v : TangentSpace I x) :
    J x (L x (cov σ x v)) = c • cov σ x v := by
  have h₁ := hL σ x hσ
  have h₂ := hJ (fun y => L y (σ y)) x h₁.1
  have hσ' : MDiffAt (T% (c • σ)) x :=
    (mdifferentiableAt_const (c := c)).smul_section hσ
  have hc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    h₂.1 hσ' Filter.univ_mem heig
  calc
    J x (L x (cov σ x v)) = cov (fun y => J y (L y (σ y))) x v := by rw [h₂.2, h₁.2]
    _ = cov (c • σ) x v := by rw [hc]
    _ = c • cov σ x v := by rw [cov.isCovariantDerivativeOnUniv.smul_const c hσ]; rfl

/-- Once both Kähler structures are parallel, a local section in the
original a-eigenbundle has covariant derivative in that same eigenbundle. -/
theorem covariantDerivative_preserves_first_block (cov : CovariantDerivative I F V)
    {a b : ℝ} (hab : a ≠ b) (T J : ∀ x, Module.End ℝ (V x))
    (hJJ : ∀ y w, J y (J y w) = -w)
    (hJ : IsParallelEndomorphism cov J)
    (hL : IsParallelEndomorphism cov (fun y => (J y).comp (signedSpectrum a b (T y))))
    (σ : ∀ x, V x) (x : M) (hσ : MDiffAt (T% σ) x)
    (hσa : ∀ᶠ y in 𝓝 x, T y (σ y) = a • σ y) (v : TangentSpace I x) :
    T x (cov σ x v) = a • cov σ x v := by
  let L := fun y => (J y).comp (signedSpectrum a b (T y))
  have hnear : ∀ᶠ y in 𝓝 x, J y (L y (σ y)) = (-1 : ℝ) • σ y := by
    filter_upwards [hσa] with y hy
    change J y (J y (signedSpectrum a b (T y) (σ y))) = _
    rw [hJJ, (signedSpectrum_on_blocks hab (T y)).1 _ hy, neg_one_smul]
  have hd := covariantDerivative_preserves_product_eigenspaces cov J L hJ hL σ x hσ
    (-1) hnear v
  change J x (J x (signedSpectrum a b (T x) (cov σ x v))) = _ at hd
  rw [hJJ, neg_one_smul, neg_inj] at hd
  have h := spectral_value_of_signed_eigenvector hab (T x) (cov σ x v) 1
    (by simpa only [one_smul] using hd)
  have hc : (a-b)/2*1+(a+b)/2 = a := by ring
  rwa [hc] at h

end Connection
end CYDistortion

