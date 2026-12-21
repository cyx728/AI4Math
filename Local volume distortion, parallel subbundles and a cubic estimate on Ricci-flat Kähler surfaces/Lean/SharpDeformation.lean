module

public import PotentialObstruction
public import SharpCurve
public import SplitPencil
public import SplitRicci
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

public section

section UniformSplit

open MeasureTheory Filter
open scoped Topology
namespace CYDistortion

section Fibre
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Compare the intrinsic determinant model with the formula using projections.
This equality also makes uniform estimates independent of local frames. -/
theorem rescale_apply_projections (P : Submodule ℂ W) (a b : ℝ) (v : W) :
    orthogonalRescale P a b v = a • P.starProjection v + b • Pᗮ.starProjection v := by
  let p : P := ⟨_, P.starProjection_apply_mem v⟩
  let q : Pᗮ := ⟨_, Pᗮ.starProjection_apply_mem v⟩
  have hs : (p : W) + (q : W) = v := P.starProjection_add_starProjection_orthogonal v
  calc
    _ = orthogonalRescale P a b ((p : W) + (q : W)) := by rw [hs]
    _ = (a : ℂ) • (p : W) + (b : ℂ) • (q : W) := by
      rw [map_add, orthogonalRescale_on_plane, orthogonalRescale_on_complement]
    _ = _ := by rw [Complex.coe_smul, Complex.coe_smul]

/-- An operator estimate uniform in both the subspace and the ambient fibre. -/
theorem rescale_uniform_bound (P : Submodule ℂ W) (a b : ℝ) (v : W) :
    ‖orthogonalRescale P a b v - v‖ ≤ (|a-1| + |b-1|) * ‖v‖ := by
  have h : orthogonalRescale P a b v - v =
      (a-1) • P.starProjection v + (b-1) • Pᗮ.starProjection v := by
    rw [rescale_apply_projections, sub_smul, sub_smul, one_smul, one_smul,
        Submodule.starProjection_orthogonal_val]
    abel
  rw [h, add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le v) (abs_nonneg _))

end Fibre

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, FiniteDimensional ℂ (V x)]

/-- In every uniform operator neighbourhood of the background metric, a
strictly positive threshold and an explicit split deformation attain the bound.
The threshold can be required to lie in an arbitrarily small interval. -/
theorem nearby_exact_fibre_attainment {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (P : (x : X) → Submodule ℂ (V x))
    (hP : ∀ x, Module.finrank ℂ (P x) = k) (hQ : ∀ x, Module.finrank ℂ (P x)ᗮ = l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      let A := fun x => orthogonalRescale (P x) (Real.exp r) (Real.exp (-(k : ℝ)*r/l))
      let E := planeDistortionEvent A k r
      let B := (∫ x, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A x)).re ∂μ)
        - 2 ^ (k+l)
      (∀ x v, ‖A x v - v‖ ≤ ε * ‖v‖) ∧ (∀ x, (A x).det = 1) ∧
        E = Set.univ ∧ 0 < B ∧ (mixedProfile k l 1 r - 2 ^ (k+l)) * μ.real E / B = 1 := by
  let f := fun r : ℝ => |Real.exp r - 1| + |Real.exp (-(k : ℝ)*r/l) - 1|
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < ε := by simpa [f] using hε
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r < ε := nhdsWithin_le_nhds (hc.continuousAt.eventually
    (gt_mem_nhds h₀))
  have hrange : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε := nhdsWithin_le_nhds (gt_mem_nhds hε)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrε, hfr⟩ := (hpos.and (hrange.and hsmall)).exists
  refine ⟨r, hr, hrε, ?_, split_curve_attains_midpoint μ hk hl P hP hQ hr⟩
  intro x v
  exact (rescale_uniform_bound (P x) _ _ v).trans (mul_le_mul_of_nonneg_right hfr.le (norm_nonneg _))

end CYDistortion

end UniformSplit

section SplitPotential

namespace CYDistortion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [Nonempty M] [CompactSpace M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

/-- For a split deformation growing on a nonzero complex subspace at every
point, the metric difference cannot be a global potential. The map e changes
from the chosen chart coordinates to the Hermitian fibre at each base point.
The positive complex direction is constructed in the proof. -/
theorem split_metric_has_no_global_potential
    (P : (p : M) → Submodule ℂ (V p)) (hP : ∀ p, 0 < Module.finrank ℂ (P p))
    (e : (p : M) → F ≃ₗ[ℂ] V p) {a : ℝ} (ha : 1 < a) (b : ℝ) :
    ¬ ∃ f : M → ℝ, Continuous f ∧ ∀ (p : M) (v : F),
      (inner ℂ (orthogonalRescale (P p) a b (e p v)) (e p v)).re - ‖e p v‖^2 =
        chartLeviDiagonal f p v := by
  apply no_global_levi_potential
  intro p
  have : Nontrivial (P p) := Module.nontrivial_of_finrank_pos (hP p)
  obtain ⟨z,hz⟩ := exists_ne (0 : P p)
  have hz' : (z : V p) ≠ 0 := fun h => hz (Subtype.ext h)
  refine ⟨(e p).symm z, ?_⟩
  rw [LinearEquiv.apply_symm_apply, orthogonalRescale_on_plane, inner_smul_left]
  have hs : (inner ℂ (z : V p) (z : V p)).re = ‖(z : V p)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (z : V p)).symm
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hs]
  exact sub_pos.mpr (lt_mul_of_one_lt_left (sq_pos_of_pos (norm_pos_iff.mpr hz')) ha)

end CYDistortion

end SplitPotential

section ForwardCurve

open MeasureTheory
namespace CYDistortion

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

/-- The same r realizes all four properties: uniform closeness, equal Gram
determinants in all frames, separation modulo global potentials, and exact
attainment in the integrated plane-distortion inequality. -/
theorem nearby_split_curve {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (P : (p : M) → Submodule ℂ (V p))
    (hP : ∀ p, Module.finrank ℂ (P p) = k) (hQ : ∀ p, Module.finrank ℂ (P p)ᗮ = l)
    (e : (p : M) → F ≃ₗ[ℂ] V p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧
      let A := fun p => orthogonalRescale (P p) (Real.exp r) (Real.exp (-(k : ℝ)*r/l))
      let E := planeDistortionEvent A k r
      let B := (∫ p, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A p)).re ∂μ)
        - 2 ^ (k+l)
      (∀ p v, ‖A p v - v‖ ≤ ε * ‖v‖) ∧
      (∀ p (u : F ≃ₗ[ℂ] V p), (frameGram u (A p)).det = (frameGram u LinearMap.id).det) ∧
      (¬ ∃ f : M → ℝ, Continuous f ∧ ∀ (p : M) (v : F),
        (inner ℂ (A p (e p v)) (e p v)).re - ‖e p v‖^2 = chartLeviDiagonal f p v) ∧
      E = Set.univ ∧ 0 < B ∧ (mixedProfile k l 1 r - 2 ^ (k+l)) * μ.real E / B = 1 := by
  obtain ⟨r,hr,hsmall,hclose,hd,hrest⟩ := nearby_exact_fibre_attainment μ hk hl P hP hQ hε
  refine ⟨r,hr,hsmall,hclose,?_,?_,hrest⟩
  · intro p u
    rw [frameGram_det, hd p, mul_one]
  · exact split_metric_has_no_global_potential P (fun p => (hP p).symm ▸ hk)
      e (Real.one_lt_exp_iff.mpr hr) _

end CYDistortion

end ForwardCurve
