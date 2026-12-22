module
public import MetricIdentification
import all PotentialObstruction
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

public section
open Filter MeasureTheory
open scoped Topology
namespace CYDistortion

/-- Germ regularity sufficient for linearity of the second directional derivative. -/
def LineRegular (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in 𝓝 (0:ℝ), DifferentiableAt ℝ f x) ∧ DifferentiableAt ℝ (deriv f) 0

private theorem line_add {f g : ℝ → ℝ} (hf : LineRegular f) (hg : LineRegular g) :
    LineRegular (f+g) ∧ deriv (deriv (f+g)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have h : deriv (f+g) =ᶠ[𝓝 (0:ℝ)] deriv f + deriv g := by
    filter_upwards [hf.1,hg.1] with x hx hy
    exact deriv_add hx hy
  exact ⟨⟨(hf.1.and hg.1).mono fun _ e => e.1.add e.2,
    (hf.2.add hg.2).congr_of_eventuallyEq h⟩, h.deriv_eq.trans (deriv_add hf.2 hg.2)⟩

private theorem line_scale {f : ℝ → ℝ} (hf : LineRegular f) (c : ℝ) :
    LineRegular (fun x => c*f x) ∧
      deriv (deriv (fun x => c*f x)) 0 = c * deriv (deriv f) 0 := by
  have h : deriv (fun x => c*f x) = fun x => c*deriv f x := by
    funext x
    exact deriv_const_mul_field c
  constructor
  · refine ⟨hf.1.mono (fun x hx => hx.const_mul c),?_⟩
    rw [h]
    exact hf.2.const_mul c
  · rw [h,deriv_const_mul_field]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M]

/-- The subspace of diagonals of global potentials in the chosen chart system.
This definition does not assert any cohomological isomorphism. -/
@[expose] def potentialSpace (F M : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace F M] : Submodule ℝ (M → F → ℝ) where
  carrier := {A | ∃ f : M → ℝ, Continuous f ∧ (∀ p (v : F), LineRegular (f ∘ chartLine p v)) ∧
    ∀ p v, A p v = chartLeviDiagonal f p v}
  zero_mem' := by
    refine ⟨fun _ => 0,continuous_const,?_,?_⟩
    · intro p v
      simp [LineRegular,Function.comp_def]
    · intro p v
      simp [chartLeviDiagonal,Function.comp_def]
  add_mem' := by
    rintro A B ⟨f,hf,hr,he⟩ ⟨g,hg,hs,hg'⟩
    refine ⟨f+g,hf.add hg,fun p v => (line_add (hr p v) (hs p v)).1,?_⟩
    intro p v
    rw [Pi.add_apply,Pi.add_apply,he,hg']
    unfold chartLeviDiagonal
    have h (z : F) : deriv (deriv ((f+g) ∘ chartLine p z)) 0 =
        deriv (deriv (f ∘ chartLine p z)) 0 + deriv (deriv (g ∘ chartLine p z)) 0 :=
      (line_add (hr p z) (hs p z)).2
    rw [h,h]
    abel
  smul_mem' := by
    rintro c A ⟨f,hf,hr,he⟩
    refine ⟨fun x => c*f x,continuous_const.mul hf,fun p v => (line_scale (hr p v) c).1,?_⟩
    intro p v
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,he]
    unfold chartLeviDiagonal
    have h (z : F) : deriv (deriv ((fun x => c*f x) ∘ chartLine p z)) 0 =
        c * deriv (deriv (f ∘ chartLine p z)) 0 := (line_scale (hr p z) c).2
    rw [h,h,mul_add]

/-- Separation in an explicit vector space quotient by global Levi diagonals. -/
theorem different_potential_classes {A B : M → F → ℝ}
    (hne : ¬ ∃ f : M → ℝ, Continuous f ∧ ∀ p v, A p v - B p v = chartLeviDiagonal f p v) :
    (potentialSpace F M).mkQ A ≠ (potentialSpace F M).mkQ B := by
  intro he
  have h := (Submodule.Quotient.eq (potentialSpace F M)).mp he
  change ∃ f : M → ℝ, Continuous f ∧ (∀ p (v : F), LineRegular (f ∘ chartLine p v)) ∧
      ∀ p v, A p v - B p v = chartLeviDiagonal f p v at h
  obtain ⟨f,hf,_,hf'⟩ := h
  exact hne ⟨f,hf,hf'⟩

variable {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

@[expose] noncomputable def splitDiagonal (P : ∀ p, Submodule ℂ (V p))
    (u : ∀ p, F ≃ₗ[ℂ] V p) (a b : ℝ) (p : M) (v : F) : ℝ :=
  (inner ℂ (orthogonalRescale (P p) a b (u p v)) (u p v)).re

theorem split_diagonal_identity (P : ∀ p, Submodule ℂ (V p)) (u : ∀ p, F ≃ₗ[ℂ] V p) :
    splitDiagonal P u 1 1 = fun p v => ‖u p v‖^2 := by
  funext p v
  unfold splitDiagonal
  rw [rescale_apply_projections, Submodule.starProjection_orthogonal_val,
    one_smul, one_smul, add_sub_cancel]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u p v)).symm

/-- The two-dimensional pencil converges in any linear coordinates of this
quotient. The coordinate map need not be assumed continuous. -/
theorem split_periods_tendsto {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (π : ((M → F → ℝ) ⧸ potentialSpace F M) →ₗ[ℝ] C)
    (P : ∀ p, Submodule ℂ (V p)) (u : ∀ p, F ≃ₗ[ℂ] V p) (k l : ℕ) :
    Tendsto (fun r : ℝ => π ((potentialSpace F M).mkQ
      (splitDiagonal P u (Real.exp r) (Real.exp (-(k:ℝ)*r/l))))) (𝓝 0)
      (𝓝 (π ((potentialSpace F M).mkQ (fun p v => ‖u p v‖^2)))) := by
  let H : M → F → ℝ := fun p v => (inner ℂ ((P p).starProjection (u p v)) (u p v)).re
  let K : M → F → ℝ := fun p v => (inner ℂ ((P p)ᗮ.starProjection (u p v)) (u p v)).re
  have h (a b : ℝ) : splitDiagonal P u a b = a • H + b • K := by
    funext p v
    have hr (c : ℝ) (w : V p) :
        (inner ℂ (c • w) (u p v)).re = c * (inner ℂ w (u p v)).re := by
      rw [← Complex.coe_smul, inner_smul_left]
      simp
    simp [splitDiagonal,rescale_apply_projections,inner_add_left,hr,H,K]
  let L := π.comp (potentialSpace F M).mkQ
  have hc : Continuous (fun r : ℝ => Real.exp r • L H +
      Real.exp (-(k:ℝ)*r/l) • L K) := by fun_prop
  rw [← split_diagonal_identity P u]
  simp_rw [h,map_add,map_smul]
  simpa [L] using hc.tendsto 0

end CYDistortion
