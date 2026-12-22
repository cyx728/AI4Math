module
public import ParallelForms
import all ParallelForms
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Bundle NormedSpace Filter
open scoped Manifold Bundle Topology
namespace CYDistortion

section Kernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "TM" => TangentSpace I (M := M)

/-- The kernel of a closed alternating form is involutive. The identity is
tested against any third field. The two sections need only be null locally. -/
theorem kernel_bracket_test (ω : (p : M) → TM p → TM p → ℝ)
    (hsk : ∀ p v w, ω p v w = -ω p w v)
    (X Y Z : (p : M) → TM p) (x : M)
    (hd : cartanThree (I := I) ω X Y Z x = 0)
    (hX : ∀ᶠ p in 𝓝 x, ∀ v, ω p (X p) v = 0)
    (hY : ∀ᶠ p in 𝓝 x, ∀ v, ω p (Y p) v = 0) :
    ω x (VectorField.mlieBracket I X Y x) (Z x) = 0 := by
  have h₁ : (fun p => ω p (Y p) (Z p)) =ᶠ[𝓝 x] fun _ => 0 :=
    hY.mono fun p h => h _
  have h₂ : (fun p => ω p (Z p) (X p)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hX] with p h
    rw [hsk, h, neg_zero]
  have h₃ : (fun p => ω p (X p) (Y p)) =ᶠ[𝓝 x] fun _ => 0 :=
    hX.mono fun p h => h _
  have h₄ (v) : ω x v (X x) = 0 := by rw [hsk, hX.self_of_nhds, neg_zero]
  have h₅ (v) : ω x v (Y x) = 0 := by rw [hsk, hY.self_of_nhds, neg_zero]
  have hz {f : M → ℝ} (hf : f =ᶠ[𝓝 x] fun _ => 0) (v : TM x) :
      (d% f x) v = 0 := by
    change (mfderiv I 𝓘(ℝ,ℝ) f x) v = (0 : ℝ)
    rw [hf.mfderiv_eq, mfderiv_const] <;> rfl
  unfold cartanThree at hd
  rw [hz h₁, hz h₂, hz h₃, h₄, h₅] at hd
  simpa using hd

end Kernel

/-- Density in a complex one-dimensional leaf chart. W parametrizes negative
lines by their graphs and u is the coefficient of the holomorphic volume.
No differential inequality for the density is assumed. -/
@[expose] noncomputable def leafDensity (W u : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖deriv W z / u z‖ ^ 2 / (1 - ‖W z‖ ^ 2)^3

/-- Maximum modulus applied to the holomorphic quotient, followed by strict
improvement of the denominator at any nonzero graph parameter. -/
theorem leaf_density_maximum {W u : ℂ → ℂ} (hW : AnalyticAt ℂ W 0)
    (hu : AnalyticAt ℂ u 0) (h₀ : W 0 = 0) (hu₀ : u 0 ≠ 0)
    (hm : IsLocalMax (leafDensity W u) 0) : deriv W 0 = 0 := by
  let f := fun z => deriv W z / u z
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ f z := by
    filter_upwards [hW.deriv.eventually_analyticAt, hu.eventually_analyticAt,
      hu.continuousAt.eventually_ne hu₀] with z hz hu' hz'
    exact hz.differentiableAt.div hu'.differentiableAt hz'
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖W z‖ < 1 :=
    hW.continuousAt.norm.eventually (gt_mem_nhds (by simp [h₀]))
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖^2 ≤ ‖f 0‖^2 * (1 - ‖W z‖^2)^3 := by
    filter_upwards [hm, hb] with z hm' hb'
    have hp : 0 < 1 - ‖W z‖^2 := by nlinarith [norm_nonneg (W z)]
    apply (div_le_iff₀ (pow_pos hp 3)).mp
    simpa [leafDensity, f, h₀] using hm'
  have he : IsLocalMax (norm ∘ f) 0 := by
    filter_upwards [hh,hb] with z hz hb'
    have hd : (1 - ‖W z‖^2)^3 ≤ 1 := by
      exact pow_le_one₀ (by nlinarith [norm_nonneg (W z)]) (sub_le_self _ (sq_nonneg _))
    change ‖f z‖ ≤ ‖f 0‖
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖f 0‖), norm_nonneg (f 0)]
  by_contra hn
  have hpos : 0 < ‖f 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hn hu₀))
  have hz : W =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    filter_upwards [hh, hb, Complex.norm_eventually_eq_of_isLocalMax hf he] with z hz hlt heq
    rw [heq] at hz
    by_contra hne
    have hlt₀ : 0 < 1 - ‖W z‖^2 := by nlinarith [norm_nonneg (W z)]
    have hlt₁ : 1 - ‖W z‖^2 < 1 := sub_lt_self _ (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hlt₂ := pow_lt_one₀ hlt₀.le hlt₁ (by decide : (3 : ℕ) ≠ 0)
    exact hz.not_gt (mul_lt_of_lt_one_right hpos hlt₂)
  apply hn
  simpa using hz.deriv_eq

end CYDistortion
