module

public import MidpointLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Real Filter MeasureTheory
open scoped Topology BigOperators

namespace CYDistortion

/-- The density excess divided by the square of the class separation. -/
noncomputable def midpointQuotient {ι : Type*} [Fintype ι] (d : ℝ) (h : ι → ℝ) : ℝ :=
  ((∏ i, cosh (d * h i / 2)) - 1) / d^2

/-- An explicit uniform bound, including directions with zero first variation. -/
theorem midpointQuotient_bound {ι : Type*} [Fintype ι] {d M : ℝ}
    (h : ι → ℝ) (hd₀ : d ≠ 0) (hd₁ : |d| ≤ 1) (hM : ∀ i, |h i| ≤ M) :
    let A := (Fintype.card ι : ℝ) * M^2 / 8
    ‖midpointQuotient d h‖ ≤ A * exp A := by
  classical
  let A := (Fintype.card ι : ℝ) * M^2 / 8
  change ‖midpointQuotient d h‖ ≤ A * exp A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd₂ : d^2 ≤ 1 := (sq_le_one_iff_abs_le_one d).mpr hd₁
  have hdpos : 0 < d^2 := lt_of_le_of_ne (sq_nonneg d) (pow_ne_zero 2 hd₀).symm
  have hp : (∏ i, cosh (d * h i / 2)) ≤ exp (d^2 * A) := by
    calc
      (∏ i, cosh (d * h i / 2)) ≤ ∏ _i : ι, exp (d^2 * M^2 / 8) := by
        refine Finset.prod_le_prod (fun _ _ => (cosh_pos _).le) fun i _ => ?_
        refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
        have hi : (h i)^2 ≤ M^2 := sq_le_sq.mpr ((hM i).trans (le_abs_self _))
        nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg d)]
      _ = exp (d^2 * A) := by
        rw [← Real.exp_sum]
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]
        ring
  have hbase : 1 ≤ ∏ i, cosh (d * h i / 2) := Finset.one_le_prod fun _ _ => one_le_cosh _
  have hsec (z : ℝ) : exp z - 1 ≤ z * exp z := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add, neg_add_cancel, exp_zero] at he
    linarith
  have hdA : d^2 * A ≤ A := by simpa using mul_le_mul_of_nonneg_right hd₂ hA
  unfold midpointQuotient
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hbase) hdpos.le)]
  apply (div_le_iff₀ hdpos).mpr
  calc
    (∏ i, cosh (d * h i / 2)) - 1 ≤ exp (d^2 * A) - 1 := sub_le_sub_right hp 1
    _ ≤ d^2 * A * exp (d^2 * A) := hsec _
    _ ≤ d^2 * A * exp A :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hdA) (mul_nonneg hdpos.le hA)
    _ = A * exp A * d^2 := by ring

/-- Passage of the pointwise spectral expansion through the integral under an
integrable dominating function, for any measure. -/
theorem integrated_midpoint_of_dominated {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} (d : ℕ → ℝ) (h : ι → ℕ → X → ℝ) (v : ι → X → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hv : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => h i j x) atTop (𝓝 (v i x)))
    (hm : ∀ j, AEStronglyMeasurable (fun x => midpointQuotient (d j) (fun i => h i j x)) μ)
    (G : X → ℝ) (hG : Integrable G μ)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖midpointQuotient (d j) (fun i => h i j x)‖ ≤ G x) :
    Tendsto (fun j => ∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ) atTop
      (𝓝 ((∫ x, ∑ i, (v i x)^2 ∂μ) / 8)) := by
  rw [← integral_div]
  apply tendsto_integral_of_dominated_convergence G hm hG hbound
  filter_upwards [hv] with x hx
  exact midpoint_quadratic_limit d (fun i j => h i j x) (fun i => v i x) hd hd₀ hx

/-- The integrated quadratic limit for bounded measurable directions on a finite
measure space. The bound for the quotients is derived, rather than assumed. -/
theorem integrated_midpoint_quadratic_limit {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (d : ℕ → ℝ) (h : ι → ℕ → X → ℝ)
    (v : ι → X → ℝ) (M : ℝ) (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hd₁ : ∀ j, |d j| ≤ 1) (hm : ∀ i j, Measurable (h i j))
    (hM : ∀ j, ∀ᵐ x ∂μ, ∀ i, |h i j x| ≤ M)
    (hv : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => h i j x) atTop (𝓝 (v i x))) :
    Tendsto (fun j => ∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ) atTop
      (𝓝 ((∫ x, ∑ i, (v i x)^2 ∂μ) / 8)) := by
  let A := (Fintype.card ι : ℝ) * M^2 / 8
  refine integrated_midpoint_of_dominated d h v hd hd₀ hv ?_
    (fun _ => A * exp A) (integrable_const _) ?_
  · intro j
    have hf : Measurable (fun x => ∏ i, cosh (d j * h i j x / 2)) :=
      Finset.measurable_fun_prod Finset.univ fun i _ =>
        continuous_cosh.measurable.comp ((measurable_const.mul (hm i j)).div_const 2)
    exact ((hf.sub measurable_const).div_const _).aestronglyMeasurable
  · intro j
    filter_upwards [hM j] with x hx
    exact midpointQuotient_bound (fun i => h i j x) (hd₀ j) (hd₁ j) hx

end CYDistortion
