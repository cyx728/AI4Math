module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open Filter Real
open scoped Topology BigOperators

namespace CYDistortion

/-- A single factor in the midpoint volume has a removable second-order quotient.
The moving coefficient may vanish at arbitrarily many terms. -/
theorem cosh_half_quadratic_limit (d h : ℕ → ℝ) (v : ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hh : Tendsto h atTop (𝓝 v)) :
    Tendsto (fun j => (cosh (d j * h j / 2) - 1) / (d j)^2)
      atTop (𝓝 (v^2 / 8)) := by
  let z := fun j => d j * h j / 4
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa [z] using (hd.mul hh).div_const 4
  have hc : ContinuousAt (dslope sinh 0) 0 :=
    continuousAt_dslope_same.mpr (hasDerivAt_sinh 0).differentiableAt
  have hslope : Tendsto (fun j => dslope sinh 0 (z j)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, dslope_same, Real.deriv_sinh, cosh_zero]
      using hc.tendsto.comp hz
  have hrewrite (j : ℕ) :
      (cosh (d j * h j / 2) - 1) / (d j)^2 =
        (h j * dslope sinh 0 (z j))^2 / 8 := by
    have hs : sinh (z j) = z j * dslope sinh 0 (z j) := by
      simpa only [sub_zero, sinh_zero, smul_eq_mul] using (sub_smul_dslope sinh 0 (z j)).symm
    have hcosh : cosh (d j * h j / 2) - 1 = 2 * sinh (z j)^2 := by
      rw [show d j * h j / 2 = 2 * z j by dsimp only [z]; ring, cosh_two_mul]
      linarith [cosh_sq_sub_sinh_sq (z j)]
    rw [hcosh, hs]
    dsimp only [z]
    field_simp [hd₀ j]
    ring
  simp_rw [hrewrite]
  simpa only [mul_one] using ((hh.mul hslope).pow 2).div_const 8

/-- Exact quadratic coefficient for a finite product of midpoint factors. -/
theorem midpoint_quadratic_limit {ι : Type*} [Fintype ι]
    (d : ℕ → ℝ) (h : ι → ℕ → ℝ) (v : ι → ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hh : ∀ i, Tendsto (h i) atTop (𝓝 (v i))) :
    Tendsto (fun j => ((∏ i, cosh (d j * h i j / 2)) - 1) / (d j)^2)
      atTop (𝓝 ((∑ i, (v i)^2) / 8)) := by
  classical
  have hfin (S : Finset ι) :
      Tendsto (fun j => ((∏ i ∈ S, cosh (d j * h i j / 2)) - 1) / (d j)^2)
        atTop (𝓝 ((∑ i ∈ S, (v i)^2) / 8)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hx : Tendsto (fun j => d j * h a j / 2) atTop (𝓝 0) := by
        simpa using (hd.mul (hh a)).div_const 2
      have hc : Tendsto (fun j => cosh (d j * h a j / 2)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, cosh_zero] using (continuous_cosh.tendsto 0).comp hx
      have hsingle := cosh_half_quadratic_limit d (h a) (v a) hd hd₀ (hh a)
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      have hexpand (x y r : ℝ) : (x * y - 1) / r = x * ((y - 1) / r) + (x - 1) / r := by
        ring
      simp_rw [hexpand]
      rw [show ((v a)^2 + ∑ i ∈ S, (v i)^2) / 8 =
        1 * ((∑ i ∈ S, (v i)^2) / 8) + (v a)^2 / 8 by ring]
      exact (hc.mul ih).add hsingle
  exact hfin Finset.univ

end CYDistortion
