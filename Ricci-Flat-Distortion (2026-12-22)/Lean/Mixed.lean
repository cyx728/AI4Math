module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

public section

/-!
# Mixed volumes and the stretching of complex planes

The variables in each block are logarithms of relative eigenvalues. A zero
sum represents equality of the two volume forms. The parameter `s` selects
the density of the mixed volume polynomial at a positive real argument.
-/

open BigOperators Real

namespace CYDistortion

noncomputable section

/-- Relative volume of a sum of forms, in a diagonal basis. -/
@[expose] def mixedDensity {k l : ℕ} (s : ℝ) (a : Fin k → ℝ) (b : Fin l → ℝ) : ℝ :=
  (∏ i, (1 + s * exp (a i))) * ∏ j, (1 + s * exp (b j))

/-- The volume density at the extremal spectrum with two constant blocks. -/
@[expose] def mixedProfile (k l : ℕ) (s t : ℝ) : ℝ :=
  (1 + s * exp t) ^ k * (1 + s * exp (-(k : ℝ) * t / l)) ^ l

private def slope (s a : ℝ) : ℝ := s * exp a / (1 + s * exp a)

private lemma slope_mono {s a b : ℝ} (hs : 0 ≤ s) (hab : a ≤ b) :
    slope s a ≤ slope s b := by
  have ha : 0 ≤ s * exp a := mul_nonneg hs (exp_pos a).le
  have hb : 0 ≤ s * exp b := mul_nonneg hs (exp_pos b).le
  have hab' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hab) hs
  unfold slope
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The supporting exponential to the factor `1 + s * exp x` at `a`. -/
private lemma factor_tangent {s : ℝ} (hs : 0 ≤ s) (a x : ℝ) :
    (1 + s * exp a) * exp (slope s a * (x - a)) ≤ 1 + s * exp x := by
  have h : 0 ≤ s * exp a := mul_nonneg hs (exp_pos _).le
  have hpos : 0 < 1 + s * exp a := by linarith
  have hw : 0 ≤ slope s a := div_nonneg h hpos.le
  have hw₁ : 0 ≤ 1 - slope s a := by
    unfold slope
    exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have hj := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (x-a)) hw₁ hw
    (show 1 - slope s a + slope s a = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hj
  have hscaled := mul_le_mul_of_nonneg_left hj hpos.le
  have hc : (1 + s * exp a) * slope s a = s * exp a := by
    unfold slope
    field_simp
  have hex : exp a * exp (x-a) = exp x := by
    rw [← exp_add]
    congr 1
    ring
  nlinarith only [hscaled, hc, congrArg (fun z : ℝ => z * exp (x-a)) hc,
    congrArg (fun z : ℝ => s*z) hex]

private lemma block_tangent {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (a : Fin k → ℝ) (v : ℝ) :
    (1 + s * exp v) ^ k * exp (slope s v * ((∑ i, a i) - k * v)) ≤
      ∏ i, (1 + s * exp (a i)) := by
  have hpos : 0 ≤ 1 + s * exp v := by positivity
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => (1 + s * exp v) * exp (slope s v * (a i - v)))
    (g := fun i => 1 + s * exp (a i))
    (fun i _ => mul_nonneg hpos (exp_pos _).le) (fun i _ => factor_tangent hs v (a i))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  simpa using h

/-- Sharp pointwise estimate for any two blocks with zero total log volume. -/
theorem mixedDensity_ge_profile {k l : ℕ} (hl : 0 < l) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (a : Fin k → ℝ) (b : Fin l → ℝ)
    (hvol : (∑ i, a i) + (∑ j, b j) = 0)
    (hstretch : (k : ℝ) * t ≤ ∑ i, a i) :
    mixedProfile k l s t ≤ mixedDensity s a b := by
  let v : ℝ := -(k : ℝ) * t / l
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hv : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) ht) hl'.le
  have hlv : (l : ℝ) * v = -(k : ℝ) * t := by dsimp [v]; field_simp
  have hsl := slope_mono hs (hv.trans ht)
  have hsum : 0 ≤ slope s t * ((∑ i, a i) - k*t) +
      slope s v * ((∑ j, b j) - l*v) := by
    have hrest : (∑ j, b j) - l*v = -((∑ i, a i) - k*t) := by linarith
    rw [hrest]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsl) (sub_nonneg.mpr hstretch)]
  have hprod := mul_le_mul (block_tangent hs a t) (block_tangent hs b v)
    (by positivity) (Finset.prod_nonneg (fun i _ => by positivity))
  let base : ℝ := (1 + s * exp t) ^ k * (1 + s * exp v) ^ l
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  change base ≤ _
  calc
    base ≤ base * exp (slope s t * ((∑ i, a i) - k*t) +
        slope s v * ((∑ j, b j) - l*v)) :=
      le_mul_of_one_le_right hbase (Real.one_le_exp hsum)
    _ ≤ mixedDensity s a b := by
      rw [exp_add]
      exact (mul_mul_mul_comm _ _ _ _).le.trans hprod

/-- Without a stretching threshold, equality of volume forms gives this baseline. -/
theorem mixedDensity_baseline {k l : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (a : Fin k → ℝ) (b : Fin l → ℝ) (hvol : (∑ i, a i) + (∑ j, b j) = 0) :
    (1 + s) ^ (k+l) ≤ mixedDensity s a b := by
  have hprod := mul_le_mul (block_tangent hs a 0) (block_tangent hs b 0)
    (by positivity) (Finset.prod_nonneg (fun i _ => by positivity))
  simp only [exp_zero, mul_one, mul_zero, sub_zero] at hprod
  have hsum : slope s 0 * (∑ i, a i) + slope s 0 * (∑ j, b j) = 0 := by
    rw [← mul_add, hvol, mul_zero]
  calc
    (1 + s) ^ (k+l) = (1+s)^k * (1+s)^l *
        (exp (slope s 0 * (∑ i, a i)) * exp (slope s 0 * (∑ j, b j))) := by
      rw [← exp_add, hsum, exp_zero, mul_one, pow_add]
    _ ≤ mixedDensity s a b := by
      exact (mul_mul_mul_comm _ _ _ _).le.trans hprod

/-- Both the threshold and its density are attained on the same constant
spectrum. Flat complex tori realize these numbers as metric eigenvalues. -/
theorem two_level_mixed_attainment (k l : ℕ) (hl : 0 < l) (s t : ℝ) :
    let a : Fin k → ℝ := fun _ => t
    let b : Fin l → ℝ := fun _ => -(k : ℝ) * t / l
    ((∑ i, a i) + (∑ j, b j) = 0) ∧
    ((∑ i, a i) = k * t) ∧
      mixedDensity s a b = mixedProfile k l s t := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  dsimp only
  simp [mixedDensity, mixedProfile]
  field_simp
  ring

private lemma block_reciprocal {k : ℕ} (a : Fin k → ℝ) :
    (∏ i, (1 + exp (-a i))) = exp (-(∑ i, a i)) * ∏ i, (1 + exp (a i)) := by
  calc
    _ = ∏ i, (exp (-a i) * (1 + exp (a i))) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [mul_add, mul_one, ← exp_add, neg_add_cancel, exp_zero, add_comm]
    _ = _ := by rw [Finset.prod_mul_distrib, ← exp_sum, Finset.sum_neg_distrib]

/-- At the midpoint, exchanging the two metrics preserves the volume density. -/
theorem midpoint_reciprocal {k l : ℕ} (a : Fin k → ℝ) (b : Fin l → ℝ)
    (hvol : (∑ i, a i) + (∑ j, b j) = 0) :
    mixedDensity 1 (fun i => -a i) (fun j => -b j) = mixedDensity 1 a b := by
  simp only [mixedDensity, one_mul, block_reciprocal]
  rw [mul_mul_mul_comm, ← exp_add, ← neg_add, hvol, neg_zero, exp_zero, one_mul]

end

end CYDistortion
