module
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace CYDistortion

/-- Trace of the two-level, determinant-one spectrum with block sizes k and l. -/
noncomputable def traceProfile (k l : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) * Real.exp t + (l : ℝ) * Real.exp (-(k : ℝ) * t / (l : ℝ))

private theorem exp_tangent (u t : ℝ) :
    Real.exp t * ((u - t) + 1) ≤ Real.exp u := by
  calc
    _ ≤ Real.exp t * Real.exp (u - t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem trace_block_tangent {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    (k : ℝ) * Real.exp t + Real.exp t * ((∑ i, a i) - (k : ℝ) * t)
      ≤ ∑ i, Real.exp (a i) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun i _ => exp_tangent (a i) t)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  linarith only [h]

private theorem split_trace_bound {k l : ℕ} (a : Fin k → ℝ) (b : Fin l → ℝ)
    (t u : ℝ) (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (center : (k : ℝ) * t + (l : ℝ) * u = 0)
    (slope : 0 ≤ (Real.exp t - Real.exp u) * ((∑ i, a i) - (k : ℝ) * t)) :
    (k : ℝ) * Real.exp t + (l : ℝ) * Real.exp u
      ≤ (∑ i, Real.exp (a i)) + (∑ j, Real.exp (b j)) := by
  have opposite : (∑ j, b j) - (l : ℝ) * u = -((∑ i, a i) - (k : ℝ) * t) := by
    linarith only [balance, center]
  have h₂ := trace_block_tangent b u
  rw [opposite] at h₂
  linarith only [trace_block_tangent a t, h₂, slope]

/-- Bounds for the forward and reverse traces when a block of logarithmic
eigenvalues crosses a threshold and the full log determinant vanishes. -/
theorem block_trace_bounds {k l : ℕ} (a : Fin k → ℝ) (b : Fin l → ℝ)
    {t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (cross : (k : ℝ) * t ≤ ∑ i, a i) :
    traceProfile k l t ≤ (∑ i, Real.exp (a i)) + (∑ j, Real.exp (b j)) ∧
    traceProfile k l (-t) ≤ (∑ i, Real.exp (-a i)) + (∑ j, Real.exp (-b j)) := by
  let u := -(k : ℝ) * t / (l : ℝ)
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have center : (k : ℝ) * t + (l : ℝ) * u = 0 := by
    dsimp [u]
    rw [mul_comm (l : ℝ), div_mul_cancel₀ _ hl'.ne']
    ring
  have hut : u ≤ t := by
    have hneg : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) ht) hl'.le
    exact hneg.trans ht
  have hx := Real.exp_le_exp.mpr hut
  have hy := Real.exp_le_exp.mpr (neg_le_neg hut)
  constructor
  · exact split_trace_bound a b t u balance center
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr cross))
  · have hneg := split_trace_bound (fun i => -a i) (fun j => -b j) (-t) (-u)
      (by simp only [Finset.sum_neg_distrib]; linarith only [balance])
      (by linarith only [center])
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) (by
        rw [Finset.sum_neg_distrib]; linarith only [cross]))
    have hu : -(k : ℝ) * (-t) / (l : ℝ) = -u := by dsimp [u]; ring
    simpa only [traceProfile, hu] using hneg

/-- A determinant-one spectrum has forward and reverse trace at least its dimension. -/
theorem balanced_trace_baseline {k l : ℕ} (a : Fin k → ℝ) (b : Fin l → ℝ)
    (balance : (∑ i, a i) + (∑ j, b j) = 0) :
    (k : ℝ) + l ≤ (∑ i, Real.exp (a i)) + (∑ j, Real.exp (b j)) ∧
    (k : ℝ) + l ≤ (∑ i, Real.exp (-a i)) + (∑ j, Real.exp (-b j)) := by
  constructor
  · simpa only [Real.exp_zero, mul_one] using
      split_trace_bound a b 0 0 balance (by simp) (by simp)
  · simpa only [Real.exp_zero, mul_one] using
      split_trace_bound (fun i => -a i) (fun j => -b j) 0 0
        (by simp only [Finset.sum_neg_distrib]; linarith only [balance]) (by simp) (by simp)

/-- The pointwise trace excess used in the volume bound is positive for each
nonzero threshold as soon as both blocks are nonempty. -/
theorem traceProfile_gt_dim {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {t : ℝ} (ht : t ≠ 0) : (k : ℝ) + l < traceProfile k l t := by
  let u := -(k : ℝ) * t / (l : ℝ)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have center : (k : ℝ) * t + (l : ℝ) * u = 0 := by
    dsimp [u]
    rw [mul_comm (l : ℝ), div_mul_cancel₀ _ hl'.ne']
    ring
  change _ < (k : ℝ) * Real.exp t + (l : ℝ) * Real.exp u
  linarith only [center, mul_lt_mul_of_pos_left (Real.add_one_lt_exp ht) hk',
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hl'.le]

/-- At the two-level model, the determinant condition and both trace bounds are exact. -/
theorem two_level_attainment {k l : ℕ} (hl : 0 < l) (t : ℝ) :
    let u := -(k : ℝ) * t / (l : ℝ)
    ((∑ _ : Fin k, t) + (∑ _ : Fin l, u) = 0) ∧
    ((∑ _ : Fin k, Real.exp t) + (∑ _ : Fin l, Real.exp u) = traceProfile k l t) ∧
    ((∑ _ : Fin k, Real.exp (-t)) + (∑ _ : Fin l, Real.exp (-u)) =
      traceProfile k l (-t)) := by
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    traceProfile]
  have hl' : (l : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl).ne'
  constructor
  · rw [mul_comm (l : ℝ), div_mul_cancel₀ _ hl']
    ring
  · constructor
    · trivial
    · have h : -(-(k : ℝ) * t / (l : ℝ)) = -(k : ℝ) * (-t) / (l : ℝ) := by ring
      rw [h]

end CYDistortion
