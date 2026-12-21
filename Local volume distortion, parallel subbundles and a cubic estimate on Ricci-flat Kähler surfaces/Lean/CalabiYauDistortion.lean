module

public import Mixed
public import Volume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace CYDistortion

open Real MeasureTheory
open scoped BigOperators

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Main estimate. The measure is the common normalized volume. At each point,
the selected log eigenvalues comprise the first block. Taking the largest
ones measures the largest dilation of a complex plane of that dimension. -/
theorem mixed_volume_distortion_tail {k l : ℕ} (hl : 0 < l) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (a : X → Fin k → ℝ) (b : X → Fin l → ℝ)
    (hvol : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hint : Integrable (fun x => mixedDensity s (a x) (b x)) μ)
    {E : Set X} (hE : MeasurableSet E)
    (hstretch : ∀ x ∈ E, (k : ℝ) * t ≤ ∑ i, a x i) :
    (mixedProfile k l s t - (1+s)^(k+l)) * μ.real E ≤
      (∫ x, mixedDensity s (a x) (b x) ∂μ) - (1+s)^(k+l) := by
  have h := event_volume_budget (μ := μ) hE (hint.sub (integrable_const ((1+s)^(k+l))))
    (fun x => sub_nonneg.mpr (mixedDensity_baseline hs _ _ (hvol x)))
    (fun x hx => sub_le_sub_right
      (mixedDensity_ge_profile hl hs ht _ _ (hvol x) (hstretch x hx)) _)
  simpa [integral_sub hint (integrable_const ((1+s)^(k+l)))] using h

/-- A single midpoint budget covers both dilation and contraction, including
when the sign of the extremal distortion depends on the point. -/
theorem midpoint_two_sided_tail {k l : ℕ} (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t)
    (a : X → Fin k → ℝ) (b : X → Fin l → ℝ)
    (hvol : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hint : Integrable (fun x => mixedDensity 1 (a x) (b x)) μ)
    {E : Set X} (hE : MeasurableSet E)
    (hc : ∀ x ∈ E, (k : ℝ) * t ≤ |∑ i, a x i|) :
    (mixedProfile k l 1 t - 2^(k+l)) * μ.real E ≤
      (∫ x, mixedDensity 1 (a x) (b x) ∂μ) - 2^(k+l) := by
  have hb (x : X) : (2:ℝ)^(k+l) ≤ mixedDensity 1 (a x) (b x) := by
    convert mixedDensity_baseline (s := 1) zero_le_one (a x) (b x) (hvol x) using 1
    norm_num
  have he (x : X) (hx : x ∈ E) : mixedProfile k l 1 t ≤ mixedDensity 1 (a x) (b x) := by
    rcases le_abs.mp (hc x hx) with h | h
    · exact mixedDensity_ge_profile hl zero_le_one ht _ _ (hvol x) h
    · rw [← midpoint_reciprocal (a x) (b x) (hvol x)]
      apply mixedDensity_ge_profile hl zero_le_one ht
      · simp only [Finset.sum_neg_distrib]
        linarith [hvol x]
      · rw [Finset.sum_neg_distrib]
        linarith
  have h := event_volume_budget (μ := μ) hE (hint.sub (integrable_const ((2:ℝ)^(k+l))))
    (fun x => sub_nonneg.mpr (hb x)) (fun x hx => sub_le_sub_right (he x hx) _)
  simpa [integral_sub hint (integrable_const ((2:ℝ)^(k+l)))] using h

/-- The threefold example in the accompanying note. A relative eigenvalue
outside [1/4,4] (endpoints included in the event) corresponds to a factor
of at least two in the length measured in one of the two metrics. -/
theorem threefold_one_percent (a : X → Fin 1 → ℝ) (b : X → Fin 2 → ℝ)
    (hvol : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hint : Integrable (fun x => mixedDensity 1 (a x) (b x)) μ)
    (hmid : (∫ x, mixedDensity 1 (a x) (b x) ∂μ) ≤ 8 * (101:ℝ)/100)
    {E : Set X} (hE : MeasurableSet E) (hc : ∀ x ∈ E, 2*log 2 ≤ |a x 0|) :
    μ.real E ≤ (8:ℝ)/325 := by
  have hlog : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have h := midpoint_two_sided_tail (μ := μ) (by decide : 0 < 2) (t := 2*log 2)
    (by linarith) a b hvol hint hE (by simpa using hc)
  have hplus : exp (2*log 2) = 4 := by
    rw [two_mul, exp_add, exp_log (by norm_num)]
    norm_num
  have hminus : exp (-(log 2)) = (1:ℝ)/2 := by
    rw [exp_neg, exp_log (by norm_num)]
    norm_num
  have hp : mixedProfile 1 2 1 (2*log 2) = (45:ℝ)/4 := by
    unfold mixedProfile
    have harg : -(↑(1:ℕ) : ℝ) * (2*log 2) / (↑(2:ℕ) : ℝ) = -log 2 := by
      push_cast
      ring
    rw [harg, hminus, hplus]
    norm_num
  rw [hp] at h
  norm_num at h
  linarith

/-- A surface corollary. If the maximal relative eigenvalue is at least two,
the volume fraction is at most four times the normalized intersection deficit.
The input identity uses the trace of the relative metric on a complex surface. -/
theorem surface_doubling_bound (u : X → ℝ) {m : ℝ}
    (hint : Integrable (fun x => exp (u x) + exp (-u x)) μ)
    (hclass : (∫ x, exp (u x) + exp (-u x) ∂μ) = 2*m)
    {E : Set X} (hE : MeasurableSet E) (hEcost : ∀ x ∈ E, 2 ≤ exp (u x)) :
    μ.real E ≤ 4 * (m-1) := by
  have point (v : ℝ) : 2 ≤ exp v + exp (-v) := by
    linarith [Real.add_one_le_exp v, Real.add_one_le_exp (-v)]
  have event (v : ℝ) (hv : 2 ≤ exp v) : (5:ℝ)/2 ≤ exp v + exp (-v) := by
    have hid : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
    by_contra! hsmall
    nlinarith only [hid, mul_lt_mul_of_pos_left hsmall (exp_pos v),
      mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ exp v - (1:ℝ)/2 by linarith)]
  have h := event_volume_budget (μ := μ) (a := (1:ℝ)/2) hE
    (hint.sub (integrable_const (2:ℝ)))
    (fun x => sub_nonneg.mpr (point (u x)))
    (fun x hx => by
      change (1:ℝ)/2 ≤ exp (u x) + exp (-u x) - 2
      linarith [event (u x) (hEcost x hx)])
  have h' : (1:ℝ)/2 * μ.real E ≤ 2*m - 2 := by
    simpa [integral_sub hint (integrable_const (2:ℝ)), hclass] using h
  linarith

end

end CYDistortion
