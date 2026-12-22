module
public import Pending.SecantEnergy06
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative refinement. Interpolate the weight in Young's inequality
between 1 and D before taking the mean. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 1000000

@[expose] noncomputable def weightedSquare (s D : ℝ) : ℝ :=
  (D-1)^2/(1+s*(D-1))

theorem weighted_point {d s D R C : ℝ} (hd : 0 < d)
    (hs : 0 < s) (hs' : s < 1) (hsq : (2+d)*s^2 = d)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hg : (2+d)*C^2 ≤ D*((2+d*D)*R)) :
    2*C + (s*(1-s)^2)*weightedSquare s D ≤
      (D+(s^2-s)*(D-1)) + (R+s*(D*R-R)) := by
  let W := 1+s*(D-1)
  let L := 1+s^2*(D-1)
  have hw : 0 < W := by dsimp only [W]; linarith [mul_nonneg hs.le hD]
  have hl : 0 ≤ L := by
    dsimp only [L]
    nlinarith [mul_nonneg (sq_nonneg s) hD]
  have he : (2+d)*L = 2+d*D := by
    dsimp only [L]
    linarith only [congrArg (fun a => a*(D-1)) hsq]
  have hc : C^2 ≤ D*L*R := by
    apply le_of_mul_le_mul_left _ (show 0 < 2+d by positivity)
    rw [← he] at hg
    linarith only [hg]
  have hy : 2*W*C ≤ D*L+W^2*R := by
    by_contra! hf
    have ht := pow_lt_pow_left₀ hf (show 0 ≤ D*L+W^2*R by positivity) (show 2 ≠ (0:ℕ) by decide)
    linarith only [ht,mul_le_mul_of_nonneg_left hc (sq_nonneg W),sq_nonneg (D*L-W^2*R)]
  unfold weightedSquare
  rw [← mul_div_assoc,← le_sub_iff_add_le', div_le_iff₀ hw]
  dsimp only [W,L] at hy
  linarith only [hy]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The covariance controls a weighted squared oscillation with weight
1+s*(D-1), where s is the half-distance hyperbolic tangent. -/
theorem weighted_covariance {d s : ℝ} (hd : 0 < d)
    (hs : 0 < s) (hs' : s < 1) (hsq : (2+d)*s^2 = d)
    {D R C : X → ℝ} (hD : ∀ x, 0 ≤ D x) (hR : ∀ x, 0 ≤ R x)
    (h : ∀ x, (2+d)*(C x)^2 ≤ D x*((2+d*D x)*R x))
    (iD : Integrable D μ) (iR : Integrable R μ) (iC : Integrable C μ)
    (iDR : Integrable (fun x => D x * R x) μ)
    (iW : Integrable (fun x => weightedSquare s (D x)) μ)
    (mD : (∫ x, D x ∂μ) = 1) (mR : (∫ x, R x ∂μ) = 1) (mC : (∫ x, C x ∂μ) = 1) :
    (1-s)^2 * (∫ x, weightedSquare s (D x) ∂μ) ≤ (∫ x, D x * R x ∂μ)-1 := by
  have ia : Integrable (fun x => D x-1) μ := iD.sub (integrable_const 1)
  have ib : Integrable (fun x => D x*R x-R x) μ := iDR.sub iR
  have i₁ : Integrable (fun x => D x+(s^2-s)*(D x-1)) μ := iD.add (ia.const_mul (s^2-s))
  have i₂ : Integrable (fun x => R x+s*(D x*R x-R x)) μ := iR.add (ib.const_mul s)
  have hu : (∫ x, 2*C x + (s*(1-s)^2)*weightedSquare s (D x) ∂μ) ≤
      ∫ x, (D x+(s^2-s)*(D x-1)) + (R x+s*(D x*R x-R x)) ∂μ :=
    integral_mono ((iC.const_mul 2).add (iW.const_mul (s*(1-s)^2))) (i₁.add i₂)
      (fun x => weighted_point hd hs hs' hsq (hD x) (hR x) (h x))
  rw [integral_add (iC.const_mul 2) (iW.const_mul (s*(1-s)^2)),
    integral_add i₁ i₂,integral_add iD (ia.const_mul (s^2-s)),
    integral_add iR (ib.const_mul s)] at hu
  simp only [integral_const_mul,integral_sub iD (integrable_const 1),integral_sub iDR iR,
    mD,mR,mC,integral_const,probReal_univ,one_smul] at hu
  apply le_of_mul_le_mul_left _ hs
  linarith only [hu]

end CYDistortion.Secant
