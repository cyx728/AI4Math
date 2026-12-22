module
public import Pending.LevelTransfer06
public import KummerFrame
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real coefficient calculations for a surface. The frame may change with x.
d = [A].[B] - 1, D = (tr_A(B)/2 - 1)/d, R is the squared positive
eigenvalue of the normalized primitive harmonic representative, and
C is its pairing with the traceless part of B divided by sqrt(d*(2+d)).
The three period integrals below are geometric inputs to this module. -/
public section
open Filter MeasureTheory
open scoped Topology
namespace CYDistortion.Secant
set_option maxHeartbeats 1200000

theorem dot_bound (b v : FlatTriple) :
    tripleDot b v ^ 2 ≤ tripleSq b * tripleSq v := by
  unfold tripleDot tripleSq
  linarith only [sq_nonneg (b.x*v.y-b.y*v.x),sq_nonneg (b.y*v.z-b.z*v.y),
    sq_nonneg (b.z*v.x-b.x*v.z)]

/-- Determinant one and the coordinate definitions imply the pointwise
bound. No hypothesis about eigenvector alignment is used. -/
theorem gram_of_coordinates {d D R C N : ℝ} (hd : 0 < d)
    (b v : FlatTriple) (hdet : (1+d*D)^2 - tripleSq b = 1)
    (hR : R = tripleSq v) (hC : N*C = tripleDot b v) (hN : N^2 = d*(2+d)) :
    (2+d)*C^2 ≤ D*((2+d*D)*R) := by
  have hb : tripleSq b = d*D*(2+d*D) := by linarith only [hdet]
  have hs := dot_bound b v
  rw [← hC,mul_pow,hN,hb,← hR] at hs
  apply le_of_mul_le_mul_left _ hd
  linarith only [hs]

@[expose] noncomputable def remainder (d D R C : ℝ) : ℝ :=
  (2+d)*D + (2*R + d*(D*R)) - (2*(2+d))*C

theorem remainder_rigidity {d D R C : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (h : (2+d)*C^2 ≤ D*((2+d*D)*R)) :
    0 ≤ remainder d D R C ∧
    (remainder d D R C = 0 → (2+d)*D = (2+d*D)*R ∧ C = D) := by
  let a := (2+d)*D
  let b := (2+d*D)*R
  let c := (2+d)*C
  have hs : 4*c^2 + (a-b)^2 ≤ (a+b)^2 := by
    dsimp only [a,b,c]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2+d by linarith)]
  have hsum : 0 ≤ a+b := by dsimp only [a,b]; positivity
  have hg : remainder d D R C = a+b-2*c := by
    unfold remainder
    dsimp only [a,b,c]
    ring
  rw [hg]
  constructor
  · by_contra! hf
    have hk : (a+b)^2 < (2*c)^2 := pow_lt_pow_left₀ (by linarith) hsum (by decide)
    linarith only [hs,hk,sq_nonneg (a-b)]
  · intro he
    have he' : a+b = 2*c := by linarith
    rw [he'] at hs
    have hz : (a-b)^2 = 0 := by linarith [sq_nonneg (a-b)]
    have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    refine ⟨hab,?_⟩
    have hca : c = a := by linarith
    exact mul_left_cancel₀ (show 2+d ≠ 0 by linarith) hca

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The mean identities can be read in unnormalized coordinates. -/
theorem normalize_period {F : X → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hi : Integrable F μ) (he : (∫ x, F x ∂μ) = a+b) :
    (∫ x, (F x-a)/b ∂μ) = 1 := by
  rw [integral_div,integral_sub hi (integrable_const a),he,integral_const,
    probReal_univ,one_smul,add_sub_cancel_left,div_self hb]

/-- The mass of the nonnegative remainder is exactly d times the covariance. -/
theorem remainder_mass {d : ℝ} {D R C : X → ℝ}
    (iD : Integrable D μ) (iR : Integrable R μ) (iC : Integrable C μ)
    (iDR : Integrable (fun x => D x * R x) μ)
    (mD : (∫ x, D x ∂μ) = 1) (mR : (∫ x, R x ∂μ) = 1) (mC : (∫ x, C x ∂μ) = 1) :
    Integrable (fun x => remainder d (D x) (R x) (C x)) μ ∧
    (∫ x, remainder d (D x) (R x) (C x) ∂μ) = d*((∫ x, D x * R x ∂μ)-1) := by
  have i₁ := iD.const_mul (2+d)
  have i₂ : Integrable (fun x => 2*R x + d*(D x * R x)) μ :=
    (iR.const_mul 2).add (iDR.const_mul d)
  have i₄ : Integrable (fun x => (2+d)*D x + (2*R x + d*(D x * R x))) μ := i₁.add i₂
  have i₃ := iC.const_mul (2*(2+d))
  refine ⟨(i₁.add i₂).sub i₃,?_⟩
  unfold remainder
  rw [integral_sub i₄ i₃,integral_add i₁ i₂,
    integral_add (iR.const_mul 2) (iDR.const_mul d)]
  simp only [integral_const_mul,mD,mR,mC]
  ring

theorem covariance_nonneg {d : ℝ} (hd : 0 < d) {D R C : X → ℝ}
    (hD : ∀ x, 0 ≤ D x) (hR : ∀ x, 0 ≤ R x)
    (h : ∀ x, (2+d)*(C x)^2 ≤ D x*((2+d*D x)*R x))
    (iD : Integrable D μ) (iR : Integrable R μ) (iC : Integrable C μ)
    (iDR : Integrable (fun x => D x * R x) μ)
    (mD : (∫ x, D x ∂μ) = 1) (mR : (∫ x, R x ∂μ) = 1) (mC : (∫ x, C x ∂μ) = 1) :
    1 ≤ ∫ x, D x * R x ∂μ := by
  have he := (remainder_mass (d := d) iD iR iC iDR mD mR mC).2
  have hn : 0 ≤ ∫ x, remainder d (D x) (R x) (C x) ∂μ :=
    integral_nonneg fun x => (remainder_rigidity hd (hD x) (hR x) (h x)).1
  rw [he] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hd)

section Equality
variable [TopologicalSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

private theorem vanish {f : X → ℝ} (hc : Continuous f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hz : (∫ x, f x ∂μ) = 0) : ∀ x, f x = 0 := by
  have hae : (fun _ : X => (0:ℝ)) ≤ᵐ[μ] f := Eventually.of_forall hn
  have hi' : (∫ _ : X, (0:ℝ) ∂μ) = ∫ x, f x ∂μ := by rw [hz,integral_zero]
  have he := Measure.eq_of_ae_eq
    ((integral_eq_iff_of_ae_le (integrable_const _) hi hae).mp hi') continuous_const hc
  exact fun x => (congrFun he x).symm

/-- Vanishing covariance first gives alignment. A second nonnegative
integrand forces both amplitudes to be one, even on disconnected spaces. -/
theorem covariance_eq_iff {d : ℝ} (hd : 0 < d) {D R C : X → ℝ}
    (hD : ∀ x, 0 ≤ D x) (hR : ∀ x, 0 ≤ R x)
    (h : ∀ x, (2+d)*(C x)^2 ≤ D x*((2+d*D x)*R x))
    (cD : Continuous D) (cR : Continuous R) (cC : Continuous C)
    (iD : Integrable D μ) (iR : Integrable R μ) (iC : Integrable C μ)
    (iDR : Integrable (fun x => D x * R x) μ)
    (mD : (∫ x, D x ∂μ) = 1) (mR : (∫ x, R x ∂μ) = 1) (mC : (∫ x, C x ∂μ) = 1) :
    (∫ x, D x * R x ∂μ) = 1 ↔ ∀ x, D x = 1 ∧ R x = 1 ∧ C x = 1 := by
  constructor
  · intro hcov
    obtain ⟨hi,he⟩ := remainder_mass (d := d) iD iR iC iDR mD mR mC
    rw [hcov,sub_self,mul_zero] at he
    have hc : Continuous (fun x => remainder d (D x) (R x) (C x)) :=
      ((continuous_const.mul cD).add ((continuous_const.mul cR).add
        (continuous_const.mul (cD.mul cR)))).sub (continuous_const.mul cC)
    have hrig (x : X) := remainder_rigidity hd (hD x) (hR x) (h x)
    have hv := vanish hc hi (fun x => (hrig x).1) he
    have halign (x : X) := (hrig x).2 (hv x)
    let f := fun x => D x*R x - D x - R x + 1
    have hf : Continuous f := (((cD.mul cR).sub cD).sub cR).add continuous_const
    have hfi : Integrable f μ := ((iDR.sub iD).sub iR).add (integrable_const 1)
    have hid (x : X) : (2+d*D x)*f x = 2*(D x-1)^2 := by
      dsimp only [f]
      linarith only [congrArg (fun z => z*(D x-1)) (halign x).1]
    have hfp (x : X) : 0 ≤ f x := by
      have hx := hD x
      apply nonneg_of_mul_nonneg_right _ (show 0 < 2+d*D x by positivity)
      rw [hid]
      positivity
    have hfz : (∫ x, f x ∂μ) = 0 := by
      dsimp only [f]
      have ia : Integrable (fun x => D x*R x - D x) μ := iDR.sub iD
      have ib : Integrable (fun x => D x*R x - D x - R x) μ := ia.sub iR
      rw [integral_add ib (integrable_const 1),
        integral_sub ia iR,integral_sub iDR iD,hcov,mD,mR,
        integral_const,probReal_univ,one_smul]
      ring
    intro x
    have hk := hid x
    rw [vanish hf hfi hfp hfz x,mul_zero] at hk
    have hd1 : D x = 1 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [hk]
    obtain ⟨hr,hc'⟩ := halign x
    rw [hd1,mul_one,mul_one] at hr
    refine ⟨hd1,?_,hc'.trans hd1⟩
    apply mul_left_cancel₀ (show 2+d ≠ 0 by linarith)
    rw [mul_one,← hr]
  · intro hall
    simp_rw [show ∀ x, D x = 1 from fun x => (hall x).1,one_mul]
    exact mR
end Equality

end CYDistortion.Secant
