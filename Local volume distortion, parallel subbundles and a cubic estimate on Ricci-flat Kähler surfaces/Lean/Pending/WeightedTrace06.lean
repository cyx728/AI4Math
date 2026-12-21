module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The algebraic and integrated parts of the moving-background estimate.
P and Q are inverse metrics. The geometric input is the pairing of an
exact form with each closed (n-1,n-1) power, expressed in common volume
coordinates. No convergence of a difference quotient is assumed. -/
public section
open MeasureTheory Matrix
open scoped Matrix
namespace CYDistortion.WeightedTrace
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

@[expose] noncomputable def pair (P Q U V : Mat) : ℝ := (P * U * Q * V).trace.re

theorem swap (P Q U V : Mat) (hp : Pᴴ = P) (hq : Qᴴ = Q)
    (hu : Uᴴ = U) (hv : Vᴴ = V) : pair P Q U V = pair P Q V U := by
  have h : ((P*U*Q*V)ᴴ).trace.re = (P*U*Q*V).trace.re := by
    rw [trace_conjTranspose,Complex.star_def,Complex.conj_re]
  unfold pair
  rw [← h]
  simp only [conjTranspose_mul,hp,hq,hu,hv]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm (V*Q*U) P]
  simp only [Matrix.mul_assoc]

theorem square_factor (p q Z : Mat) (hz : Zᴴ = Z) :
    pair (pᴴ*p) (q*qᴴ) Z Z = ((p*Z*q)ᴴ*(p*Z*q)).trace.re := by
  unfold pair
  simp only [conjTranspose_mul,hz]
  rw [trace_mul_comm (qᴴ*(Z*pᴴ)) (p*Z*q)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (pᴴ)]
  simp only [Matrix.mul_assoc]

theorem inverse_difference (A B P Q U : Mat) (d : ℝ)
    (hp : P*A = 1) (hq : B*Q = 1) (hu : B-A = d • U) :
    d • (P*U*Q) = P-Q := by
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← hu,Matrix.mul_sub,
    Matrix.sub_mul,hp,Matrix.one_mul,Matrix.mul_assoc,hq,Matrix.mul_one]

theorem trace_difference (A B P Q U Z : Mat) (d : ℝ)
    (hp : P*A = 1) (hq : B*Q = 1) (hu : B-A = d • U) :
    d * pair P Q U Z = (P*Z).trace.re - (Q*Z).trace.re := by
  have h := congrArg (fun W : Mat => (W*Z).trace.re) (inverse_difference A B P Q U d hp hq hu)
  simpa only [Matrix.smul_mul,Matrix.sub_mul,trace_smul,trace_sub,Complex.smul_re,
    smul_eq_mul,Complex.sub_re,pair] using h

theorem split (P Q H Z : Mat) :
    pair P Q (H+Z) Z = pair P Q H Z + pair P Q Z Z := by
  simp only [pair,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]

theorem pythagoras_point (P Q H Z : Mat) (hp : Pᴴ = P) (hq : Qᴴ = Q)
    (hh : Hᴴ = H) (hz : Zᴴ = Z) :
    pair P Q (H+Z) (H+Z) + pair P Q Z Z =
      pair P Q H H + 2*pair P Q (H+Z) Z := by
  have hs := swap P Q H Z hp hq hh hz
  simp only [pair,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re] at hs ⊢
  linarith only [hs]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem integrated_orthogonality (A B P Q U Z : X → Mat) {d : ℝ} (hd : d ≠ 0)
    (hp : ∀ x, P x*A x = 1) (hq : ∀ x, B x*Q x = 1) (hu : ∀ x, B x-A x = d • U x)
    (ip : Integrable (fun x => (P x*Z x).trace.re) μ)
    (iq : Integrable (fun x => (Q x*Z x).trace.re) μ)
    (ha : (∫ x, (P x*Z x).trace.re ∂μ) = 0) (hb : (∫ x, (Q x*Z x).trace.re ∂μ) = 0) :
    (∫ x, pair (P x) (Q x) (U x) (Z x) ∂μ) = 0 := by
  apply mul_left_cancel₀ hd
  rw [← integral_const_mul,mul_zero]
  simp_rw [fun x => trace_difference (A x) (B x) (P x) (Q x) (U x) (Z x) d
    (hp x) (hq x) (hu x)]
  rw [integral_sub ip iq,ha,hb,sub_zero]

/-- The only remaining source term is the change in the pairing of the
fixed harmonic representative with the exact error. -/
theorem error_identity (A B P Q H Z : X → Mat) {d : ℝ} (hd : d ≠ 0)
    (hp : ∀ x, P x*A x = 1) (hq : ∀ x, B x*Q x = 1)
    (hu : ∀ x, B x-A x = d • (H x+Z x))
    (ip : Integrable (fun x => (P x*Z x).trace.re) μ)
    (iq : Integrable (fun x => (Q x*Z x).trace.re) μ)
    (ha : (∫ x, (P x*Z x).trace.re ∂μ) = 0) (hb : (∫ x, (Q x*Z x).trace.re ∂μ) = 0)
    (ih : Integrable (fun x => pair 1 1 (H x) (Z x)) μ)
    (ihz : Integrable (fun x => pair (P x) (Q x) (H x) (Z x)) μ)
    (iz : Integrable (fun x => pair (P x) (Q x) (Z x) (Z x)) μ)
    (hh : (∫ x, pair 1 1 (H x) (Z x) ∂μ) = 0) :
    (∫ x, pair (P x) (Q x) (Z x) (Z x) ∂μ) =
      ∫ x, pair 1 1 (H x) (Z x) - pair (P x) (Q x) (H x) (Z x) ∂μ := by
  have ho := integrated_orthogonality A B P Q (fun x => H x+Z x) Z hd hp hq hu ip iq ha hb
  simp_rw [split] at ho
  rw [integral_add ihz iz] at ho
  rw [integral_sub ih ihz,hh]
  linarith only [ho]

end CYDistortion.WeightedTrace
