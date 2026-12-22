module

public import TwoTraceStability
public import Hermitian
public import Degeneration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open Matrix MeasureTheory Filter
open scoped ComplexOrder Topology
namespace CYDistortion

/-- Determinant one forces the product of the real diagonal entries to
exceed one by exactly the squared norm of the off-diagonal entry. -/
theorem surface_diagonal_product (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosDef)
    (hd : A.det = 1) :
    0 < (A 0 0).re ∧ (A 0 0).re * (A 1 1).re = 1 + Complex.normSq (A 0 1) := by
  have h₀ := Complex.pos_iff.mp (hA.diag_pos (i := 0))
  have h₁ := Complex.pos_iff.mp (hA.diag_pos (i := 1))
  rw [Matrix.det_fin_two, ← hA.isHermitian.apply 1 0, Complex.star_def, Complex.mul_conj] at hd
  have h := congrArg Complex.re hd
  simp only [Complex.sub_re, Complex.mul_re, ← h₀.2, ← h₁.2,
    zero_mul, sub_zero, Complex.ofReal_re, Complex.one_re] at h
  exact ⟨h₀.1, sub_eq_iff_eq_add.mp h⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The two metrics are written in common product coordinates. The reference
forms are diag(1,1) and diag(a,1/a); their trace losses are added. -/
@[expose] noncomputable def productTraceLoss (a : ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (A 0 0).re + (A 1 1).re + (B 0 0).re/a + a*(B 1 1).re - 4

/-- Quantitative control of the measure on which the first complex line
misses the prescribed stretch v. The diagonal comparison factor is v s².
No convergence of eigenvectors or of the metrics is assumed. -/
theorem first_line_missed_volume {v s : ℝ} (hv : 0 < v) (hs : 1 < s)
    (A B : X → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ p, (A p).PosDef) (hB : ∀ p, (B p).PosDef)
    (hdA : ∀ p, (A p).det = 1) (hdB : ∀ p, (B p).det = 1)
    (hf : Integrable (fun p => productTraceLoss (v*s^2) (A p) (B p)) μ)
    (hm : MeasurableSet {p | (B p 0 0).re < v*(A p 0 0).re}) :
    μ.real {p | (B p 0 0).re < v*(A p 0 0).re} ≤
      (∫ p, productTraceLoss (v*s^2) (A p) (B p) ∂μ) * s / (2*(s-1)^2) := by
  have h₀ : 0 < s := lt_trans zero_lt_one hs
  have ha : 0 < v*s^2 := by positivity
  have hE : {p | (B p 0 0).re < v*(A p 0 0).re} =
      {p | s^2*((B p 0 0).re/(v*s^2)) < (A p 0 0).re} := by
    ext p
    simp only [Set.mem_setOf_eq]
    rw [show s^2*((B p 0 0).re/(v*s^2)) = (B p 0 0).re/v by field_simp,
      div_lt_iff₀ hv, mul_comm v ((A p 0 0).re)]
  rw [hE] at hm ⊢
  have h₁ (p : X) := surface_diagonal_product (A p) (hA p) (hdA p)
  have h₂ (p : X) := surface_diagonal_product (B p) (hB p) (hdB p)
  apply missed_mass_from_trace_budget hs (fun p => (A p 0 0).re) (fun p => (A p 1 1).re)
    (fun p => (B p 0 0).re/(v*s^2)) (fun p => v*s^2*(B p 1 1).re)
    (fun p => (h₁ p).1) (fun p => div_pos (h₂ p).1 ha) _ _ hf hm
  · intro p
    rw [(h₁ p).2]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
  · intro p
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne', (h₂ p).2]
    exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

/-- Intersection form on the three-dimensional slice spanned by the two
factor classes and one unit negative exceptional direction. -/
@[expose] noncomputable def intersectionSlice (p q : ℝ × ℝ × ℝ) : ℝ :=
  (p.1*q.2.1+p.2.1*q.1)/2 - p.2.2*q.2.2

@[expose] noncomputable def exceptionalPath (a d : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (1+d^2)*a, Real.sqrt (1+d^2)/a,d)

/-- Simultaneous normalization, mixed budget, and trace excess on the
exceptional slice. These are identities of a specified quadratic form. -/
theorem exceptional_path_intersections {a : ℝ} (ha : 0 < a) (d : ℝ) :
    let p := exceptionalPath 1 d
    let q := exceptionalPath a d
    intersectionSlice p p = 1 ∧ intersectionSlice q q = 1 ∧
    (intersectionSlice p q - 1)/2 = (1+d^2)*kummerMidpointDeficit a ∧
    2*(intersectionSlice p (1,1,0) + intersectionSlice q (a,1/a,0) - 2)
      = 4*(Real.sqrt (1+d^2)-1) := by
  have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1+d^2)
  dsimp only [intersectionSlice, exceptionalPath, kummerMidpointDeficit]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · field_simp
    nlinarith
  · field_simp
    ring_nf
    rw [h]
    ring
  · field_simp
    ring

/-- The explicit scalar loss for exceptional displacement t³ and separation
s−1 = t² is at most t²(1+t²). -/
theorem exceptional_trace_rate {t : ℝ} (ht : 0 < t) :
    4*(Real.sqrt (1+(t^3)^2)-1)*(1+t^2)/(2*((1+t^2)-1)^2) ≤ t^2*(1+t^2) := by
  have hs : Real.sqrt (1+(t^3)^2) ≤ 1+(t^3)^2/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg ((t^3)^2)]⟩
  rw [add_sub_cancel_left]
  apply (div_le_iff₀ (by positivity : 0 < 2*(t^2)^2)).mpr
  calc
    _ ≤ 4*((1+(t^3)^2/2)-1)*(1+t^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hs 1) (by norm_num)) (by positivity)
    _ = _ := by ring

end CYDistortion
