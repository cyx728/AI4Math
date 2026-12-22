module
public import Mathlib.Data.Real.Basic
public section

namespace CYDistortion

/-- Numerical identities for a determinant-one Hermitian two by two matrix.
The squared modulus of the off-diagonal entry is denoted by z. -/
theorem flat_trace_controls {x y z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (hd : x*y = 1+z) :
    2 ≤ x+y ∧ (x-1)^2+(y-1)^2+2*z = (x+y)*(x+y-2) ∧
    (x-y)^2 + 4*z = (x+y-2)*(x+y+2) := by
  have hxy : 0 < x*y := hd.symm ▸ add_pos_of_pos_of_nonneg zero_lt_one hz
  have h : 0 < y := pos_of_mul_pos_right hxy hx.le
  refine ⟨?_,?_,?_⟩
  · have hdiff := sq_nonneg (x-y)
    have hprod : (2-(x+y)) * (2+(x+y)) ≤ 0 := by
      rw [show (2-(x+y)) * (2+(x+y)) = -(x-y)^2-4*z by grind]
      exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr hdiff) (mul_nonneg (by grind) hz))
    exact le_of_sub_nonpos (nonpos_of_mul_nonpos_left hprod (by grind))
  · grind
  · grind

/-- In the blow-up basis alpha = gamma plus half the area vector times
the exceptional divisors. Their intersection matrix is -2 times identity. -/
theorem adapted_square {a s : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (h : a^2 = 1 + s) : 1 ≤ a ∧ 2*(a-1) ≤ s := by
  have hh : 0 ≤ (a-1)*(a+1) := by rw [show (a-1)*(a+1) = s by grind]; exact hs
  have h1 := nonneg_of_mul_nonneg_left hh (show 0 < a+1 by grind)
  have h2 := sq_nonneg (a-1)
  grind

/-- Rayleigh bound for a row of the simultaneous three-direction error.
The calculation is the three-dimensional Lagrange identity. -/
theorem error_row {a b c : ℝ} (hu : a^2+b^2+c^2 = 1) (x y z : ℝ) :
    (a*x+b*y+c*z)^2 ≤ x^2+y^2+z^2 := by
  have he : (a^2+b^2+c^2)*(x^2+y^2+z^2) =
      (a*x+b*y+c*z)^2+(a*y-b*x)^2+(a*z-c*x)^2+(b*z-c*y)^2 := by grind
  rw [hu,one_mul] at he
  have h1 := sq_nonneg (a*y-b*x)
  have h2 := sq_nonneg (a*z-c*x)
  have h3 := sq_nonneg (b*z-c*y)
  grind

/-- Minus the determinant in real coordinates. The background primitive
matrix has diagonal (a,-a) and off-diagonal b+ic. Its correction has
diagonal (p+x,p-x) and off-diagonal y+iz. -/
@[expose] noncomputable def correctedArea (a b c p x y z : ℝ) : ℝ :=
  (b-y)^2 + (c-z)^2 - (a-p-x)*(-a-p+x)

/-- Determinant control needs no choice of a varying eigenvector or frame.
For t <= 1/2 the lower bound is attained by a radial primitive error. -/
theorem corrected_area_bounds {a b c p x y z t : ℝ}
    (hu : a^2+b^2+c^2 = 1) (ht : 0 < t) (hs : 2*t ≤ 1)
    (he : p^2+x^2+y^2+z^2 ≤ t^2) :
    (1-t)^2 ≤ correctedArea a b c p x y z ∧
    correctedArea a b c p x y z ≤ (1+t)^2 := by
  have hp := sq_nonneg p
  have h₁ := mul_nonneg (show 0 ≤ 1-2*t by grind) (show 0 ≤ t^2-(x^2+y^2+z^2) by grind)
  have h₂ := mul_nonneg ht.le (sub_nonneg.mpr he)
  have h₃ := mul_nonneg ht.le hp
  have h₄ := mul_nonneg ht.le (show 0 ≤ t^2-(x^2+y^2+z^2) by grind)
  have heq := congrArg (fun w : ℝ => t^2 * w) hu
  have heq' := congrArg (fun w : ℝ => t * w) hu
  unfold correctedArea
  constructor
  · apply le_of_mul_le_mul_left _ ht
    have hx := sq_nonneg (t*a-x)
    have hy := sq_nonneg (t*b-y)
    have hz := sq_nonneg (t*c-z)
    grind
  · apply le_of_mul_le_mul_left _ ht
    have hx := sq_nonneg (t*a+x)
    have hy := sq_nonneg (t*b+y)
    have hz := sq_nonneg (t*c+z)
    grind

theorem radial_error_exact {a b c : ℝ} (hu : a^2+b^2+c^2 = 1) (t : ℝ) :
    correctedArea a b c 0 (t*a) (t*b) (t*c) = (1-t)^2 := by
  have h : correctedArea a b c 0 (t*a) (t*b) (t*c) =
      (1-t)^2 * (a^2+b^2+c^2) := by unfold correctedArea; grind
  rw [h,hu,mul_one]

end CYDistortion
