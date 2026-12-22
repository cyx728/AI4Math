module
public import Mathlib.Data.Real.Basic
public section
namespace CYDistortion

/-- Real and imaginary parts of the two closure equations at one frequency.
The frequency is (a+ib,c+id). The Hermitian coefficient matrix has diagonal
x,y and upper right entry u+iv. No rank-one formula is assumed. -/
theorem closed_mode_symbol {a b c d x y u v : ℝ}
    (h₁ : a*u+b*v = c*x) (h₂ : b*u-a*v = d*x)
    (h₃ : c*u-d*v = a*y) (h₄ : d*u+c*v = b*y) :
    let P := a^2+b^2
    let Q := c^2+d^2
    (P+Q)*(y-x) = (Q-P)*(x+y) ∧
    (P+Q)*u = (a*c+b*d)*(x+y) ∧
    (P+Q)*v = (b*c-a*d)*(x+y) := by
  dsimp only
  have hxy : (a^2+b^2)*y = (c^2+d^2)*x := by
    calc
      _ = a*(a*y)+b*(b*y) := by grind
      _ = c*(a*u+b*v)+d*(b*u-a*v) := by rw [← h₃,← h₄]; grind
      _ = _ := by rw [h₁,h₂]; grind
  refine ⟨by grind,?_,?_⟩
  · calc
      _ = a*(a*u+b*v)+b*(b*u-a*v)+c*(c*u-d*v)+d*(d*u+c*v) := by grind
      _ = _ := by rw [h₁,h₂,h₃,h₄]; grind
  · calc
      _ = b*(a*u+b*v)-a*(b*u-a*v)-d*(c*u-d*v)+c*(d*u+c*v) := by grind
      _ = _ := by rw [h₁,h₂,h₃,h₄]; grind

/-- The three traceless symbol coordinates collectively have norm one
after division by the nonzero squared frequency. -/
theorem symbol_sphere_identity (a b c d : ℝ) :
    let P := a^2+b^2
    let Q := c^2+d^2
    (Q-P)^2 + (2*(a*c+b*d))^2 + (2*(b*c-a*d))^2 = (P+Q)^2 := by
  dsimp only
  grind

/-- A two-sided constraint on diagonal entries sufficient for the first
line to meet the threshold v. No convergence of metrics is required. -/
theorem flat_first_line {x z A v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hA : 1 ≤ A) (hx : x ≤ A+t) (hz : A-t ≤ z) (hsmall : 2*t ≤ 1) :
    v*x ≤ v*(1+4*t)*z := by
  have hpos : 0 ≤ 1+4*t := by grind
  have h₁ := mul_le_mul_of_nonneg_left hz hpos
  have h₂ := mul_le_mul_of_nonneg_right hA ht
  have h₃ := mul_le_mul_of_nonneg_right hsmall ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv.le
  grind

end CYDistortion
