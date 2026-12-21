module
public section
open Std Lean.Grind
namespace CYDistortion

variable {K : Type} [CommRing K]

/-- Real numerator, imaginary numerator and denominator of the quotient
(1-y+ix)/(1+y+ix) defining the negative line of J. -/
@[expose] def normalA (x y : K) := 1-y^2+x^2
@[expose] def normalB (x y : K) := 2*x*y
@[expose] def normalD (x y : K) := (1+y)^2+x^2

theorem normal_disk_identity (x y : K) :
    normalD x y ^ 2 - (normalA x y ^ 2 + normalB x y ^ 2) =
      4*y*normalD x y := by
  unfold normalD normalA normalB
  grind

/-- Compute the two residuals before imposing J²=-I. The diagonal of J
is (x,-x). No complex differentiability is involved in this identity. -/
theorem normal_residual (x y z p q : K) :
    let r := x*p+z*q
    let s := y*p-x*q
    normalD x y*(r+q) - normalA x y*(r-q) - normalB x y*(s+p) =
      2*(1+y)*q*(x^2+y*z+1) ∧
    normalD x y*(s-p) - normalB x y*(r-q) + normalA x y*(s+p) =
      -2*x*q*(x^2+y*z+1) := by
  dsimp only [normalD,normalA,normalB]
  constructor <;> grind

section
variable {F : Type} [Field F]

/-- The graph relations are consequences of the first column of J²=-I.
The vector (p,q) is arbitrary. Its image under J is (r,s). -/
theorem normal_graph_of_square {x y z w : F}
    (hy : y ≠ 0) (hD : normalD x y ≠ 0)
    (hj : x*x+z*y = -1) (hk : y*x+w*y = 0) (p q : F) :
    let r := x*p+z*q
    let s := y*p+w*q
    let a := normalA x y / normalD x y
    let b := normalB x y / normalD x y
    r+q = a*(r-q)+b*(s+p) ∧ s-p = b*(r-q)-a*(s+p) := by
  have hw : w = -x := by
    have he := Field.mul_inv_cancel hy
    have hh := congrArg (fun v : F => v * y⁻¹) hk
    grind
  subst w
  obtain ⟨h₁,h₂⟩ := normal_residual x y z p q
  have h₃ : x^2+y*z+1 = 0 := by grind
  rw [h₃] at h₁ h₂
  have he := Field.mul_inv_cancel hD
  have hr := congrArg (fun v : F => v * (normalD x y)⁻¹) h₁
  have hi := congrArg (fun v : F => v * (normalD x y)⁻¹) h₂
  dsimp only
  simp only [Field.div_eq_mul_inv]
  constructor <;> grind
end

end CYDistortion

