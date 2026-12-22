import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Three terminal sides are normalized to sum two. -/
namespace TerminalEnergy
noncomputable section

def energy (a b c x y z : ℝ) : ℝ := a*x^2 + b*y^2 + c*z^2

/-- Complementarity for one of the three sides. -/
theorem support (a x u t k : ℝ) (hx : x ≤ t)
    (hu : a*u = k ∨ (u = t ∧ a*u ≤ k)) :
    k * (x-u) ≤ a*u * (x-u) := by
  rcases hu with h | ⟨h,h'⟩
  · rw [h]
  · exact mul_le_mul_of_nonpos_right h' (sub_nonpos.mpr (h ▸ hx))

/-- A certified optimal triple at any diameter cap; includes the deficit. -/
theorem capped (a b c x y z u v w t k : ℝ)
    (hs : x+y+z = 2) (hopt : u+v+w = 2)
    (hx : x ≤ t) (hy : y ≤ t) (hz : z ≤ t)
    (hu : a*u = k ∨ (u = t ∧ a*u ≤ k))
    (hv : b*v = k ∨ (v = t ∧ b*v ≤ k))
    (hw : c*w = k ∨ (w = t ∧ c*w ≤ k)) :
    energy a b c u v w + energy a b c (x-u) (y-v) (z-w) ≤ energy a b c x y z := by
  have he : k * ((x-u)+(y-v)+(z-w)) = 0 := by
    rw [show (x-u)+(y-v)+(z-w) = 0 by linarith, mul_zero]
  unfold energy
  linarith only [he, support a x u t k hx hu, support b y v t k hy hv, support c z w t k hz hw]

/-- The unconstrained candidate and its value, with P = ab + bc + ca. -/
theorem triangle (a b c P x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hP : P = a*b+b*c+c*a) (hs : x+y+z = 2) :
    energy a b c x y z =
      4*a*b*c/P + energy a b c (x-2*b*c/P) (y-2*c*a/P) (z-2*a*b/P) := by
  have hp : 0 < P := hP.symm ▸ by positivity
  unfold energy
  rw [show z = 2-x-y by linarith]
  field_simp
  rw [hP]
  ring

/-- The boundary term is linear in the distance from the longest-side face. -/
theorem boundary (a b c x y z : ℝ) (hb : 0 < b) (hc : 0 < c) (hs : x+y+z = 2) :
    energy a b c x y z =
      a + b*c/(b+c) + energy a b c (x-1) (y-c/(b+c)) (z-b/(b+c)) +
        2*(b*c/(b+c)-a)*(1-x) := by
  unfold energy
  rw [show z = 2-x-y by linarith]
  field_simp
  ring

theorem collapsed_minimum (a b c x y z : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (h : a ≤ b*c/(b+c)) (hs : x+y+z = 2) (hx : x ≤ 1) :
    a + b*c/(b+c) ≤ energy a b c x y z := by
  rw [boundary a b c x y z hb hc hs]
  have hn : 0 ≤ energy a b c (x-1) (y-c/(b+c)) (z-b/(b+c)) := by
    unfold energy
    positivity
  have h1 := sub_nonneg.mpr h
  have h2 := sub_nonneg.mpr hx
  exact le_trans (le_add_of_nonneg_right hn) (le_add_of_nonneg_right (by positivity))

/-- Numerator of the derivative for a fixed set of saturated sides. -/
theorem stationary (A B U V m t : ℝ) :
    -B * (U*t^2 + V*(2-m*t)^2) - (A-B*t)*(U*t - m*V*(2-m*t)) =
    (A*m-2*B)*V*(2-m*t)-A*U*t := by ring

end
#print axioms support
#print axioms capped
#print axioms triangle
#print axioms boundary
#print axioms collapsed_minimum
#print axioms stationary
end TerminalEnergy
