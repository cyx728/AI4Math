module
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
public section
open scoped ComplexConjugate
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]

/-- Ratio of the two components of the negative eigenvector b + i Jb.
P is the real normal projection in a product chart, normalized by P b = 1. -/
@[expose] noncomputable def negativeLine (P : V →L[ℝ] ℂ) (J : V →L[ℝ] V) (b : V) : ℂ :=
  (P (J b) - Complex.I * P b) / (conj (P (J b)) - Complex.I * conj (P b))

/-- The relation for every vector follows from the value on one
transverse basis vector, J²=-1 and preservation of the horizontal kernel. -/
theorem negative_line_equation (P : V →L[ℝ] ℂ) (J : V →L[ℝ] V) (b : V)
    (hp : P b = 1) (hpos : 0 < (P (J b)).im)
    (hj : J (J b) = -b) (hk : ∀ v, P v = 0 → P (J v) = 0) (v : V) :
    P (J v) - Complex.I * P v =
      negativeLine P J b * (conj (P (J v)) - Complex.I * conj (P v)) := by
  have hd : conj (P (J b)) - Complex.I * conj (P b) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im (sub_eq_zero.mp he)
    simp [hp] at hi
    linarith
  let W := negativeLine P J b
  let Q := Complex.conjCLE.toContinuousLinearMap.comp P
  let F : V →L[ℝ] ℂ := (P.comp J - Complex.I • P) - W • (Q.comp J - Complex.I • Q)
  have eval (u : V) : F u = P (J u) - Complex.I * P u -
      W * (conj (P (J u)) - Complex.I * conj (P u)) := rfl
  have h₀ : F b = 0 := by
    rw [eval]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm
  have h₁ : F (J b) = 0 := by
    have he : F (J b) = -Complex.I * F b := by
      rw [eval,eval,hj,map_neg,map_neg]
      linear_combination (W * conj (P b) - P b) * Complex.I_sq
    rw [he,h₀,mul_zero]
  let t := (P v).im / (P (J b)).im
  let r := (P v).re - t * (P (J b)).re
  have h₂ : P (v - r • b - t • J b) = 0 := by
    have ht : t * (P (J b)).im = (P v).im := div_mul_cancel₀ _ hpos.ne'
    rw [map_sub,map_sub,map_smul,map_smul,hp]
    apply Complex.ext
    · simp [Complex.smul_re,r]
    · simp [Complex.smul_im,ht]
  have h₃ : F (v - r • b - t • J b) = 0 := by
    rw [eval,hk _ h₂,h₂]
    simp
  rw [map_sub,map_sub,map_smul,map_smul,h₀,h₁,smul_zero,smul_zero,sub_zero,sub_zero] at h₃
  rw [eval] at h₃
  exact sub_eq_zero.mp h₃

end CYDistortion

