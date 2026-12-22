module
public import LeafAtlas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Draft. The two columns of a real-linear normal covector determine
the disk graph. The disk automorphism is derived from a basis change. -/

public section
open Filter
open scoped Topology ComplexConjugate
namespace CYDistortion
set_option maxHeartbeats 900000

@[expose] noncomputable def volPlus (r s : ℂ) : ℂ := (r - Complex.I*s)/2
@[expose] noncomputable def volMinus (r s : ℂ) : ℂ := -(r + Complex.I*s)/2

theorem split_normal_covector (g : ℂ →L[ℝ] ℂ) (x : ℂ) :
    g x = volPlus (g 1) (g Complex.I) * x -
      volMinus (g 1) (g Complex.I) * conj x := by
  have hx : x.re • (1:ℂ) + x.im • Complex.I = x := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im x
  have he := congrArg g hx.symm
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at he
  calc
    _ = _ := he
    _ = _ := by
      unfold volPlus volMinus
      have hc : conj x = (x.re : ℂ) - x.im * Complex.I := by
        simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
          sub_eq_add_neg] using congrArg (fun z : ℂ => conj z) (Complex.re_add_im x).symm
      rw [hc]
      conv_rhs => enter [1,2]; rw [← Complex.re_add_im x]
      linear_combination ((x.im : ℂ) * g Complex.I) * Complex.I_sq

/-- Equality of two real-linear covectors can be tested at 1 and i. -/
theorem change_normal_coefficients {u s U S a b k : ℂ}
    (h : ∀ x : ℂ, u*x - s*conj x =
      k * (U*(a*x+b*conj x) - S*conj (a*x+b*conj x))) :
    u = k*(U*a-S*conj b) ∧ s = k*(S*conj a-U*b) := by
  have h₁ := h 1
  have h₂ := h Complex.I
  simp only [map_add,map_mul,map_one,map_neg,Complex.conj_I,starRingEnd_self_apply,
    mul_one,neg_neg] at h₁ h₂
  have h₃ : u+s = k*(U*(a-b) - S*(conj b-conj a)) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination h₂
  constructor
  · linear_combination (1/2 : ℂ)*h₁ + (1/2 : ℂ)*h₃
  · linear_combination (1/2 : ℂ)*h₃ - (1/2 : ℂ)*h₁

/-- At the new centre the second coefficient is zero. The Jacobian
of a real-linear transverse coordinate change is |a|² - |b|². -/
theorem normal_center_change {u w U a b k : ℂ}
    (hn : u ≠ 0) (hd : ‖a‖^2 - ‖b‖^2 = 1)
    (h : ∀ x : ℂ, u*x - (u*w)*conj x =
      k * (U*(a*x+b*conj x) - 0*conj (a*x+b*conj x))) :
    a ≠ 0 ∧ b = -a*w ∧ ‖U‖^2 * ‖k‖^2 = ‖u‖^2 * (1-‖w‖^2) := by
  obtain ⟨h₁,h₂⟩ := change_normal_coefficients h
  simp only [zero_mul,sub_zero,zero_sub,mul_neg] at h₁ h₂
  have hk : k*U ≠ 0 := by
    intro hz
    apply hn
    rw [h₁,← mul_assoc,hz,zero_mul]
  have ha : a ≠ 0 := by
    intro hz
    apply hn
    rw [h₁,hz,mul_zero,mul_zero]
  have hb : b = -a*w := by
    apply mul_left_cancel₀ hk
    linear_combination h₂ - w*h₁
  refine ⟨ha,hb,?_⟩
  rw [hb,norm_mul,norm_neg,mul_pow] at hd
  rw [h₁,norm_mul,norm_mul,mul_pow,mul_pow]
  linear_combination -(‖U‖^2 * ‖k‖^2) * hd

/-- Away from the new centre the same real-linear map acts by a
disk automorphism, including the phase. No division by 1-W*conj W₀. -/
theorem normal_disk_change {u w U v a b k w₀ : ℂ}
    (hn : u ≠ 0) (ha : a ≠ 0) (hb : b = -a*w₀)
    (h : ∀ x : ℂ, u*x - (u*w)*conj x =
      k * (U*(a*x+b*conj x) - (U*v)*conj (a*x+b*conj x))) :
    v * (1-w*conj w₀) = (a/conj a)*(w-w₀) := by
  obtain ⟨h₁,h₂⟩ := change_normal_coefficients h
  have hk : k*U ≠ 0 := by
    intro hz
    apply hn
    calc
      u = _ := h₁
      _ = (k*U)*(a-v*conj b) := by ring
      _ = 0 := by rw [hz,zero_mul]
  rw [hb,map_mul,map_neg] at h₁
  rw [hb] at h₂
  have hc : conj a ≠ 0 := by simpa using ha
  rw [div_mul_eq_mul_div₀,eq_div_iff hc]
  apply mul_left_cancel₀ hk
  linear_combination w*h₁ - h₂

end CYDistortion
