module
public import LeafBracket
public import Pending.VolumeRecenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Draft. Pull back a complex volume form on an honest tangent fibre.
The first coordinate parametrizes a complex curve, the second is real. -/

public section
open Filter
open scoped Manifold Topology ComplexConjugate
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "C2" => (ℂ × ℂ)
local notation "Ic" => 𝓘(ℝ,C2)

section Fibre
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

@[expose] noncomputable def normalContraction
    (Ω : V →L[ℝ] V →L[ℝ] ℂ) (D : C2 →L[ℝ] V) : ℂ →L[ℝ] ℂ :=
  (Ω (D (1,0))).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))

/-- The tangential component of the second argument disappears by alternation. -/
theorem volume_horizontal (Ω : V →L[ℝ] V →L[ℝ] ℂ) (J : V →L[ℝ] V)
    (D : C2 →L[ℝ] V) (halt : ∀ x, Ω x x = 0)
    (h₁ : ∀ x y, Ω (J x) y = Complex.I * Ω x y)
    (h₂ : ∀ x y, Ω x (J y) = Complex.I * Ω x y)
    (hD : D (Complex.I,0) = J (D (1,0))) (z r x : ℂ) :
    Ω (D (z,0)) (D (r,x)) = z * normalContraction Ω D x := by
  have decomp (w : ℂ) : D (w,0) = w.re • D (1,0) + w.im • J (D (1,0)) := by
    rw [← hD,← map_smul,← map_smul,← map_add]
    apply congrArg D
    apply Prod.ext
    · change w = w.re • (1:ℂ) + w.im • Complex.I
      simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im w).symm
    · change (0:ℂ) = w.re • (0:ℂ) + w.im • (0:ℂ)
      simp
  have hsep : D (r,x) = D (r,0) + D (0,x) := by rw [← map_add]; simp
  have hzero : Ω (D (1,0)) (D (r,0)) = 0 := by
    rw [decomp r,map_add,map_smul,map_smul,h₂,halt,mul_zero,smul_zero,smul_zero,add_zero]
  change Ω (D (z,0)) (D (r,x)) = z * Ω (D (1,0)) (D (0,x))
  rw [decomp z,map_add,map_smul,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,h₁,hsep,map_add,hzero,
    zero_add,Complex.real_smul,Complex.real_smul]
  conv_rhs => lhs; rw [← Complex.re_add_im z]
  ring

/-- The quotient identity uses the actual inverse derivative. -/
theorem volume_graph_eq (Ω : V →L[ℝ] V →L[ℝ] ℂ) (J : V →L[ℝ] V)
    (D : C2 →L[ℝ] V) (halt : ∀ x, Ω x x = 0)
    (h₁ : ∀ x y, Ω (J x) y = Complex.I * Ω x y)
    (h₂ : ∀ x y, Ω x (J y) = Complex.I * Ω x y)
    (hD : D (Complex.I,0) = J (D (1,0))) (hi : D.IsInvertible)
    (hpos : 0 < (D.inverse (J (D (0,1)))).2.im)
    (hn : volPlus (normalContraction Ω D 1) (normalContraction Ω D Complex.I) ≠ 0) :
    negativeLine ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp D.inverse) J (D (0,1)) =
      volMinus (normalContraction Ω D 1) (normalContraction Ω D Complex.I) /
      volPlus (normalContraction Ω D 1) (normalContraction Ω D Complex.I) := by
  let g := normalContraction Ω D
  let y := D.inverse (J (D (0,1)))
  have hy : D (y.1,y.2) = J (D (0,1)) :=
    (hi.inverse_apply_eq.mp (show D.inverse (J (D (0,1))) = y from rfl)).symm
  have hg : g y.2 = Complex.I * g 1 := by
    have h := volume_horizontal Ω J D halt h₁ h₂ hD 1 y.1 y.2
    rw [hy,h₂,one_mul] at h
    exact h.symm
  have hrel : volPlus (g 1) (g Complex.I) * (y.2-Complex.I) =
      volMinus (g 1) (g Complex.I) * (conj y.2-Complex.I) := by
    have he := split_normal_covector g y.2
    have ho := split_normal_covector g 1
    rw [hg] at he
    rw [map_one (starRingEnd ℂ),mul_one,mul_one] at ho
    linear_combination Complex.I*ho - he
  have hd : conj y.2 - Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [Complex.conj_im,Complex.I_im] at he
    change 0 < y.2.im at hpos
    linarith
  have haxis : D.inverse (D (0,1)) = (0,1) := hi.inverse_apply_eq.mpr rfl
  unfold negativeLine
  change (y.2-Complex.I*(D.inverse (D (0,1))).2) /
    (conj y.2-Complex.I*conj (D.inverse (D (0,1))).2) = _
  simp only [haxis,map_one,mul_one]
  rw [div_eq_div_iff hd hn]
  exact (mul_comm _ _).trans hrel
end Fibre

end CYDistortion
