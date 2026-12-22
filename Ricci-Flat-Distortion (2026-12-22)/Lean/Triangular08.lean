module
public import Pending.GlobalGap06
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A pointwise bound by triangular discrimination of the primitive density
and the constant density. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 2200000

theorem triangular_point {d D q C : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hG : (2+d)*C^2 ≤ D*((2+d*D)*q^2)) :
    (1-q^2)^2/(1+q^2) ≤ q^2+1 + (1+d)*(D*q^2+D) - (2*(2+d))*C := by
  let y := (1+d)*D
  have hy : 0 ≤ y := by unfold y; positivity
  have hdy : D ≤ y := by unfold y; linarith [mul_nonneg hd.le hD]
  have hgram : ((2+d)*C)^2 ≤ ((1+y)^2-(D-1)^2)*q^2 := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_left hG (show 0 ≤ 2+d by positivity)]
  have hpos : 0 < 1+q^2 := by positivity
  apply (div_le_iff₀ hpos).mpr
  rcases le_total 1 y with h | h
  · have hh : (2+d)*C ≤ (1+y)*q := by
      by_contra! he
      have hs := pow_lt_pow_left₀ he (by positivity) (show 2 ≠ (0:ℕ) by decide)
      linarith only [hgram,hs,mul_nonneg (sq_nonneg (D-1)) (sq_nonneg q)]
    have hz : 2*(q-1)^2 ≤ q^2+1 + (1+d)*(D*q^2+D) - (2*(2+d))*C := by
      have hh' := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (q-1))
      unfold y at hh hh'
      linarith only [hh,hh']
    linarith only [mul_le_mul_of_nonneg_right hz hpos.le,sq_nonneg ((q-1)^2)]
  · have hsmall : (1+y)^2-(D-1)^2 ≤ 4*y := by
      linarith only [mul_nonneg (sub_nonneg.mpr hdy)
        (show 0 ≤ 2-D-y by linarith only [hdy,h])]
    have hh := hgram.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg q))
    have hu : 2*(1+q^2)*((2+d)*C) ≤ y*(1+q^2)^2+4*q^2 := by
      by_contra! he
      have hs := pow_lt_pow_left₀ he (by positivity) (show 2 ≠ (0:ℕ) by decide)
      linarith only [hs,mul_le_mul_of_nonneg_left hh (sq_nonneg (2*(1+q^2))),
        sq_nonneg (y*(1+q^2)^2-4*q^2)]
    unfold y at hu
    linarith only [hu]

end CYDistortion.Secant
