module
public import OneSided09
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A compensated pointwise inequality. The compensating term integrates
to exactly the same covariance as the original Gram deficit. -/
public section
namespace CYDistortion.Secant
set_option maxHeartbeats 3800000

private theorem young_pair {a b r z t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (ht : 0 < t) (hz : z^2 ≤ r*a*b) :
    2*t*z ≤ t^2*a+r*b := by
  by_contra! he
  have h := pow_lt_pow_left₀ he (by positivity) (show 2 ≠ (0:ℕ) by decide)
  linarith only [h,mul_le_mul_of_nonneg_left hz (sq_nonneg (2*t)),sq_nonneg (t^2*a-r*b)]

private theorem choose_slope {m : ℝ} (hm : 1 ≤ m) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (3*m+1)*(m+1)*p = 2*m+1 ∧
      15*m/8 ≤ (3*m+1)*(m+1)*p*(1-p) := by
  have hm0 : 0 < m := by linarith
  let p := (2*m+1)/((3*m+1)*(m+1))
  have hp : (3*m+1)*(m+1)*p = 2*m+1 := mul_div_cancel₀ _ (by positivity)
  refine ⟨p,by unfold p; positivity,?_,hp,?_⟩
  · unfold p
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [hp]
    unfold p
    field_simp
    linarith only [mul_nonneg hm0.le
      (mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3*m-1 by linarith))]

theorem compensated_point {m D q z : ℝ} (hm : 1 ≤ m) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hz : z^2 ≤ ((1+m*D)^2-(D-1)^2)*q^2) :
    15*m/8 * lowLoss q ≤ (3*m+1)*((1+m*D)*(1+q^2)-2*z)-m*((D-1)*(q^2-1)) := by
  let A := 1+m*D
  let v := 1-D
  let u := 1-q^2
  let F := A*(1+q^2)-2*z
  have hm0 : 0 < m := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have ha : 0 ≤ A-v := by unfold A v; nlinarith
  have hb : 0 ≤ A+v := by unfold A v; nlinarith
  have hgram : z^2 ≤ q^2*(A-v)*(A+v) := by unfold A v; linarith only [hz]
  have hbase : A*(1-q)^2 ≤ F := by
    have hh : z ≤ A*q := by
      by_contra! he
      have ht := pow_lt_pow_left₀ he (by positivity) (show 2 ≠ (0:ℕ) by decide)
      linarith only [ht,hgram,mul_nonneg (sq_nonneg v) (sq_nonneg q)]
    unfold F
    linarith only [hh]
  have hF : 0 ≤ F := (mul_nonneg hA (sq_nonneg _)).trans hbase
  rw [show (D-1)*(q^2-1) = v*u by unfold u v; ring]
  change 15*m/8 * (max u 0)^2 ≤ (3*m+1)*F-m*(v*u)
  rcases le_total u 0 with hu|hu
  · rw [max_eq_right hu,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero]
    have h := young_pair ha hb (sq_nonneg q) zero_lt_one hgram
    have hf : v*u ≤ F := by unfold F u; linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left hf hm0.le,
      mul_nonneg (show 0 ≤ 2*m+1 by positivity) hF]
  rw [max_eq_left hu]
  rcases le_total v 0 with hv|hv
  · have hq1 : q ≤ 1 := by unfold u at hu; nlinarith
    have hh : u^2 ≤ 4*(1-q)^2 := by
      rw [show u = (1-q)*(1+q) by unfold u; ring,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have hA' : 1+m ≤ A := by unfold A; unfold v at hv; nlinarith
    have hm' : 15*m/8*4 ≤ (3*m+1)*(1+m) := by nlinarith [sq_nonneg (m-1)]
    have hf : 15*m/8 * u^2 ≤ (3*m+1)*F := calc
      _ ≤ 15*m/8 * (4*(1-q)^2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (3*m+1)*(A*(1-q)^2) := by
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (hm'.trans (mul_le_mul_of_nonneg_left hA' (by positivity))) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
    exact hf.trans ((le_sub_self_iff _).2
      (mul_nonpos_of_nonneg_of_nonpos hm0.le (mul_nonpos_of_nonpos_of_nonneg hv hu)))
  obtain ⟨p,hp,hp1,hs,hc⟩ := choose_slope hm
  let t := 1-p*u
  have hu1 : u ≤ 1 := by unfold u; linarith [sq_nonneg q]
  have ht : 0 < t := sub_pos.mpr ((mul_le_of_le_one_right hp.le hu1).trans_lt hp1)
  have ht1 : t ≤ 1 := sub_le_self _ (mul_nonneg hp.le hu)
  have hy := young_pair ha hb (sq_nonneg q) ht hgram
  have hj : A*(1-t)*(t-q^2)+v*(t^2-q^2) ≤ t*F := by unfold F; linarith only [hy]
  have he :
      (3*m+1)*(A*(1-t)*(t-q^2)+v*(t^2-q^2))-t*m*(v*u) =
      (3*m+1)*(m+1)*p*(1-p)*u^2 + (3*m+1)*(m-1)*p*v*u*q^2 := by
    rw [show A = m+1-m*v by unfold A v; ring]
    have heq := congrArg (fun r : ℝ => r*(v*u*t)) hs
    unfold t at heq ⊢
    unfold u at heq ⊢
    linarith only [heq]
  have hrem : 0 ≤ (3*m+1)*(m-1)*p*v*u*q^2 := by
    have hm1 := sub_nonneg.mpr hm
    positivity
  apply le_of_mul_le_mul_left _ ht
  have hmain := mul_le_mul_of_nonneg_right hc (sq_nonneg u)
  have hlt := mul_le_of_le_one_left (show 0 ≤ 15*m/8*u^2 by positivity) ht1
  linarith only [he,hmain,hlt,hrem,mul_le_mul_of_nonneg_left hj (show 0 ≤ 3*m+1 by positivity)]

end CYDistortion.Secant
