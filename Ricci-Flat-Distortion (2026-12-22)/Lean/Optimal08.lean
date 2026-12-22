module
public import Ramp08
public import Gap08
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Optimality for the scalar step, with a connected compact base and a
continuous unit-energy function. No geometric realization is assumed. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 2000000

theorem ramp_score {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    h*(1-h) ≤ 1-cutoffWeakScore uniformSegment (testRoot h) := by
  have hu : cutoffWeakScore uniformSegment (testRoot h) ≤ (1-h/2+h^2/4)^2 := by
    unfold cutoffWeakScore cutoffFamilyScore
    apply csSup_le
    · exact ⟨_,_,Set.mem_singleton _,1,zero_lt_one,rfl⟩
    · rintro _ ⟨g,hg,s,hs,rfl⟩
      rw [Set.mem_singleton_iff.mp hg]
      exact testRoot_level h0 h1 s hs
  linarith only [hu,sq_nonneg h, mul_nonneg (show 0 ≤ h^3 by positivity)
    (show 0 ≤ 4-h by linarith)]

theorem ramp_triangular {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    3*(2-h)*(∫ x, triangular (testRoot h x) ∂uniformSegment) ≤ h^3 := by
  have hp (x : Segment) : (2-h)*triangular (testRoot h x) ≤ (1-(testRoot h x)^2)^2 := by
    have ht : 2-h ≤ 1+(testRoot h x)^2 := by
      rw [testRoot_sq h0 h1]
      have hm : ramp h x ≤ h := max_le (sub_le_self h x.property.1) h0
      linarith [sq_nonneg h]
    apply (mul_le_mul_of_nonneg_right ht
      (show 0 ≤ triangular (testRoot h x) by unfold triangular; positivity)).trans
    unfold triangular
    rw [mul_div_cancel₀ _ (by positivity)]
  have hi : Integrable (fun x => triangular (testRoot h x)) uniformSegment :=
    (continuous_triangular _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => (1-(testRoot h x)^2)^2) uniformSegment :=
    ((continuous_const.sub ((testRoot h).continuous.pow 2)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := integral_mono (hi.const_mul (2-h)) hj hp
  rw [integral_const_mul,testRoot_variance h0 h1] at he
  linarith only [he,sq_nonneg (h^2)]

/-- A witness defeating each smaller nonnegative coefficient. -/
theorem defeats_smaller_coefficient {K : ℝ} (hK : 0 ≤ K) (hk : K < 6) :
    ∃ q : C(Segment,ℝ), (∀ x, 0 ≤ q x) ∧ (∫ x, (q x)^2 ∂uniformSegment) = 1 ∧
      K * (∫ x, triangular (q x) ∂uniformSegment) <
        (1-cutoffWeakScore uniformSegment q)^3 := by
  let h := (6-K)/42
  have h0 : 0 < h := by unfold h; linarith
  have h1 : h < 1 := by unfold h; linarith
  have hh : 6-21*h > K := by unfold h; linarith
  have hc : K < 3*(2-h)*(1-h)^3 := by
    have hlin : 1-3*h ≤ (1-h)^3 := by
      linarith only [mul_nonneg (sq_nonneg h) (show 0 ≤ 3-h by linarith)]
    linarith only [hh,mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2-h by linarith),sq_nonneg h]
  refine ⟨testRoot h,fun x => Real.sqrt_nonneg _,testRoot_energy h0.le h1.le,?_⟩
  have hb := pow_le_pow_left₀ (mul_nonneg h0.le (sub_nonneg.mpr h1.le))
    (ramp_score h0.le h1.le) 3
  refine lt_of_lt_of_le ?_ hb
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*(2-h) by linarith)
  linarith only [mul_le_mul_of_nonneg_left (ramp_triangular h0.le h1.le) hK,
    mul_lt_mul_of_pos_right hc (show 0 < h^3 by positivity)]

/-- The optimal constant is already forced by a single continuous
competitor on the unit interval. -/
theorem best_scalar_coefficient (K : ℝ) (hK : 0 ≤ K) :
    (∀ q : C(Segment,ℝ), (∀ x, 0 ≤ q x) → (∫ x, (q x)^2 ∂uniformSegment) = 1 →
      (1-cutoffWeakScore uniformSegment q)^3 ≤
        K * (∫ x, triangular (q x) ∂uniformSegment)) ↔ 6 ≤ K := by
  constructor
  · intro hb
    by_contra! hk
    obtain ⟨q,hq,he,hlt⟩ := defeats_smaller_coefficient hK hk
    exact (not_lt.mpr (hb q hq he)) hlt
  · intro hk q hq he
    have hu : ∀ g ∈ ({(q : Segment → ℝ)} : Set (Segment → ℝ)), (∀ᵐ x ∂uniformSegment, 0 ≤ g x) ∧
        (∫ x, (g x)^2 ∂uniformSegment) = 1 := by
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      exact ⟨Filter.Eventually.of_forall hq,he⟩
    exact (triangular_gap (q := q) hq (Set.mem_singleton _) hu).trans
      (mul_le_mul_of_nonneg_right hk (integral_nonneg (fun x => by unfold triangular; positivity)))

end CYDistortion.Secant
