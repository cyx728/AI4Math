module
public import Pending.SecantEnergy06
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the surface Gram inequality to strong L² comparison and
a criterion for arbitrary moving levels. -/
public section
open Filter MeasureTheory
open scoped Topology
namespace CYDistortion.Secant
set_option maxHeartbeats 1200000

theorem comparison {d p q C : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : (2+d)*C^2 ≤ p^2*((2+d*p^2)*q^2)) :
    (p-q)^2 ≤ 2*(p^2 + q^2 - 2*C) + (2*d)*(p^2*q^2) := by
  let c := Real.sqrt ((2+d*p^2)/(2+d))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc' : (2+d)*c^2 = 2+d*p^2 := by
    dsimp only [c]
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hC : C ≤ p*c*q := by
    have hs' : C^2 ≤ (p*c*q)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2+d by positivity)
      calc
        _ ≤ _ := hs
        _ = p^2*(((2+d)*c^2)*q^2) := by rw [hc']
        _ = _ := by ring
    by_contra! hgt
    exact (not_lt.mpr hs') (pow_lt_pow_left₀ hgt (by positivity) (by decide))
  have hc₀ : 4*c*(c-1) ≤ 2*d*p^2 := by
    rcases le_total c 1 with hl|hl
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl))
        (by positivity)
    · linarith only [hc',hl,mul_nonneg hd.le (sq_nonneg c)]
  linarith only [hC,sq_nonneg (p+q-2*c*q),mul_le_mul_of_nonneg_right hc₀ (sq_nonneg q)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem comparison_integral {d : ℝ} (hd : 0 < d) {p q C : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, (2+d)*(C x)^2 ≤ (p x)^2*((2+d*(p x)^2)*(q x)^2))
    (ip : Integrable (fun x => (p x)^2) μ) (iq : Integrable (fun x => (q x)^2) μ)
    (iC : Integrable C μ) (ipq : Integrable (fun x => (p x)^2*(q x)^2) μ)
    (idiff : Integrable (fun x => (p x-q x)^2) μ)
    (mp : (∫ x, (p x)^2 ∂μ) = 1) (mq : (∫ x, (q x)^2 ∂μ) = 1)
    (mC : (∫ x, C x ∂μ) = 1) :
    (∫ x, (p x-q x)^2 ∂μ) ≤ (2*d)*(∫ x, (p x)^2*(q x)^2 ∂μ) := by
  have i₀ : Integrable (fun x => (p x)^2+(q x)^2) μ := ip.add iq
  have i₁ : Integrable (fun x => (p x)^2+(q x)^2-2*C x) μ := i₀.sub (iC.const_mul 2)
  refine le_trans (integral_mono idiff ((i₁.const_mul 2).add (ipq.const_mul (2*d)))
    (fun x => comparison hd (hp x) (hq x) (h x))) ?_
  change (∫ x, 2*((p x)^2+(q x)^2-2*C x) + (2*d)*((p x)^2*(q x)^2) ∂μ) ≤ _
  rw [integral_add (i₁.const_mul 2) (ipq.const_mul (2*d)),
    integral_const_mul,integral_sub i₀ (iC.const_mul 2),
    integral_add ip iq,integral_const_mul,integral_const_mul,mp,mq,mC]
  exact le_of_eq (by ring)

/-- The sufficient error condition allows growth of the mixed fourth
moment. A uniform pointwise bound on q is unnecessary. -/
theorem strong_comparison {d : ℕ → ℝ} {p q C : ℕ → X → ℝ}
    (hd : ∀ j, 0 < d j) (hp : ∀ j x, 0 ≤ p j x) (hq : ∀ j x, 0 ≤ q j x)
    (h : ∀ j x, (2+d j)*(C j x)^2 ≤ (p j x)^2*((2+d j*(p j x)^2)*(q j x)^2))
    (ip : ∀ j, Integrable (fun x => (p j x)^2) μ)
    (iq : ∀ j, Integrable (fun x => (q j x)^2) μ)
    (iC : ∀ j, Integrable (C j) μ)
    (ipq : ∀ j, Integrable (fun x => (p j x)^2*(q j x)^2) μ)
    (idiff : ∀ j, Integrable (fun x => (p j x-q j x)^2) μ)
    (mp : ∀ j, (∫ x, (p j x)^2 ∂μ) = 1) (mq : ∀ j, (∫ x, (q j x)^2 ∂μ) = 1)
    (mC : ∀ j, (∫ x, C j x ∂μ) = 1)
    (hsmall : Tendsto (fun j => d j*(∫ x, (p j x)^2*(q j x)^2 ∂μ)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (p j x-q j x)^2 ∂μ) atTop (𝓝 0) := by
  have hb := (tendsto_const_nhds (x := (2:ℝ))).mul hsmall
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun j => integral_nonneg (fun x => sq_nonneg _)) ?_
  intro j
  simpa only [mul_assoc] using comparison_integral (hd j) (hp j) (hq j) (h j)
    (ip j) (iq j) (iC j) (ipq j) (idiff j) (mp j) (mq j) (mC j)

section Compact
variable [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
  [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

theorem levels_of_tangent_limit {p q : ℕ → X → ℝ} {g : X → ℝ}
    (hm : ∀ j, Measurable (fun x => p j x-q j x))
    (hi : ∀ j, Integrable (fun x => (p j x-q j x)^2) μ)
    (hs : Tendsto (fun j => ∫ x, (p j x-q j x)^2 ∂μ) atTop (𝓝 0))
    (hm' : ∀ j, Measurable (fun x => q j x-g x))
    (hi' : ∀ j, Integrable (fun x => (q j x-g x)^2) μ)
    (hs' : Tendsto (fun j => ∫ x, (q j x-g x)^2 ∂μ) atTop (𝓝 0))
    (hg : Continuous g) (h₀ : ∀ x, 0 ≤ g x)
    (ig : Integrable (fun x => (g x)^2) μ) (mg : (∫ x, (g x)^2 ∂μ) = 1) :
    cofinalLevels μ p ↔ ∀ x, g x = 1 :=
  (cofinal_levels_congr_L2 hm hi hs).trans
    ((cofinal_levels_congr_L2 (G := fun _ => g) hm' hi' hs').trans
      (fixed_levels_iff g hg h₀ ig mg))

end Compact
end CYDistortion.Secant
