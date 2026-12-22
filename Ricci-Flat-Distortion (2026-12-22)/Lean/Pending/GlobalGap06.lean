module
public import Pending.SurfaceSecant06
public import Pending.CutoffLimit06
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The second class is unrestricted. The gap in the weak score of the
first class bounds a mixed fourth moment from below at every distance. -/
public section
open MeasureTheory Filter
namespace CYDistortion.Secant
set_option maxHeartbeats 1400000

theorem harmonic_floor_point {d D q C : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hG : (2+d)*C^2 ≤ D*((2+d*D)*q^2)) :
    (q-1)^2 ≤ q^2+1 + (1+d)*(D*q^2+D) - (2*(2+d))*C := by
  have hx : (2+d)*C ≤ (1+(1+d)*D)*q := by
    by_contra! hf
    have ht := pow_lt_pow_left₀ hf (show 0 ≤ (1+(1+d)*D)*q by positivity)
      (show 2 ≠ (0:ℕ) by decide)
    linarith only [ht,mul_le_mul_of_nonneg_left hG (show 0 ≤ 2+d by positivity),
      sq_nonneg ((D-1)*q)]
  linarith only [hx,mul_nonneg (show 0 ≤ (1+d)*D by positivity) (sq_nonneg (q-1))]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A single explicit level tests the deficit from the entire family.
The cube avoids a choice of a real cube root. -/
theorem family_gap_cube {q : X → ℝ} {A : Set (X → ℝ)} (hm : q ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    ((1-cutoffFamilyScore μ A)/3)^3 ≤ ∫ x, (q x-1)^2 ∂μ := by
  obtain ⟨hu,hl⟩ := cutoff_family_bounds (μ := μ) hm hA
  let Q := cutoffFamilyScore μ A
  let a := (1-Q)/3
  have hQ : 0 ≤ Q := by
    refine le_trans ?_ (hl 1 zero_lt_one)
    exact mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hQ' : Q ≤ 1 := hu
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have ha' : 0 < 1-a := by dsimp only [a]; linarith
  have hrel : 3*a = 1-Q := by dsimp only [a]; ring
  let V := ∫ x, (q x-1)^2 ∂μ
  have hv : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  change a^3 ≤ V
  rcases ha.eq_or_lt with he|hp
  · rw [← he]
    simpa using hv
  have htest := cutoff_level_bound (hA q hm).1 (hA q hm).2 hp
  have hmax : levelCharge μ q (1-a) ≤ Q := hl (1-a) ha'
  by_contra! hbad
  have hr : V/a^2 < a := (div_lt_iff₀ (sq_pos_of_pos hp)).mpr
    (by simpa only [pow_succ, mul_comm] using hbad)
  have he : (1-a)^2 * (V/a^2) < a := by
    have hle : (1-a)^2 ≤ 1 := by nlinarith
    exact lt_of_le_of_lt (mul_le_of_le_one_left (div_nonneg hv (sq_nonneg _)) hle) hr
  change (1-a)^2 ≤ levelCharge μ q (1-a) + (1-a)^2 * (V/a^2) at htest
  linarith only [htest,hmax,he,hrel,sq_nonneg a]

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

private theorem finite_integral {f : X → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem SurfacePeriods.harmonic_floor {d : ℝ} {a q : C(X,ℝ)} (h : SurfacePeriods μ d a q) :
    (∫ x, (q x-1)^2 ∂μ) ≤ (1+d)*((∫ x, a x/d*(q x)^2 ∂μ)-1) := by
  let D := fun x => a x / d
  let N := Real.sqrt (d*(2+d))
  let C := fun x => tripleDot (h.b x) (h.v x) / N
  have hd := h.pos
  have hn : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hD (x : X) : 0 ≤ D x := by
    apply div_nonneg _ hd.le
    by_contra! he
    have hx := pow_lt_pow_left₀ (show 1+a x < 1 by linarith) (h.trace_pos x).le
      (show 2 ≠ (0:ℕ) by decide)
    have hb : 0 ≤ tripleSq (h.b x) := by unfold tripleSq; positivity
    linarith only [hx,hb,h.det x]
  have hG (x : X) : (2+d)*(C x)^2 ≤ D x*((2+d*D x)*(q x)^2) := by
    apply gram_of_coordinates (N := N) hd (h.b x) (h.v x)
    · unfold D
      rw [mul_div_cancel₀ _ hd.ne']
      exact h.det x
    · exact h.primitive x
    · exact mul_div_cancel₀ _ hn.ne'
    · exact Real.sq_sqrt (by positivity)
  have mD : (∫ x, D x ∂μ) = 1 := by
    unfold D
    rw [integral_div,h.mixed_area,div_self hd.ne']
  have mC : (∫ x, C x ∂μ) = 1 := by
    unfold C
    rw [integral_div,h.mixed_primitive]
    exact div_self hn.ne'
  have cD : Continuous D := a.continuous.div_const _
  have iD : Integrable D μ := finite_integral cD
  have iC : Integrable C μ := finite_integral (h.continuous_pair.div_const _)
  have iR : Integrable (fun x => (q x)^2) μ := finite_integral (q.continuous.pow 2)
  have iDR : Integrable (fun x => D x*(q x)^2) μ :=
    finite_integral (cD.mul (q.continuous.pow 2))
  have i₁ : Integrable (fun x => (q x)^2+1) μ := iR.add (integrable_const (1:ℝ))
  have i₂ : Integrable (fun x => (1+d)*(D x*(q x)^2+D x)) μ := (iDR.add iD).const_mul (1+d)
  have i₄ : Integrable (fun x => (q x)^2+1 + (1+d)*(D x*(q x)^2+D x)) μ := i₁.add i₂
  have i₃ := iC.const_mul (2*(2+d))
  have hcomp : (∫ x, (q x-1)^2 ∂μ) ≤
      ∫ x, (q x)^2+1 + (1+d)*(D x*(q x)^2+D x) - (2*(2+d))*C x ∂μ :=
    integral_mono (finite_integral ((q.continuous.sub continuous_const).pow 2))
      ((i₁.add i₂).sub i₃) (fun x => harmonic_floor_point hd (hD x) (h.q_nonneg x) (hG x))
  rw [integral_sub i₄ i₃,integral_add i₁ i₂,integral_add iR (integrable_const 1),
    integral_const_mul,integral_add iDR iD,integral_const_mul,
    integral_const,probReal_univ,one_smul,h.primitive_square,mD,mC] at hcomp
  change _ ≤ (1+d)*((∫ x, D x*(q x)^2 ∂μ)-1)
  linarith only [hcomp]

theorem SurfacePeriods.global_gap {d : ℝ} {a q : C(X,ℝ)} (h : SurfacePeriods μ d a q)
    {A : Set (X → ℝ)} (hm : (q : X → ℝ) ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    (1-cutoffFamilyScore μ A)^3 ≤ 27*(1+d)*((∫ x, a x/d*(q x)^2 ∂μ)-1) := by
  have hs := (family_gap_cube hm hA).trans h.harmonic_floor
  linarith only [hs]

end CYDistortion.Secant
