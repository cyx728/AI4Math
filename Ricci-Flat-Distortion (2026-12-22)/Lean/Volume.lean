module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.IntermediateValue

public section

open MeasureTheory

namespace CYDistortion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The integral of a nonnegative cost bounds the volume of any measurable
    region on which one unit of volume incurs cost at least `a`. -/
theorem event_volume_budget {E : Set X} {F : X → ℝ} {a : ℝ}
    (hE : MeasurableSet E) (hF : Integrable F μ) (h0 : ∀ x, 0 ≤ F x)
    (hEcost : ∀ x ∈ E, a ≤ F x) :
    a * μ.real E ≤ ∫ x, F x ∂μ := by
  classical
  have hi : Integrable (E.indicator (fun _ : X => a)) μ :=
    (integrable_const a).indicator hE
  have hle : ∀ x, E.indicator (fun _ : X => a) x ≤ F x := by
    intro x
    by_cases hx : x ∈ E
    · simpa [hx] using hEcost x hx
    · simpa [hx] using h0 x
  simpa only [integral_indicator_const a hE, smul_eq_mul, mul_comm a]
    using integral_mono hi hF hle

/-- Both trace deficits bound the same exceptional volume. -/
theorem two_trace_volume_budget {E : Set X} {F G : X → ℝ} {a b : ℝ}
    (hE : MeasurableSet E) (hF : Integrable F μ) (hG : Integrable G μ)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hEF : ∀ x ∈ E, a ≤ F x) (hEG : ∀ x ∈ E, b ≤ G x) :
    a * μ.real E ≤ ∫ x, F x ∂μ ∧ b * μ.real E ≤ ∫ x, G x ∂μ :=
  ⟨event_volume_budget hE hF hF0 hEF, event_volume_budget hE hG hG0 hEG⟩

/-- Two disjoint regions consume the same integral budget additively. -/
theorem disjoint_event_volume_budget {E D : Set X} {F : X → ℝ} {a b : ℝ}
    (hE : MeasurableSet E) (hD : MeasurableSet D) (hED : Disjoint E D)
    (hF : Integrable F μ) (h0 : ∀ x, 0 ≤ F x)
    (hEF : ∀ x ∈ E, a ≤ F x) (hDF : ∀ x ∈ D, b ≤ F x) :
    a * μ.real E + b * μ.real D ≤ ∫ x, F x ∂μ := by
  classical
  have hiE : Integrable (E.indicator (fun _ : X => a)) μ :=
    (integrable_const a).indicator hE
  have hiD : Integrable (D.indicator (fun _ : X => b)) μ :=
    (integrable_const b).indicator hD
  have hle : ∀ x, E.indicator (fun _ : X => a) x +
      D.indicator (fun _ : X => b) x ≤ F x := by
    intro x
    by_cases he : x ∈ E
    · have hd : x ∉ D := Set.disjoint_left.mp hED he
      simpa [he, hd] using hEF x he
    · by_cases hd : x ∈ D
      · simpa [he, hd] using hDF x hd
      · simpa [he, hd] using h0 x
  simpa only [Pi.add_apply, integral_add hiE hiD, integral_indicator_const a hE,
    integral_indicator_const b hD, smul_eq_mul, mul_comm a, mul_comm b]
    using integral_mono (hiE.add hiD) hF hle

/-- On a connected space with positive volume on open sets, a continuous
    cost cannot attain the one-event bound at an intermediate event volume. -/
theorem strict_event_volume_budget [TopologicalSpace X] [PreconnectedSpace X]
    [μ.IsOpenPosMeasure] {E : Set X} {F : X → ℝ} {a : ℝ}
    (hE : MeasurableSet E) (hEin : μ E ≠ 0) (hEout : μ Eᶜ ≠ 0)
    (hF : Integrable F μ) (hc : Continuous F) (h0 : ∀ x, 0 ≤ F x)
    (ha : 0 < a) (hEF : ∀ x ∈ E, a ≤ F x) :
    a * μ.real E < ∫ x, F x ∂μ := by
  classical
  refine lt_of_le_of_ne (event_volume_budget hE hF h0 hEF) ?_
  intro heq
  let cost := E.indicator (fun _ : X => a)
  have hi : Integrable cost μ := (integrable_const a).indicator hE
  have hle : ∀ x, cost x ≤ F x := by
    intro x
    by_cases hx : x ∈ E
    · simpa [cost, hx] using hEF x hx
    · simpa [cost, hx] using h0 x
  have hInt : ∫ x, cost x ∂μ = ∫ x, F x ∂μ := by
    simpa only [cost, integral_indicator_const a hE, smul_eq_mul, mul_comm a] using heq
  have hEq : cost =ᵐ[μ] F :=
    (integral_eq_iff_of_ae_le hi hF (Filter.Eventually.of_forall hle)).mp hInt
  -- Almost everywhere, F takes the value zero or a. The same follows
  -- everywhere by applying continuity to the polynomial z*(z-a).
  have hPolyAE : (fun x => F x * (F x - a)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hEq] with x hx
    rw [← hx]
    by_cases h : x ∈ E <;> simp [cost, h]
  have hPoly := Measure.eq_of_ae_eq hPolyAE (hc.mul (hc.sub continuous_const)) continuous_const
  obtain ⟨p, hp, hep⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hEin (ae_restrict_of_ae hEq)
  obtain ⟨q, hq, heq'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hEout (ae_restrict_of_ae hEq)
  have hFp : F p = a := by simpa [cost, hp] using hep.symm
  have hq' : q ∉ E := hq
  have hFq : F q = 0 := by simpa [cost, hq'] using heq'.symm
  have hmid : a / 2 ∈ Set.Icc (F q) (F p) := by
    rw [hFq, hFp]
    exact ⟨(half_pos ha).le, (half_lt_self ha).le⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ q p hc hmid
  have h := congrFun hPoly r
  change F r * (F r - a) = 0 at h
  rw [hr] at h
  exact (mul_ne_zero (half_pos ha).ne' (sub_ne_zero.mpr (half_lt_self ha).ne)) h

end CYDistortion
