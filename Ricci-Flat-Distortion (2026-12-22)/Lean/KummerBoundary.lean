module
public import KummerTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open MeasureTheory Matrix Filter
open scoped ComplexOrder Topology
namespace CYDistortion

abbrev SurfaceMatrix := Matrix (Fin 2) (Fin 2) ℂ

@[expose] noncomputable def lineArea (A : SurfaceMatrix) (z : Fin 2 → ℂ) : ℝ :=
  (∑ i, star (z i) * (A *ᵥ z) i).re

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Includes both directions of comparison, and quantifies over nonzero vectors. -/
@[expose] def surfaceEvent (v : ℝ) (A B : X → SurfaceMatrix) : Set X :=
  {p | ∃ z : Fin 2 → ℂ, z ≠ 0 ∧
    (v * lineArea (A p) z ≤ lineArea (B p) z ∨ v * lineArea (B p) z ≤ lineArea (A p) z)}

theorem first_coordinate_in_event (v : ℝ) (A B : X → SurfaceMatrix) :
    {p | (B p 0 0).re < v * (A p 0 0).re}ᶜ ⊆ surfaceEvent v A B := by
  intro p hp
  change ¬ (B p 0 0).re < v * (A p 0 0).re at hp
  refine ⟨![1,0], ?_, Or.inl ?_⟩
  · intro he
    simpa using congrFun he 0
  · simpa [lineArea, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using le_of_not_gt hp

/-- Universal bound for the actual two-sided event. The trace discrepancy
remains explicit. Neither an intersection identity nor event convergence is
postulated for the arbitrary determinant-one fields. -/
theorem surface_event_with_trace_error {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (A B : X → SurfaceMatrix)
    (hA : ∀ p, (A p).PosDef) (hB : ∀ p, (B p).PosDef)
    (hdA : ∀ p, (A p).det = 1) (hdB : ∀ p, (B p).det = 1)
    (hf : Integrable (fun p => productTraceLoss (v*(1+t^2)^2) (A p) (B p)) μ)
    (hm : MeasurableSet {p | (B p 0 0).re < v*(A p 0 0).re}) :
    let a := v*(1+t^2)^2
    let δ := (∫ p, productTraceLoss a (A p) (B p) ∂μ) -
      2*(intersectionSlice (exceptionalPath 1 (t^3)) (1,1,0) +
        intersectionSlice (exceptionalPath a (t^3)) (a,1/a,0) - 2)
    1 - t^2*(1+t^2) - δ*(1+t^2)/(2*((1+t^2)-1)^2) ≤ μ.real (surfaceEvent v A B) := by
  dsimp only
  have hs : 1 < 1 + t^2 := lt_add_of_pos_right _ (sq_pos_of_pos ht)
  have h := first_line_missed_volume hv hs A B hA hB hdA hdB hf hm
  have hcomp := measureReal_add_measureReal_compl (μ := μ) hm
  rw [probReal_univ] at hcomp
  have htrace := (exceptional_path_intersections (a := v*(1+t^2)^2) (by positivity) (t^3)).2.2.2
  rw [htrace, sub_mul, sub_div]
  apply le_trans _ (measureReal_mono (μ := μ) (first_coordinate_in_event v A B))
  linarith only [hcomp,h,exceptional_trace_rate ht]

/-- The intersection-normalized lower bound with no trace error beats every
q < 1 eventually, with one parameter t for both background and comparison. -/
theorem boundary_scalar_strict {v q : ℝ} (hv : 1 < v) (hq : q < 1) :
    ∀ᶠ t : ℝ in 𝓝 0,
    q * ((intersectionSlice (exceptionalPath 1 (t^3))
      (exceptionalPath (v*(1+t^2)^2) (t^3)) - 1)/2) <
      kummerMidpointDeficit v * (1 - t^2*(1+t^2)) := by
  have hv₀ : 0 < v := lt_trans zero_lt_one hv
  have hpos : 0 < kummerMidpointDeficit v := by
    rw [kummer_deficit_formula hv₀]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hv)) (by positivity)
  have ha : Tendsto (fun t : ℝ => v*(1+t^2)^2) (𝓝 0) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => v*(1+t^2)^2) :=
      continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).pow 2)
    simpa using hc.tendsto 0
  have hb : Tendsto (fun t : ℝ => kummerMidpointDeficit (v*(1+t^2)^2))
      (𝓝 0) (𝓝 (kummerMidpointDeficit v)) := by
    unfold kummerMidpointDeficit
    exact ((((tendsto_const_nhds.add ha).div_const 2).mul
      ((tendsto_const_nhds.add (ha.inv₀ hv₀.ne')).div_const 2)).sub tendsto_const_nhds)
  have hp : Tendsto (fun t : ℝ => 1+(t^3)^2) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => 1+(t^3)^2) :=
      continuous_const.add ((continuous_id.pow 3).pow 2)
    simpa using hc.tendsto 0
  have hl : Tendsto (fun t : ℝ => q*((1+(t^3)^2)*kummerMidpointDeficit (v*(1+t^2)^2)))
      (𝓝 0) (𝓝 (q*kummerMidpointDeficit v)) := by
    simpa using (tendsto_const_nhds (x := q)).mul (hp.mul hb)
  have hr : Tendsto (fun t : ℝ => kummerMidpointDeficit v * (1-t^2*(1+t^2)))
      (𝓝 0) (𝓝 (kummerMidpointDeficit v)) := by
    have hc : Continuous (fun t : ℝ => kummerMidpointDeficit v * (1-t^2*(1+t^2))) :=
      continuous_const.mul (continuous_const.sub ((continuous_id.pow 2).mul
        (continuous_const.add (continuous_id.pow 2))))
    simpa using hc.tendsto 0
  filter_upwards [hl.eventually_lt hr (mul_lt_of_lt_one_left hpos hq)] with t h
  rw [(exceptional_path_intersections (a := v*(1+t^2)^2) (by positivity) (t^3)).2.2.1]
  exact h

end CYDistortion
