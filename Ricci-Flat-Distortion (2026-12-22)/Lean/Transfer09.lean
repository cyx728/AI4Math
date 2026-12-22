module
public import Moment09
public import Pending.SecantRigidity07
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower semicontinuity along actual comparisons, with no continuity
assumption on the distribution at the target threshold. -/
public section
open Filter MeasureTheory
open scoped Topology
namespace CYDistortion.Secant
set_option maxHeartbeats 1500000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

theorem scaled_level {a : X → ℝ} {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    levelCharge μ (fun x => Real.sqrt (a x/d)) r =
    (d*r^2)*μ.real {x | d*r^2 ≤ a x}/d := by
  have he : {x | r ≤ Real.sqrt (a x/d)} = {x | d*r^2 ≤ a x} := by
    ext x
    simp only [Set.mem_setOf_eq]
    rw [Real.le_sqrt' hr,le_div_iff₀ hd,mul_comm]
  unfold levelCharge
  rw [he]
  field_simp

theorem level_of_small_comparisons {d : ℕ → ℝ} {a : ℕ → C(X,ℝ)} {q : C(X,ℝ)}
    (hd : Tendsto d atTop (𝓝 0)) (h : ∀ j, SurfacePeriods μ (d j) (a j) q)
    {L : ℝ} (hu : ∀ᶠ j in atTop, ∀ c : ℝ, 0 < c →
      c*μ.real {x | c ≤ a j x}/d j ≤ L)
    {s : ℝ} (hs : 0 < s) : levelCharge μ q s ≤ L := by
  let g := fun j x => Real.sqrt (a j x/d j)
  let E := fun j => ∫ x, (g j x-q x)^2 ∂μ
  have he : Tendsto E atTop (𝓝 0) :=
    square_from_profiles (q := fun _ => q) hd tendsto_const_nhds h
  have aux (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
      (1-b)^2 * levelCharge μ q s ≤ L := by
    have ht : Tendsto (fun j => L+(1-b)^2*(E j/b^2)) atTop (𝓝 L) := by
      simpa using ((he.div_const (b^2)).const_mul ((1-b)^2)).const_add L
    apply ge_of_tendsto ht
    filter_upwards [hu] with j hj
    have hc : Continuous (fun x => q x-g j x) :=
      q.continuous.sub (((a j).continuous.div_const (d j)).sqrt)
    have hi : Integrable (fun x => (q x-g j x)^2) μ :=
      (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := transfer_level (μ := μ) (f := q) (g := g j) hs hb hc.measurable hi
    have hr := mul_pos (sub_pos.mpr hb1) hs
    have hp := (h j).pos
    have eq : (∫ x, (q x-g j x)^2 ∂μ) = E j := by
      unfold E
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [eq] at hm
    apply hm.trans
    refine add_le_add ?_ le_rfl
    unfold g
    rw [scaled_level hp hr]
    exact hj _ (mul_pos hp (sq_pos_of_pos hr))
  have ht : Tendsto (fun b : ℝ => (1-b)^2 * levelCharge μ q s) (𝓝[>] 0)
      (𝓝 (levelCharge μ q s)) := by
    have ht' : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub ht').pow 2).mul_const (levelCharge μ q s)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with b hb hb'
  exact aux b hb hb'

end CYDistortion.Secant
