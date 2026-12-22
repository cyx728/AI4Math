module
public import UniformFamily
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Draft. Transfer a moving level by a relative change of threshold.
No distributional continuity or compactness of the moving levels is needed. -/

public section
open MeasureTheory Filter Set
open scoped Topology
namespace CYDistortion
set_option maxHeartbeats 900000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

@[expose] noncomputable def levelCharge (μ : Measure X) (f : X → ℝ) (s : ℝ) : ℝ :=
  s^2 * μ.real {x | s ≤ f x}

@[expose] def cofinalLevels (μ : Measure X) (F : ℕ → X → ℝ) : Prop :=
  ∀ q : ℝ, q < 1 → ∀ N : ℕ, ∃ j ≥ N, ∃ s : ℝ, 0 < s ∧ q < levelCharge μ (F j) s

theorem transfer_level {f g : X → ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hm : Measurable (fun x => f x - g x))
    (hi : Integrable (fun x => (f x-g x)^2) μ) :
    (1-a)^2 * levelCharge μ f s ≤ levelCharge μ g ((1-a)*s) +
      (1-a)^2 * ((∫ x, (f x-g x)^2 ∂μ) / a^2) := by
  let D := {x | a*s ≤ f x-g x}
  let G := {x | (1-a)*s ≤ g x}
  have hsub : {x | s ≤ f x} ⊆ G ∪ D := by
    intro x hx
    change s ≤ f x at hx
    change (1-a)*s ≤ g x ∨ a*s ≤ f x-g x
    by_cases h : (1-a)*s ≤ g x
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hbad : (a*s)^2 * μ.real D ≤ ∫ x, (f x-g x)^2 ∂μ := by
    apply event_volume_budget (measurableSet_le measurable_const hm) hi (fun x => sq_nonneg _)
    exact fun x hx => pow_le_pow_left₀ (mul_pos ha hs).le hx 2
  have hbad' : s^2 * μ.real D ≤ (∫ x, (f x-g x)^2 ∂μ) / a^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ha)]
    rw [mul_pow] at hbad
    linarith only [hbad]
  have he := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg s)
  rw [mul_add] at he'
  have hu := mul_le_mul_of_nonneg_left (he'.trans (add_le_add le_rfl hbad')) (sq_nonneg (1-a))
  simpa only [levelCharge,G,mul_pow,mul_add,mul_assoc] using hu

private theorem choose_loss {q : ℝ} (hq : q < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ q < (1-a)^2 := by
  let a := min ((1-q)/4) (1/2)
  have h₁ : 0 < a := lt_min (by linarith) (by norm_num)
  have h₂ : a ≤ (1-q)/4 := min_le_left _ _
  have h₃ : a ≤ 1/2 := min_le_right _ _
  exact ⟨a,h₁,by linarith,by nlinarith [sq_nonneg a]⟩

/-- The entire sequence can be perturbed in L² without changing whether
arbitrarily late levels approach one. Neither family must have bounded
amplitudes. -/
theorem cofinal_transfer {F G : ℕ → X → ℝ}
    (hm : ∀ j, Measurable (fun x => F j x-G j x))
    (hi : ∀ j, Integrable (fun x => (F j x-G j x)^2) μ)
    (hlim : Tendsto (fun j => ∫ x, (F j x-G j x)^2 ∂μ) atTop (𝓝 0))
    (h : cofinalLevels μ F) : cofinalLevels μ G := by
  intro q hq N
  obtain ⟨a,ha,ha',hqa⟩ := choose_loss hq
  have hp : 0 < (1-a)^2 := sq_pos_of_pos (by linarith)
  obtain ⟨p,hp₁,hp₂⟩ := exists_between ((div_lt_one hp).mpr hqa)
  have hgood := (div_lt_iff₀ hp).mp hp₁
  have hzero : Tendsto (fun j => (1-a)^2 * ((∫ x, (F j x-G j x)^2 ∂μ) / a^2))
      atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero] using
      (tendsto_const_nhds (x := (1-a)^2)).mul (hlim.div_const (a^2))
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 _
    (sub_pos.mpr hgood))
  obtain ⟨j,hj,s,hs,hnear⟩ := h p hp₂ (max N K)
  obtain ⟨hjN,hjK⟩ := max_le_iff.mp hj
  refine ⟨j,hjN,(1-a)*s,mul_pos (sub_pos.mpr ha') hs,?_⟩
  have ht := transfer_level hs ha (hm j) (hi j)
  linarith only [ht,hK j hjK,mul_lt_mul_of_pos_left hnear hp]

theorem cofinal_levels_congr_L2 {F G : ℕ → X → ℝ}
    (hm : ∀ j, Measurable (fun x => F j x-G j x))
    (hi : ∀ j, Integrable (fun x => (F j x-G j x)^2) μ)
    (hlim : Tendsto (fun j => ∫ x, (F j x-G j x)^2 ∂μ) atTop (𝓝 0)) :
    cofinalLevels μ F ↔ cofinalLevels μ G := by
  have hsq (j : ℕ) (x : X) : (G j x - F j x)^2 = (F j x - G j x)^2 := sub_sq_comm _ _
  refine ⟨cofinal_transfer hm hi hlim,cofinal_transfer ?_ ?_ ?_⟩
  · intro j
    simpa only [Pi.neg_def,neg_sub] using (hm j).neg
  · simp_rw [hsq]
    exact hi
  · simp_rw [hsq]
    exact hlim

section Compact
variable [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
  [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- For a fixed continuous nonnegative unit-energy amplitude on a
connected probability space, approaching equality forces constancy. -/
theorem fixed_levels_iff (g : X → ℝ) (hg : Continuous g) (h₀ : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => (g x)^2) μ) (he : (∫ x, (g x)^2 ∂μ) = 1) :
    cofinalLevels μ (fun _ => g) ↔ ∀ x, g x = 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨M,hM⟩ := isCompact_range hg |>.bddAbove
    let K := Icc (1/2 : ℝ) M
    let F := fun t x => (g x)^2 / (t:ℝ)^2
    have ht (t : ℝ) (h : t ∈ K) : 0 < t := lt_of_lt_of_le (by norm_num) h.1
    have hmean (t : ℝ) : (∫ x, F t x ∂μ) = 1/t^2 := by
      unfold F
      rw [integral_div,he]
    have hc : ContinuousOn (fun t => ∫ x, F t x ∂μ) K := by
      simp_rw [hmean]
      exact continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun t ht' => (sq_pos_of_pos (ht t ht')).ne')
    have hcost (t : ℝ) (ht' : t ∈ K) (x : X) (hx : t ≤ g x) : 1 ≤ F t x :=
      (one_le_div (sq_pos_of_pos (ht t ht'))).mpr (pow_le_pow_left₀ (ht t ht').le hx 2)
    have hneq (t : ℝ) (ht' : t ∈ K) (_ : {x | t ≤ g x} = Set.univ) :
        ¬ (∀ x, F t x = 1) := by
      intro hall
      have h1 : (1:ℝ)/t^2 = 1 := by
        rw [← hmean,show F t = fun _ => 1 from funext hall,integral_const,probReal_univ,one_smul]
      have he' := (div_eq_iff (sq_pos_of_pos (ht t ht')).ne').mp h1
      apply hn
      intro x
      have hx := (div_eq_iff (sq_pos_of_pos (ht t ht')).ne').mp (hall x)
      nlinarith [h₀ x]
    obtain ⟨q,_,hq,hq'⟩ := uniform_closed_event_family (μ := μ) (K := K)
      isCompact_Icc (fun _ => g) id F (fun _ => continuous_const) (fun _ => hg)
      continuous_id hc (fun t ht' => by rw [hmean]; exact one_div_pos.mpr (sq_pos_of_pos (ht t ht')))
      (fun _ _ => hi.div_const _) (fun _ _ => (hg.pow 2).div_const _)
      (fun _ _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) hcost hneq
    obtain ⟨_,_,s,hs,hlarge⟩ := h (max q (1/4)) (max_lt hq (by norm_num)) 0
    change max q (1/4) < s^2 * μ.real {x | s ≤ g x} at hlarge
    have hm : μ.real {x | s ≤ g x} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have ha : (1:ℝ)/2 ≤ s := by
      nlinarith [(le_max_right q (1/4)).trans_lt hlarge,
        mul_le_of_le_one_right (sq_nonneg s) hm]
    have hb : s ≤ M := by
      by_contra! hlt
      have hz : {x | s ≤ g x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x =>
          not_le.mpr ((hM (Set.mem_range_self x)).trans_lt hlt)
      rw [hz,measureReal_empty,mul_zero] at hlarge
      linarith [(le_max_right q (1/4)).trans_lt hlarge]
    have hq'' := hq' s ⟨ha,hb⟩
    rw [hmean,← mul_div_assoc,mul_one] at hq''
    exact (not_le.mpr ((le_max_left q (1/4)).trans_lt hlarge))
      (by rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos hs)).mp hq'')
  · intro hall q hq N
    refine ⟨N,le_rfl,1,zero_lt_one,?_⟩
    simpa [levelCharge,hall,probReal_univ] using hq

end Compact
end CYDistortion
