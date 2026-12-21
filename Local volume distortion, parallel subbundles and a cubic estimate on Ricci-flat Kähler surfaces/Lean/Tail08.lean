module
public import Pending.GlobalGap06
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Discrete integration of all levels, valid even in the presence of atoms. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 1700000
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [CompactSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem shortfall {q : C(X,ℝ)} {δ t : ℝ} (hδ : δ ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ δ)
    (hb : ∀ s : ℝ, 0 < s → levelCharge μ q s ≤ 1-δ) :
    δ-t ≤ μ.real {x | Real.sqrt (1-t) ≤ q x}ᶜ := by
  have hs := measurableSet_le (measurable_const (a := Real.sqrt (1-t))) q.continuous.measurable
  rw [measureReal_compl hs,probReal_univ]
  let p := μ.real {x | Real.sqrt (1-t) ≤ q x}
  have hp : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases lt_or_eq_of_le (ht'.trans hδ) with h|h
  · have hh := hb _ (Real.sqrt_pos.mpr (sub_pos.mpr h))
    rw [levelCharge,Real.sq_sqrt (sub_nonneg.mpr h.le)] at hh
    change (1-t)*p ≤ 1-δ at hh
    change δ-t ≤ 1-p
    linarith only [hh,mul_le_mul_of_nonneg_left hp ht]
  · change δ-t ≤ 1-p
    linarith

@[expose] noncomputable def triangular (x : ℝ) : ℝ := (1-x^2)^2/(1+x^2)

theorem continuous_triangular (q : C(X,ℝ)) : Continuous (fun x => triangular (q x)) :=
  ((continuous_const.sub (q.continuous.pow 2)).pow 2).div
    (continuous_const.add (q.continuous.pow 2)) (fun x => by positivity)

private theorem shortfall_cost {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : x < Real.sqrt (1-t)) : t^2 ≤ 2*triangular x := by
  have hx' := pow_lt_pow_left₀ hl hx (show 2 ≠ (0:ℕ) by decide)
  rw [Real.sq_sqrt (sub_nonneg.mpr ht')] at hx'
  unfold triangular
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ ht (show t ≤ 1-x^2 by linarith) 2
  linarith only [he,mul_le_mul_of_nonneg_left (show 1+x^2 ≤ 2 by linarith) (sq_nonneg t)]

private theorem mesh_step {q : C(X,ℝ)} {δ : ℝ} (hδ : δ ≤ 1)
    (hq : ∀ x, 0 ≤ q x) (hb : ∀ s : ℝ, 0 < s → levelCharge μ q s ≤ 1-δ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ δ) :
    (∫ x, min (2*triangular (q x)) (a^2) ∂μ) + (δ-b)*(b^2-a^2) ≤
      ∫ x, min (2*triangular (q x)) (b^2) ∂μ := by
  let S := {x | Real.sqrt (1-b) ≤ q x}ᶜ
  have hs : MeasurableSet S :=
    (measurableSet_le measurable_const q.continuous.measurable).compl
  have hi (t : ℝ) : Integrable (fun x => min (2*triangular (q x)) (t^2)) μ :=
    ((continuous_const.mul (continuous_triangular q)).min continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw := pow_le_pow_left₀ ha hab 2
  have hlow : δ-b ≤ μ.real S := shortfall hδ (ha.trans hab) hb' hb
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hw))) ?_
  rw [← smul_eq_mul, ← integral_indicator_const _ hs, ← integral_add (hi a)
    ((integrable_const _).indicator hs)]
  refine integral_mono ((hi a).add ((integrable_const _).indicator hs)) (hi b) ?_
  intro x
  change min (2*triangular (q x)) (a^2) + S.indicator (fun _ => b^2-a^2) x ≤
    min (2*triangular (q x)) (b^2)
  by_cases h : x ∈ S
  · have hx : q x < Real.sqrt (1-b) := lt_of_not_ge h
    have hc := shortfall_cost (hq x) (ha.trans hab) (hb'.trans hδ) hx
    rw [Set.indicator_of_mem h,min_eq_right hc,min_eq_right (hw.trans hc)]
    exact le_of_eq (by ring)
  · rw [Set.indicator_of_notMem h,add_zero]
    exact min_le_min le_rfl hw

theorem integrated_shortfall {q : C(X,ℝ)} {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hq : ∀ x, 0 ≤ q x) (hb : ∀ s : ℝ, 0 < s → levelCharge μ q s ≤ 1-δ) :
    δ^3 ≤ 6 * ∫ x, triangular (q x) ∂μ := by
  have mesh (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : (k:ℝ)*r ≤ δ) :
      δ*((k:ℝ)*r)^2 - 2/3*((k:ℝ)*r)^3 - r*((k:ℝ)*r)^2 ≤
        ∫ x, min (2*triangular (q x)) (((k:ℝ)*r)^2) ∂μ := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,sub_zero]
      exact integral_nonneg fun x => le_min (by unfold triangular; positivity) le_rfl
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
      have ha : 0 ≤ (k:ℝ)*r := by positivity
      have hz : (k:ℝ)*r ≤ (k:ℝ)*r+r := by linarith
      refine le_trans ?_ (mesh_step hδ hq hb ha hz hk)
      linarith only [ih (hz.trans hk),mul_nonneg ha (sq_nonneg r),show 0 ≤ r^3 by positivity]
  by_contra! hf
  let ε := δ^3/3 - 2*(∫ x, triangular (q x) ∂μ)
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (δ^3/ε)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hs : δ/(n:ℝ)*δ^2 < ε := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hn']
    linarith only [(div_lt_iff₀ he).mp hn]
  have hmul := mul_div_cancel₀ δ hn'.ne'
  have hm := mesh (δ/(n:ℝ)) (by positivity) n (le_of_eq hmul)
  rw [hmul] at hm
  have hi : Integrable (fun x => 2*triangular (q x)) μ :=
    (continuous_const.mul (continuous_triangular q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu : (∫ x, min (2*triangular (q x)) (δ^2) ∂μ) ≤ ∫ x, 2*triangular (q x) ∂μ :=
    integral_mono (((continuous_const.mul (continuous_triangular q)).min continuous_const
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hi
      (fun x => min_le_left _ _)
  rw [integral_const_mul] at hu
  unfold ε at hs
  linarith only [hs,hm,hu]

end CYDistortion.Secant
