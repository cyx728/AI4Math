module
public import KummerFrame
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
public section
open MeasureTheory Set
namespace CYDistortion
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- All unit directions simultaneously, with no choice of eigenvector.
The mass estimates use outer measures and do not need a measurability
assumption for the uncountable intersection. -/
@[expose] noncomputable def frameBulk (F : X → CorrectionRows) (t : ℝ) : Set X :=
  {p | ∀ v, tripleSq v = 1 →
      (1-t)^2 ≤ directionArea (F p) v ∧ directionArea (F p) v ≤ (1+t)^2}

@[expose] noncomputable def columnLoss (μ : Measure X) (F : X → CorrectionRows)
    (t : ℝ) (i : FlatTriple → ℝ) : ℝ :=
  μ.real {p | t^2 < 3 * columnSq (F p) i}

theorem joint_frame_tail (F : X → CorrectionRows) {t : ℝ} (ht : 0 < t) (hs : 2*t ≤ 1) :
    μ.real (frameBulk F t)ᶜ ≤ columnLoss μ F t FlatTriple.x +
      columnLoss μ F t FlatTriple.y + columnLoss μ F t FlatTriple.z := by
  let bad := fun i => {p | t^2 < 3 * columnSq (F p) i}
  have hsub : (frameBulk F t)ᶜ ⊆ (bad FlatTriple.x ∪ bad FlatTriple.y) ∪ bad FlatTriple.z := by
    intro p hp
    apply bad_direction_covered F ht hs
    change ¬ (∀ v, tripleSq v = 1 →
      (1-t)^2 ≤ directionArea (F p) v ∧ directionArea (F p) v ≤ (1+t)^2) at hp
    by_contra h
    apply hp
    intro v hv
    exact ⟨le_of_not_gt (fun he => h ⟨v,hv,Or.inl he⟩),
      le_of_not_gt (fun he => h ⟨v,hv,Or.inr he⟩)⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

/-- Restricted common lower-tail functional. The threshold ranges over
[0,1], with all directions tested on the same set. -/
@[expose] noncomputable def frameConstant (μ : Measure X) (F : X → CorrectionRows) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = (1-t)^2 * μ.real (frameBulk F t)}

theorem frame_constant_le (F : X → CorrectionRows) :
    frameConstant μ F ≤ 1 := by
  apply csSup_le
  · exact ⟨_,0,le_rfl,zero_le_one,rfl⟩
  rintro _ ⟨t,ht,ht',rfl⟩
  have h₁ : μ.real (frameBulk F t) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-t))
  rw [mul_one] at h₂
  exact h₂.trans (pow_le_one₀ (sub_nonneg.mpr ht') (sub_le_self _ ht))

/-- An unconditional finite-scale estimate in terms of the three measured
column errors. No bulk lower bound is assumed. -/
theorem frame_deficit (F : X → CorrectionRows) {t : ℝ} (ht : 0 < t) (hs : 2*t ≤ 1) :
    1 - frameConstant μ F ≤ 2*t + (columnLoss μ F t FlatTriple.x +
      columnLoss μ F t FlatTriple.y + columnLoss μ F t FlatTriple.z) := by
  have hsub : 1 ≤ μ.real (frameBulk F t) + μ.real (frameBulk F t)ᶜ := by
    simpa only [union_compl_self,probReal_univ] using
      (measureReal_union_le (μ := μ) (frameBulk F t) (frameBulk F t)ᶜ)
  have hb : (1-t)^2 * μ.real (frameBulk F t) ≤ frameConstant μ F := by
    apply le_csSup
    · refine ⟨1,?_⟩
      rintro _ ⟨s,hs₁,hs₂,rfl⟩
      have h₁ : μ.real (frameBulk F s) ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
        (by rw [mul_one]; exact pow_le_one₀ (sub_nonneg.mpr hs₂) (sub_le_self _ hs₁))
    · exact ⟨t,ht.le,by linarith,rfl⟩
  have hl := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hsub) (sq_nonneg (1-t))
  have hg := tail_gap_bound (m := μ.real (frameBulk F t)ᶜ) ht.le hs measureReal_nonneg
  linarith only [hb,hl,hg,joint_frame_tail μ F ht hs]

end CYDistortion

