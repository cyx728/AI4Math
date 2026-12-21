module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two values of the squared amplitude, with weights t and 1-t.
This is a probability model. Geometric realization on K3 is a separate problem.
Draft source, not yet checked by Lean.
-/

public section
namespace CYDistortion

/-- The threshold s is in squared-amplitude units. Both atoms count at equality. -/
@[expose] noncomputable def twoLevelScore (t a b s : ℝ) : ℝ :=
  s * ((if s ≤ a then t else 0) + (if s ≤ b then 1-t else 0))

@[expose] noncomputable def twoLevelConstant (t a b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s : ℝ, 0 ≤ s ∧ r = twoLevelScore t a b s}

/-- This includes intermediate thresholds and thresholds above both atoms. -/
theorem two_level_sup {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    twoLevelConstant t a b = max a ((1-t)*b) := by
  let S := {r : ℝ | ∃ s : ℝ, 0 ≤ s ∧ r = twoLevelScore t a b s}
  have hlow : a ∈ S := by
    refine ⟨a,ha,?_⟩
    rw [twoLevelScore,if_pos le_rfl,if_pos hab]
    ring
  have hup : max a ((1-t)*b) ∈ upperBounds S := by
    rintro _ ⟨s,_,rfl⟩
    unfold twoLevelScore
    by_cases h : s ≤ a
    · rw [if_pos h,if_pos (h.trans hab),show t+(1-t) = 1 by ring,mul_one]
      exact h.trans (le_max_left _ _)
    rw [if_neg h,zero_add]
    by_cases k : s ≤ b
    · rw [if_pos k,mul_comm]
      exact (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr ht')).trans (le_max_right _ _)
    rw [if_neg k,mul_zero]
    exact ha.trans (le_max_left _ _)
  have hb : 0 ≤ b := ha.trans hab
  have hhigh : twoLevelScore t a b b ∈ S := ⟨b,hb,rfl⟩
  have he : (1-t)*b ≤ twoLevelScore t a b b := by
    rw [twoLevelScore,if_pos (le_refl b),mul_comm (1-t)]
    have hweight : 0 ≤ (if b ≤ a then t else 0) := by
      split
      · exact ht
      · exact le_rfl
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hweight) hb
  change sSup S = _
  have hbd : BddAbove S := ⟨_,hup⟩
  exact le_antisymm (csSup_le ⟨a,hlow⟩ (fun _ hr => hup hr))
    (max_le (le_csSup hbd hlow) (he.trans (le_csSup hbd hhigh)))

/-- No tail assumption is needed for the minimax inequality. -/
theorem two_level_minimax {t a b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : t*a + (1-t)*b = 1) :
    1 ≤ (1+t) * twoLevelConstant t a b ∧ twoLevelConstant t a b ≤ 1 := by
  rw [two_level_sup ht.le ht'.le ha hab]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left a ((1-t)*b)) ht.le
  have h₂ := le_max_right a ((1-t)*b)
  have h₃ := mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht'.le)
  have h₄ := mul_nonneg ht.le ha
  exact ⟨by linarith only [hm,h₁,h₂],
    max_le (by linarith only [hm,h₃]) (by linarith only [hm,h₄])⟩

/-- Equality means that the two candidate thresholds give identical scores. -/
theorem two_level_equality {t a b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : t*a + (1-t)*b = 1) :
    (1+t) * twoLevelConstant t a b = 1 ↔ a = (1-t)*b := by
  rw [two_level_sup ht.le ht'.le ha hab]
  constructor
  · intro h
    rcases lt_trichotomy a ((1-t)*b) with hl | he | hg
    · rw [max_eq_right hl.le] at h
      linarith only [hm,h,mul_lt_mul_of_pos_left hl ht]
    · exact he
    · rw [max_eq_left hg.le] at h
      linarith only [hm,h,hg]
  · intro h
    rw [max_eq_left h.ge]
    linarith only [hm,h]

/-- A normalized extremizer for every weight strictly between zero and one. -/
theorem two_level_extremizer {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let a := 1/(1+t)
    let b := 1/(1-t^2)
    0 < a ∧ a ≤ b ∧ t*a + (1-t)*b = 1 ∧
      twoLevelConstant t a b = a ∧
      1 - twoLevelConstant t a b = t/(1+t) ∧
      t/2 ≤ 1 - twoLevelConstant t a b ∧ 1 - twoLevelConstant t a b ≤ t := by
  dsimp only
  have hp : 0 < 1+t := by linarith
  have hd : 0 < 1-t^2 := by
    rw [show 1-t^2 = (1-t)*(1+t) by ring]
    exact mul_pos (sub_pos.mpr ht') hp
  have ha := div_pos zero_lt_one hp
  have hb := div_pos zero_lt_one hd
  have he : (1-t)*(1/(1-t^2)) = 1/(1+t) := by
    rw [← mul_div_assoc, div_eq_div_iff hd.ne' hp.ne']
    ring
  have hab : 1/(1+t) ≤ 1/(1-t^2) := by
    calc
      _ = (1-t)*(1/(1-t^2)) := he.symm
      _ ≤ _ := mul_le_of_le_one_left hb.le (sub_le_self _ ht.le)
  have hm : t*(1/(1+t)) + (1-t)*(1/(1-t^2)) = 1 := by
    rw [he,← mul_div_assoc,← add_div,div_eq_iff hp.ne']
    ring
  refine ⟨ha,hab,hm,?_⟩
  rw [two_level_sup ht.le ht'.le ha.le hab,he,max_self]
  have hg : 1 - 1/(1+t) = t/(1+t) := by
    rw [sub_eq_iff_eq_add,← add_div,eq_div_iff hp.ne']
    ring
  rw [hg]
  refine ⟨rfl,rfl,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ht'.le ht.le]
  · linarith only [sq_nonneg t]

/-- One atom of a radial frame. Here c is the absolute deviation of
the squared amplitude from one, and w is the probability of the atom. -/
theorem radial_atom_tail {s r w c : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (he : c^2 = (1-r^2)^2) :
    s * (if s^2 < 3*(1-r)^2 then w else 0) ≤ 2*c*w := by
  by_cases h : s^2 < 3*(1-r)^2
  · rw [if_pos h]
    apply mul_le_mul_of_nonneg_right _ hw
    have h₁ := mul_nonneg (sq_nonneg (1-r)) (mul_nonneg hr (show 0 ≤ r+2 by linarith))
    have h₂ : (1-r)^2 ≤ c^2 := by linarith only [he,h₁]
    by_contra hbad
    have h₃ := mul_pos (sub_pos.mpr (lt_of_not_ge hbad)) (show 0 < s+2*c by linarith)
    linarith only [h,h₂,h₃,sq_nonneg c]
  rw [if_neg h,mul_zero]
  exact mul_nonneg (by linarith) hw

/-- Use amplitudes u,v with the extremal squared values. For the radial
frame (0,(1-r)I), every column has squared norm (1-r)^2. The same
weak bound therefore holds at every positive threshold for all columns. -/
theorem two_level_column_tail {t u v : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u^2 = 1/(1+t)) (hb : v^2 = 1/(1-t^2))
    (s : ℝ) :
    s * ((if s^2 < 3*(1-u)^2 then t else 0) +
         (if s^2 < 3*(1-v)^2 then 1-t else 0)) ≤ 4*t^2 := by
  have h := two_level_extremizer ht ht'
  dsimp only at h
  obtain ⟨_,hab,hm,_,_,_,_⟩ := h
  rw [← ha,← hb] at hab hm
  have hl : 0 ≤ 1-u^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht'.le)]
  have hh : 0 ≤ v^2-1 := by
    linarith only [hm,mul_le_mul_of_nonneg_left hab ht.le]
  have hlo := radial_atom_tail (s := s) hu ht.le hl rfl
  have hhi := radial_atom_tail (s := s) hv (sub_nonneg.mpr ht'.le) hh (by ring)
  have hu' : u^2*(1+t) = 1 := (eq_div_iff (by linarith : (1:ℝ)+t ≠ 0)).mp ha
  have hsmall : 1-u^2 ≤ t := by
    linarith only [hu',mul_nonneg ht.le hl]
  linarith only [hlo,hhi,hm,mul_le_mul_of_nonneg_left hsmall ht.le]

end CYDistortion
