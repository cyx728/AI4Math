import ImageLayers.Basic

/-! Fit a weighted diagonal using different factorizations in different slots.
The masks only restrict the diagonal. Off-diagonal entries may be dense. -/
noncomputable section
open Finset
namespace ImageLayers
variable {P : Type}

structure Slot (P : Type) where
  layout : Layout P
  mask : Finset P

def Allowed (s : Slot P) (g : Kernel P) : Prop :=
  Factor s.layout g ∧ 0 ≤ g ∧ ∀ i, i ∉ s.mask → g (i,i) = 0

inductive Fits : List (Slot P) → Kernel P → Prop
  | nil : Fits [] 0
  | cons {s ss g f} : Allowed s g → Fits ss f → Fits (s :: ss) (g + f)

variable [DecidableEq P]

inductive Cover : List (Slot P) → Finset P → Prop
  | nil : Cover [] ∅
  | skip {s ss S} : Cover ss S → Cover (s :: ss) S
  | take {s ss S i} : i ∈ s.mask → Cover ss S → Cover (s :: ss) (insert i S)

omit [DecidableEq P] in
theorem nn_add {f g : Kernel P} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f + g :=
  fun z => add_nonneg (hf z) (hg z)

omit [DecidableEq P] in
theorem Fits.nonneg {ss : List (Slot P)} {f : Kernel P} (hf : Fits ss f) : 0 ≤ f := by
  induction hf with
  | nil => exact le_rfl
  | cons hg _ ih => exact nn_add hg.2.1 ih

omit [DecidableEq P] in
theorem allowed_zero (s : Slot P) : Allowed s 0 := ⟨factor_zero s.layout, le_rfl, by simp⟩

theorem allowed_spike {s : Slot P} {i : P} (hi : i ∈ s.mask) {v : ℝ} (hv : 0 ≤ v) :
    Allowed s (spike i v) := by
  refine ⟨factor_spike _ _ _, spike_nonneg hv i, ?_⟩
  intro j hj
  have h : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp [spike,h]

variable [Fintype P]

theorem one_gain {s : Slot P} {g h : Kernel P} {w : P → ℝ}
    (hg : Allowed s g) (hh : 0 ≤ h) {t : ℝ} (ht : ∀ i ∈ s.mask, w i - h (i,i) ≤ t) :
    loss w h ≤ loss w (h+g) + t^2 := by
  have hb : dot (diag w - h) g ≤ t * tr g := by
    unfold dot tr
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ ≤ ∑ j : P, if i = j then t * g (i,i) else 0 := by
        refine sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst j
          simp only [Pi.sub_apply, diag, if_true]
          by_cases hi : i ∈ s.mask
          · exact mul_le_mul_of_nonneg_right (ht i hi) (hg.2.1 (i,i))
          · simp [hg.2.2 i hi]
        · simp only [Pi.sub_apply, diag, if_neg hij, zero_sub]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hh (i,j))) (hg.2.1 (i,j))
      _ = _ := by simp
  rw [loss_expand]
  nlinarith [factor_trace_sq hg.1, sq_nonneg (t - tr g)]

theorem replace_one {s : Slot P} {g h : Kernel P} (w : P → ℝ)
    (hg : Allowed s g) (hh : 0 ≤ h) :
    loss w h ≤ loss w (h+g) ∨
    ∃ i ∈ s.mask, ∃ v : ℝ, 0 ≤ v ∧ loss w (h + spike i v) ≤ loss w (h+g) := by
  by_cases hp : ∃ i ∈ s.mask, 0 < w i - h (i,i)
  · obtain ⟨j,hj,hp⟩ := hp
    obtain ⟨i,hi,hm⟩ := s.mask.exists_max_image (fun k => w k - h (k,k)) ⟨j,hj⟩
    right
    refine ⟨i,hi,w i - h (i,i), (hp.trans_le (hm j hj)).le, ?_⟩
    have a := one_gain hg hh hm
    rw [loss_expand, energy_spike, dot_spike]
    simp only [Pi.sub_apply, diag, if_true]
    linarith
  · left
    have hn : ∀ i ∈ s.mask, w i - h (i,i) ≤ 0 :=
      fun i hi => le_of_not_gt fun hp' => hp ⟨i,hi,hp'⟩
    simpa using one_gain hg hh hn

/-- Every term can be rounded, even in the presence of an arbitrary
nonnegative background. The conclusion only needs the new diagonal support. -/
theorem round_with_offset (w : P → ℝ) {ss : List (Slot P)} {f : Kernel P}
    (hf : Fits ss f) (h : Kernel P) (hh : 0 ≤ h) :
    ∃ S : Finset P, Cover ss S ∧ ∃ u : Kernel P,
      (∀ i, i ∉ S → u (i,i) = 0) ∧ loss w (h+u) ≤ loss w (h+f) := by
  induction hf generalizing h with
  | nil => exact ⟨∅,.nil,0,by simp,le_rfl⟩
  | @cons s ss g f hg hf ih =>
    rcases replace_one w hg (nn_add hh hf.nonneg) with h0 | ⟨i,hi,v,hv,hv'⟩
    · obtain ⟨S,hS,u,hu,he⟩ := ih h hh
      refine ⟨S,.skip hS,u,hu,he.trans ?_⟩
      rwa [← add_assoc, add_right_comm]
    · obtain ⟨S,hS,u,hu,he⟩ := ih (h + spike i v) (nn_add hh (spike_nonneg hv _))
      refine ⟨insert i S,.take hi hS,spike i v + u,?_,?_⟩
      · intro j hj
        simp only [mem_insert, not_or] at hj
        simp [hu j hj.2, spike, hj.1]
      · rw [← add_assoc]
        apply he.trans
        simpa only [add_assoc, add_comm f] using hv'

end ImageLayers
