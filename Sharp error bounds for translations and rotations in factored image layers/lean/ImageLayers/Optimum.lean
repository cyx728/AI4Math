import ImageLayers.Rounding
import Mathlib.Data.Fintype.Powerset

/-! Matching formula, existence of optimizers, and the uniform specialization. -/
noncomputable section
open Finset
namespace ImageLayers
variable {P : Type} [DecidableEq P]

def kept (w : P → ℝ) (S : Finset P) := diag (fun i => if i ∈ S then w i else 0)

theorem realize (w : P → ℝ) (hw : ∀ i, 0 ≤ w i)
    {ss : List (Slot P)} {S : Finset P} (h : Cover ss S) : Fits ss (kept w S) := by
  induction h with
  | nil =>
    have he : kept w ∅ = 0 := by ext z; simp [kept, diag]
    rw [he]
    exact .nil
  | @skip s ss S _ ih =>
    simpa only [zero_add] using Fits.cons (allowed_zero s) ih
  | @take s ss S i hi _ ih =>
    by_cases h : i ∈ S
    · rw [insert_eq_of_mem h]
      simpa only [zero_add] using Fits.cons (allowed_zero s) ih
    · have he : kept w (insert i S) = spike i (w i) + kept w S := by
        funext ⟨x,y⟩
        by_cases hx : x = i
        · subst x
          by_cases hy : y = i
          · subst y; simp [kept,diag,spike,h]
          · simp [kept,diag,spike,hy,Ne.symm hy]
        · simp [kept,diag,spike,hx]
      rw [he]
      exact .cons (allowed_spike hi (hw i)) ih

theorem Cover.empty (ss : List (Slot P)) : Cover ss ∅ := by
  induction ss with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem Cover.width {ss : List (Slot P)} {S : Finset P} (h : Cover ss S) :
    S.card ≤ ss.length := by
  induction h with
  | nil => simp
  | skip _ ih => exact Nat.le.step ih
  | take _ _ ih => exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

variable [Fintype P]

def miss (w : P → ℝ) (S : Finset P) : ℝ := ∑ i ∈ univ \ S, w i ^ 2

theorem kept_loss (w : P → ℝ) (S : Finset P) : loss w (kept w S) = miss w S := by
  have h : diag w - kept w S = diag (fun i => if i ∈ univ \ S then w i else 0) := by
    funext ⟨x,y⟩
    by_cases hxy : x = y
    · subst y; by_cases hx : x ∈ S <;> simp [kept,diag,hx]
    · simp [kept,diag,hxy]
  change energy (diag w - kept w S) = _
  rw [h, diag_energy]
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_mem, univ_inter, miss]

theorem missed_lower (w : P → ℝ) (S : Finset P) {u : Kernel P}
    (hu : ∀ i, i ∉ S → u (i,i) = 0) : miss w S ≤ loss w u := by
  unfold loss
  rw [Fintype.sum_prod_type]
  calc
    miss w S ≤ ∑ i, (diag w (i,i) - u (i,i))^2 := by
      unfold miss
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ S))
        (f := fun i => (diag w (i,i) - u (i,i))^2) (fun _ _ _ => sq_nonneg _))
      exact sum_le_sum fun i hi => by simp [diag,hu i (mem_sdiff.mp hi).2]
    _ ≤ _ := sum_le_sum fun i _ => single_le_sum (f := fun j => (diag w (i,j) - u (i,j))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)

theorem lower_by_cover (w : P → ℝ) {ss : List (Slot P)} {f : Kernel P}
    (hf : Fits ss f) : ∃ S : Finset P, Cover ss S ∧ miss w S ≤ loss w f := by
  obtain ⟨S,hS,u,hu,he⟩ := round_with_offset w hf 0 le_rfl
  simp only [zero_add] at he
  exact ⟨S,hS,(missed_lower w S hu).trans he⟩

/-- Both optima are attained by the same support. -/
theorem matching_optimum (ss : List (Slot P)) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ S : Finset P, Cover ss S ∧ Fits ss (kept w S) ∧ loss w (kept w S) = miss w S ∧
      (∀ U, Cover ss U → miss w S ≤ miss w U) ∧
      ∀ f, Fits ss f → miss w S ≤ loss w f := by
  classical
  let C := univ.filter (Cover ss)
  have hC : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, Cover.empty ss⟩⟩
  obtain ⟨S,hS,hmin⟩ := C.exists_min_image (miss w) hC
  have hs := (mem_filter.mp hS).2
  have best : ∀ U, Cover ss U → miss w S ≤ miss w U :=
    fun U hU => hmin U (mem_filter.mpr ⟨mem_univ _, hU⟩)
  refine ⟨S,hs,realize w hw hs,kept_loss w S,best,?_⟩
  intro f hf
  obtain ⟨U,hU,hu⟩ := lower_by_cover w hf
  exact (best U hU).trans hu

def full (L : Layout P) : Slot P := ⟨L,univ⟩

theorem full_cover (ls : List (Layout P)) :
    ∃ S, Cover (ls.map full) S ∧ S.card = min (Fintype.card P) ls.length := by
  induction ls with
  | nil => exact ⟨∅,.nil,by simp⟩
  | cons L ls ih =>
    obtain ⟨S,hS,he⟩ := ih
    rw [List.map_cons,List.length_cons]
    by_cases lt : S.card < (univ : Finset P).card
    · obtain ⟨i,hi,hni⟩ := exists_mem_notMem_of_card_lt_card lt
      refine ⟨insert i S, .take (i := i) hi hS, ?_⟩
      rw [card_insert_of_notMem hni]
      rw [card_univ] at lt
      omega
    · rw [card_univ] at lt
      exact ⟨S,.skip hS,by omega⟩

theorem miss_unit (S : Finset P) :
    miss (fun _ => 1) S = ((Fintype.card P - S.card : ℕ) : ℝ) := by
  simp [miss, card_sdiff_of_subset (subset_univ S)]

theorem unit_lower (ss : List (Slot P)) {f : Kernel P} (hf : Fits ss f) :
    ((Fintype.card P - ss.length : ℕ) : ℝ) ≤ loss (fun _ => 1) f := by
  obtain ⟨S,hS,he⟩ := lower_by_cover (fun _ => 1) hf
  rw [miss_unit] at he
  exact le_trans (Nat.cast_le.mpr (Nat.sub_le_sub_left hS.width _)) he

theorem unit_optimum (ls : List (Layout P)) :
    ∃ f, Fits (ls.map full) f ∧
      loss (fun _ => 1) f = ((Fintype.card P - ls.length : ℕ) : ℝ) ∧
      ∀ g, Fits (ls.map full) g → loss (fun _ => 1) f ≤ loss (fun _ => 1) g := by
  obtain ⟨S,hS,he⟩ := full_cover ls
  refine ⟨kept (fun _ => 1) S, realize _ (fun _ => zero_le_one) hS, ?_, ?_⟩
  · rw [kept_loss, miss_unit, he]
    congr 1
    omega
  · intro g hg
    have h := unit_lower _ hg
    rw [List.length_map] at h
    rw [kept_loss,miss_unit,he]
    have e : Fintype.card P - min (Fintype.card P) ls.length = Fintype.card P - ls.length := by
      omega
    rwa [e]

end ImageLayers
