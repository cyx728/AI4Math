import ImageLayers.Slices
import ImageLayers.Tiles
import Mathlib.Algebra.BigOperators.Fin

/-! Equivalence with partial matchings and transport of the signed witnesses
to the physical image coordinates. -/
noncomputable section
open Finset
namespace ImageLayers
variable {P : Type} [DecidableEq P]

/-- Ordered left vertices, one right vertex per pixel, no repeated right vertex. -/
inductive Matching : List (Slot P) → Finset P → Prop
  | nil : Matching [] ∅
  | skip {s ss S} : Matching ss S → Matching (s :: ss) S
  | take {s ss S i} : i ∈ s.mask → i ∉ S → Matching ss S → Matching (s :: ss) (insert i S)

theorem cover_iff_matching {ss : List (Slot P)} {S : Finset P} :
    Cover ss S ↔ Matching ss S := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | skip _ ih => exact .skip ih
    | @take s ss S i hi _ ih =>
      by_cases h : i ∈ S
      · rw [insert_eq_of_mem h]
        exact .skip ih
      · exact .take hi h ih
  · intro h
    induction h with
    | nil => exact .nil
    | skip _ ih => exact .skip ih
    | take hi _ _ ih => exact .take hi ih

theorem matching_weight [Fintype P] (w : P → ℝ) (S : Finset P) :
    miss w S + ∑ i ∈ S, (w i)^2 = ∑ i, (w i)^2 :=
  sum_sdiff (subset_univ S)

omit [DecidableEq P] in
theorem reindex_nonneg (e : Equiv.Perm P) (f : Kernel P) :
    0 ≤ reindex e f ↔ 0 ≤ f := by
  constructor
  · intro h z
    simpa [reindex] using h (z.1,e.symm z.2)
  · exact fun h z => h (z.1,e z.2)

omit [DecidableEq P] in
theorem reindex_sum {B : Type} [Fintype B] (e : Equiv.Perm P) (g : B → Kernel P) :
    reindex e (∑ b, g b) = ∑ b, reindex e (g b) := by
  funext z
  simp [reindex]

theorem zero_error [Fintype P] (e : Equiv.Perm P) (f : Kernel P) :
    test (move e) f = 0 ↔ f = move e := by
  constructor
  · intro h
    funext z
    have hle : (move e z - f z)^2 ≤ test (move e) f :=
      single_le_sum (f := fun x => (move e x - f x)^2) (fun _ _ => sq_nonneg _) (mem_univ z)
    nlinarith
  · rintro rfl
    simp [test]

theorem shift_exact_iff {d : ℕ} [NeZero d] (a b : Fin d) (m v : ℕ) :
    Fits ((banks (Fin d) m v).map full) (reindex (shift a b) (move (shift a b))) ↔
      d*d ≤ m+v := by
  obtain ⟨f,hf,he,hm⟩ := shift_optimum a b m v
  constructor
  · intro h
    have h0 := hm _ h
    rw [he,(zero_error _ _).mpr rfl] at h0
    have hle : d*d - (m+v) ≤ 0 := by exact_mod_cast h0
    omega
  · intro h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero] at he
    rwa [← (zero_error _ _).mp he]

theorem shift_fraction {n b : ℕ} (hn : 0 < n) :
    ((n - b : ℕ) : ℝ) / n = max 0 (1 - (b : ℝ) / n) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hbn : b ≤ n
  · have hle : (b:ℝ) ≤ n := by exact_mod_cast hbn
    rw [Nat.cast_sub hbn,sub_div,div_self (ne_of_gt h)]
    exact (max_eq_right (sub_nonneg.mpr ((div_le_one h).mpr hle))).symm
  · have hge : n ≤ b := le_of_not_ge hbn
    have hle : (n:ℝ) ≤ b := by exact_mod_cast hge
    rw [Nat.sub_eq_zero_of_le hge,Nat.cast_zero,zero_div]
    exact (max_eq_left (sub_nonpos.mpr ((one_le_div h).mpr hle))).symm

namespace Tiles
variable {A : Type} [DecidableEq A] [Fintype A]

/-- A raw two-bank realization of every selected collection of blocks. -/
theorem motion_witness (p q : Equiv.Perm (A × Bool)) (S : Finset (A × A)) :
    ∃ g : ↥S × Bool → Kernel (Pixel A),
      (∀ t, ordinary (g (t,false)) ∧ crossed (g (t,true))) ∧
      (∑ b, energy (g b)) = 2 * energy (∑ b, g b) ∧
      test (move (p.prodCongr q)) (∑ b, g b) =
        (Fintype.card (Pixel A) : ℝ) - 4 * S.card := by
  let e := p.prodCongr q
  let g := fun b => pullback e (family S b)
  have eg : ∀ b, reindex e (g b) = family S b := fun _ => cancel_reindex _ _
  have et : reindex e (∑ b, g b) = ∑ b, family S b := by simp only [reindex_sum,eg]
  refine ⟨g,?_,?_,?_⟩
  · intro t
    rw [← ordinary_iff p q,← crossed_iff p q,eg,eg]
    exact ⟨tile_ordinary t.val,tile_cross t.val⟩
  · have es (b) : energy (g b) = energy (family S b) := by rw [← energy_reindex e,eg]
    rw [← energy_reindex e (∑ b, g b),et]
    simp only [es,energy_ratio]
  · rw [move_loss,et,exact_loss]

omit [DecidableEq A] in
theorem full_count :
    Fintype.card (Pixel A) = 4 * (univ : Finset (A × A)).card := by
  simp [Pixel,Fintype.card_prod]
  ring

theorem motion_full (p q : Equiv.Perm (A × Bool)) :
    ∃ g : ↥(univ : Finset (A × A)) × Bool → Kernel (Pixel A),
      (∀ t, ordinary (g (t,false)) ∧ crossed (g (t,true))) ∧
      (∑ b, energy (g b)) = 2 * energy (∑ b, g b) ∧
      ∑ b, g b = move (p.prodCongr q) := by
  obtain ⟨g,hf,hs,hg⟩ := motion_witness p q univ
  refine ⟨g,hf,hs,(zero_error _ _).mp ?_⟩
  rw [hg,full_count,Nat.cast_mul,Nat.cast_ofNat,sub_self]

end Tiles

/-! The statements below expose the model in image coordinates, with two
explicit sums of predetermined lengths. No change of coordinates is part
of the layer predicate. -/
section
variable {X A : Type}

theorem input_inverse (e : Equiv.Perm X) (f : Kernel X) : pullback e (reindex e f) = f := by
  funext z
  simp [pullback,reindex]

theorem fits_nil (e : Equiv.Perm X) (f : Kernel X) : Fits [] (reindex e f) ↔ f = 0 := by
  constructor
  · intro hf
    have h : ∀ g : Kernel X, Fits [] g → g = 0 := by
      intro g hg
      cases hg
      rfl
    rw [← input_inverse e f,h _ hf]
    rfl
  · rintro rfl
    exact .nil

theorem fits_head [Fintype X] (e : Equiv.Perm X) (L : Layout X) (ss : List (Slot X))
    (f : Kernel X) :
    Fits (full L :: ss) (reindex e f) ↔
    ∃ g h, (Factor L (reindex e g) ∧ 0 ≤ g) ∧ Fits ss (reindex e h) ∧ f = g + h := by
  constructor
  · intro hf
    have split : ∀ u, Fits (full L :: ss) u → ∃ g h, Allowed (full L) g ∧ Fits ss h ∧ u = g+h := by
      intro u hu
      cases hu with
      | cons hg hh => exact ⟨_,_,hg,hh,rfl⟩
    obtain ⟨g,h,hg,hh,he⟩ := split _ hf
    refine ⟨pullback e g,pullback e h,⟨?_,?_⟩,?_,?_⟩
    · rw [cancel_reindex]
      exact hg.1
    · exact (reindex_nonneg e.symm g).mpr hg.2.1
    · rwa [cancel_reindex]
    · rw [← input_inverse e f,he]
      rfl
  · rintro ⟨g,h,⟨hg,hpos⟩,hh,rfl⟩
    exact Fits.cons (g := reindex e g) (f := reindex e h)
      ⟨hg,(reindex_nonneg e g).mpr hpos,by simp [full]⟩ hh

theorem fits_run [Fintype X] (e : Equiv.Perm X) (L : Layout X) (ss : List (Slot X))
    (n : ℕ) (f : Kernel X) :
    Fits (List.replicate n (full L) ++ ss) (reindex e f) ↔
    ∃ u : Fin n → Kernel X, (∀ i, Factor L (reindex e (u i)) ∧ 0 ≤ u i) ∧
      ∃ h, Fits ss (reindex e h) ∧ f = (∑ i, u i) + h := by
  induction n generalizing f with
  | zero =>
    constructor
    · intro hf
      exact ⟨0,fun i => Fin.elim0 i,f,hf,by simp⟩
    · rintro ⟨u,_,h,hh,rfl⟩
      simpa using hh
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,fits_head]
    constructor
    · rintro ⟨g,h,hg,hh,rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := (ih h).mp hh
      refine ⟨Fin.cons g u,?_,v,hv,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hg
        | succ i => exact hu i
      · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_assoc]
    · rintro ⟨u,hu,h,hh,rfl⟩
      refine ⟨u 0,(∑ i : Fin n, u i.succ) + h,hu 0,(ih _).mpr
        ⟨fun i => u i.succ,fun i => hu i.succ,h,hh,rfl⟩,?_⟩
      rw [Fin.sum_univ_succ,add_assoc]

def Layer (m v : ℕ) (f : Kernel (A × A)) : Prop :=
  ∃ u : Fin m → Kernel (A × A), ∃ w : Fin v → Kernel (A × A),
    (∀ i, ordinary (u i) ∧ 0 ≤ u i) ∧ (∀ j, crossed (w j) ∧ 0 ≤ w j) ∧
    f = (∑ i, u i) + ∑ j, w j

variable [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem coordinates (p q : Equiv.Perm A) (m v : ℕ) (f : Kernel (A × A)) :
    Fits ((banks A m v).map full) (reindex (p.prodCongr q) f) ↔ Layer m v f := by
  rw [banks,List.map_append,List.map_replicate,List.map_replicate,fits_run]
  have hv (g : Kernel (A × A)) :
      Fits (List.replicate v (full (cross A))) (reindex (p.prodCongr q) g) ↔
      ∃ w : Fin v → Kernel (A × A), (∀ i, crossed (w i) ∧ 0 ≤ w i) ∧ g = ∑ i, w i := by
    simpa only [List.append_nil,crossed_iff,fits_nil,exists_eq_left,add_zero] using
      fits_run (p.prodCongr q) (cross A) [] v g
  simp only [ordinary_iff,hv]
  constructor
  · rintro ⟨u,hu,h,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨u,w,hu,hw,rfl⟩
  · rintro ⟨u,w,hu,hw,rfl⟩
    exact ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩

theorem layer_optimum [Nonempty A] (p q : Equiv.Perm A) (m v : ℕ) :
    ∃ f, Layer m v f ∧
      test (move (p.prodCongr q)) f / energy (move (p.prodCongr q)) =
        max 0 (1 - ((m+v : ℕ) : ℝ) / (Fintype.card A : ℝ)^2) ∧
      ∀ g, Layer m v g →
        test (move (p.prodCongr q)) f / energy (move (p.prodCongr q)) ≤
          test (move (p.prodCongr q)) g / energy (move (p.prodCongr q)) := by
  obtain ⟨f,hf,he,hm⟩ := permuted_optimum (p.prodCongr q) (banks A m v)
  have hl : (banks A m v).length = m+v := by simp [banks]
  refine ⟨f,(coordinates p q m v f).mp hf,?_,fun g hg => div_le_div_of_nonneg_right
    (hm g ((coordinates p q m v g).mpr hg)) ?_⟩
  · rw [he,hl,move_energy,shift_fraction Fintype.card_pos,Fintype.card_prod,Nat.cast_mul,pow_two]
  · rw [move_energy]
    positivity

theorem layer_exact {d : ℕ} [NeZero d] (a b : Fin d) (m v : ℕ) :
    Layer m v (move (shift a b)) ↔ d*d ≤ m+v := by
  rw [← coordinates (Equiv.addRight a) (Equiv.addRight b)]
  exact shift_exact_iff a b m v

omit [Fintype A] in
theorem padded_turn (p q : Equiv.Perm A) (m v : ℕ) :
    Layer m (v+1) (move (exchange p q)) := by
  let g := move (exchange p q)
  refine ⟨0,Fin.cons g (fun _ => 0),fun _ => ⟨⟨0,0,by simp⟩,le_rfl⟩,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact exchange_one p q
    | succ j => exact ⟨⟨0,0,by simp⟩,le_rfl⟩
  · simp [Fin.sum_univ_succ,g]

theorem calibration32 :
    (∃ f, Layer 32 32 f ∧
      test (move (shift (0 : Fin 32) 1)) f / energy (move (shift (0 : Fin 32) 1)) = 15/16 ∧
      ∀ g, Layer 32 32 g → 15/16 ≤
        test (move (shift (0 : Fin 32) 1)) g / energy (move (shift (0 : Fin 32) 1))) ∧
    Layer 32 32 (move (quarter 32)) ∧ test (move (quarter 32)) (move (quarter 32)) = 0 := by
  refine ⟨?_,padded_turn Fin.revPerm (Equiv.refl _) 32 31,(quarter_exact 32).2.2⟩
  obtain ⟨f,hf,he,hm⟩ := layer_optimum (Equiv.addRight (0 : Fin 32)) (Equiv.addRight 1) 32 32
  have val : max (0 : ℝ) (1 - ((32+32 : ℕ) : ℝ) / (Fintype.card (Fin 32) : ℝ)^2) = 15/16 := by
    rw [Fintype.card_fin]
    norm_num
  rw [val] at he
  rw [he] at hm
  exact ⟨f,hf,he,hm⟩
end


/-- A maximum-weight matching, an attaining layer and a universal lower
bound on the same line of argument. -/
theorem best_matching [Fintype P] (ss : List (Slot P)) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ S, Matching ss S ∧ Fits ss (kept w S) ∧
      (∀ U, Matching ss U → (∑ i ∈ U, w i ^ 2) ≤ ∑ i ∈ S, w i ^ 2) ∧
      loss w (kept w S) = (∑ i, w i ^ 2) - ∑ i ∈ S, w i ^ 2 ∧
      ∀ f, Fits ss f → loss w (kept w S) ≤ loss w f := by
  obtain ⟨S,hs,hf,he,hm,hl⟩ := matching_optimum ss w hw
  refine ⟨S,cover_iff_matching.mp hs,hf,?_,?_,?_⟩
  · intro U hu
    linarith [hm U (cover_iff_matching.mpr hu),matching_weight w U,matching_weight w S]
  · linarith [matching_weight w S]
  · rwa [he]

theorem any_optimizer [Fintype P] (ss : List (Slot P)) (w : P → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset P) (hs : Matching ss S)
    (hmin : ∀ U, Matching ss U → miss w S ≤ miss w U) :
    Fits ss (kept w S) ∧ ∀ f, Fits ss f → loss w (kept w S) ≤ loss w f := by
  refine ⟨realize w hw (cover_iff_matching.mpr hs),?_⟩
  intro f hf
  obtain ⟨U,hu,he⟩ := lower_by_cover w hf
  rw [kept_loss]
  exact (hmin U (cover_iff_matching.mp hu)).trans he

namespace Tiles
variable {H : Type} [Fintype H] [DecidableEq H]

theorem motion_optimum (p q : Equiv.Perm (H × Bool)) (S : Finset (H × H)) :
    ∃ g : ↥S × Bool → Kernel (Pixel H),
      (∀ t, ordinary (g (t,false)) ∧ crossed (g (t,true))) ∧
      (∑ b, energy (g b)) = 2 * energy (∑ b, g b) ∧
      test (move (p.prodCongr q)) (∑ b, g b) =
        (Fintype.card (Pixel H) : ℝ) - 4 * S.card ∧
      ∀ (B : Type) [Fintype B] (u : B → Kernel (Pixel H)),
        Fintype.card B = 2 * S.card →
        (∀ b, ordinary (u b) ∨ crossed (u b)) →
        (∑ b, energy (u b)) ≤ 2 * energy (∑ b, u b) →
        test (move (p.prodCongr q)) (∑ b, g b) ≤ test (move (p.prodCongr q)) (∑ b, u b) := by
  obtain ⟨g,hf,hs,he⟩ := motion_witness p q S
  refine ⟨g,hf,hs,he,?_⟩
  intro B _ u hc hu h
  have hl := Slices.signed_motion_energy u p q hu (by norm_num : (0:ℝ) < 2) h
  rw [hc,Nat.cast_mul,Nat.cast_ofNat] at hl
  have hp : (Fintype.card (Pixel H) : ℝ) = (Fintype.card (H × Bool) : ℝ)^2 := by
    simp only [Pixel,Fintype.card_prod,Nat.cast_mul,pow_two]
  rw [he,hp]
  linarith

omit [DecidableEq H] in
theorem exact_width :
    Fintype.card (↥(univ : Finset (H × H)) × Bool) = Fintype.card (Pixel H) / 2 := by
  rw [family_size,full_count]
  omega

end Tiles

end ImageLayers
