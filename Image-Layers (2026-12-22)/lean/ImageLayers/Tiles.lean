import ImageLayers.Images

/-! Equality in the signed bound at energy ratio two, including partial tilings.
The side alphabet A × Bool is an arbitrary even alphabet with fixed pairs. -/
noncomputable section
open Finset
namespace ImageLayers
namespace Tiles

abbrev Bit := Bool × Bool
abbrev Pixel (A : Type) := (A × Bool) × (A × Bool)
def skew (x : Bit) : ℝ := if x.1 = x.2 then 0 else if x.1 then -1 else 1
def eqBit (x : Bit) : ℝ := if x.1 = x.2 then 1 else 0
def small (b : Bool) : Kernel Bit := fun z =>
  if b then eqBit (z.1.1,z.2.2) * eqBit (z.2.1,z.1.2)
  else skew z.1 * skew z.2

theorem two_by_two (x y : Bit) :
    small true (x,y) + small false (x,y) = if x = y then 1 else 0 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [small,skew,eqBit]

theorem small_energy (b : Bool) : energy (small b) = 4 := by
  unfold energy
  cases b <;> simp only [Fintype.sum_prod_type,Fintype.sum_bool] <;> norm_num [small,skew,eqBit]

variable {A : Type}
def block (x : Pixel A) : A × A := (x.1.1,x.2.1)
def bits (x : Pixel A) : Bit := (x.1.2,x.2.2)
def pack (t : A × A) (u : Bit) : Pixel A := ((t.1,u.1),(t.2,u.2))
def unpack : (A × A) × Bit ≃ Pixel A where
  toFun z := pack z.1 z.2
  invFun x := (block x,bits x)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_pixels [Fintype A] (f : Pixel A → ℝ) :
    ∑ x, f x = ∑ t, ∑ u, f (pack t u) := by
  rw [← Equiv.sum_comp unpack f, Fintype.sum_prod_type]
  rfl

variable [DecidableEq A]
def tile (t : A × A) (b : Bool) : Kernel (Pixel A) := fun z =>
  if block z.1 = t ∧ block z.2 = t then small b (bits z.1,bits z.2) else 0

theorem tile_ordinary (t : A × A) : Factor (straight _) (tile t false) := by
  let a := fun x : Pixel A => if block x = t then skew (bits x) else 0
  refine ⟨a,a,?_⟩
  intro x y
  change (if block x = t ∧ block y = t then skew (bits x) * skew (bits y) else 0) = a x * a y
  by_cases h : block x = t <;> by_cases h' : block y = t <;> simp [a,h,h']

theorem tile_cross (t : A × A) : Factor (cross _) (tile t true) := by
  let a := fun x : Pixel A => if block x = t then eqBit (bits x) else 0
  refine ⟨a,a,?_⟩
  intro x y
  have h : (block (x.1,y.2) = t ∧ block (y.1,x.2) = t) ↔
      (block x = t ∧ block y = t) := by
    simp only [block,Prod.ext_iff]
    exact ⟨fun ⟨⟨i,j⟩,⟨k,l⟩⟩ => ⟨⟨i,l⟩,⟨k,j⟩⟩,
           fun ⟨⟨i,j⟩,⟨k,l⟩⟩ => ⟨⟨i,l⟩,⟨k,j⟩⟩⟩
  change (if block (x.1,y.2) = t ∧ block (y.1,x.2) = t
      then eqBit (bits x) * eqBit (bits y) else 0) = a x * a y
  simp only [h]
  by_cases hx : block x = t <;> by_cases hy : block y = t <;> simp [a,hx,hy]

theorem tile_pair (t : A × A) (x y : Pixel A) :
    tile t true (x,y) + tile t false (x,y) =
      if x = y then (if block x = t then 1 else 0) else 0 := by
  unfold tile
  by_cases h : block x = t ∧ block y = t
  · simp only [if_pos h, two_by_two]
    have e : bits x = bits y ↔ x = y :=
      ⟨fun e => show pack (block x) (bits x) = pack (block y) (bits y) by
        rw [e,h.1,h.2], congrArg bits⟩
    simp only [e,if_pos h.1]
  · rw [if_neg h,if_neg h,add_zero]
    by_cases e : x = y
    · subst y
      simp at h
      simp [h]
    · simp [e]

variable [Fintype A]

theorem tile_energy (t : A × A) (b : Bool) : energy (tile t b) = 4 := by
  unfold energy
  rw [Fintype.sum_prod_type, sum_pixels]
  have inner (u : Bit) : ∑ y, tile t b (pack t u,y)^2 = ∑ v, small b (u,v)^2 := by
    rw [sum_pixels]
    rw [sum_eq_single t]
    · simp [tile,block,bits,pack]
    · intro s _ hs
      have e (v : Bit) : block (pack s v) ≠ t := hs
      simp [tile,e]
    · simp
  rw [sum_eq_single t]
  · simp only [inner]
    simpa only [energy,Fintype.sum_prod_type] using small_energy b
  · intro s _ hs
    have e (v : Bit) : block (pack s v) ≠ t := hs
    simp [tile,e]
  · simp

def family (S : Finset (A × A)) (b : ↥S × Bool) := tile b.1.val b.2
def mark (S : Finset (A × A)) (x : Pixel A) : ℝ := if block x ∈ S then 1 else 0

omit [Fintype A] in
theorem total (S : Finset (A × A)) : ∑ b, family S b = diag (mark S) := by
  funext ⟨x,y⟩
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,family,tile_pair,diag,mark]
  by_cases h : x = y
  · simp only [if_pos h]
    rw [Finset.sum_coe_sort S (fun t => if block x = t then (1:ℝ) else 0)]
    simp
  · simp [h]

theorem mark_sum (S : Finset (A × A)) : ∑ x, mark S x = 4 * S.card := by
  rw [sum_pixels]
  have e (t : A × A) (u : Bit) : mark S (pack t u) = if t ∈ S then 1 else 0 := by
    simp [mark,block,pack]
  simp only [e, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  simp [Bit,Fintype.card_prod]

theorem family_energy (S : Finset (A × A)) : energy (∑ b, family S b) = 4 * S.card := by
  rw [total,diag_energy,← mark_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [mark,ite_pow]

theorem energy_ratio (S : Finset (A × A)) :
    ∑ b, energy (family S b) = 2 * energy (∑ b, family S b) := by
  rw [family_energy]
  simp [family,tile_energy,Fintype.card_prod]
  ring

theorem exact_loss (S : Finset (A × A)) :
    loss (fun _ => 1) (∑ b, family S b) = (Fintype.card (Pixel A) : ℝ) - 4 * S.card := by
  rw [loss_one,family_energy,total]
  have h : tr (diag (mark S)) = 4 * S.card := by simpa [tr,diag] using mark_sum S
  rw [h]
  ring

theorem all_blocks : (∑ b, family (univ : Finset (A × A)) b) = diag (fun _ => 1) := by
  rw [total]
  congr 1
  funext i
  simp [mark]

omit [Fintype A] [DecidableEq A] in
theorem family_size (S : Finset (A × A)) : Fintype.card (↥S × Bool) = 2 * S.card := by
  simp [Fintype.card_prod, Nat.mul_comm]

omit [Fintype A] in
theorem family_factor (S : Finset (A × A)) (b : ↥S × Bool) :
    Factor (straight _) (family S b) ∨ Factor (cross _) (family S b) := by
  obtain ⟨t,b⟩ := b
  cases b
  · exact Or.inl (tile_ordinary t.val)
  · exact Or.inr (tile_cross t.val)

theorem sharp_signed (S : Finset (A × A)) {B : Type} [Fintype B] (g : B → Kernel (Pixel A))
    (hf : ∀ b, ∃ L, Factor L (g b)) (hc : Fintype.card B = 2 * S.card)
    (hs : (∑ b, energy (g b)) ≤ 2 * energy (∑ b, g b)) :
    loss (fun _ => 1) (∑ b, family S b) ≤ loss (fun _ => 1) (∑ b, g b) := by
  have h := signed_bound g hf (by norm_num : (0:ℝ) < 2) hs
  rw [hc,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [exact_loss]
  linarith

end Tiles
end ImageLayers
