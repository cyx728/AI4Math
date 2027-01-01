import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/- Four boundary positions. A fibre fixes the entire colour class of t.
   Only its boundary traces, not the ambient colourings, are enumerated. -/
namespace Boundary
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

abbrev Trace := Fin 4 → Fin 3
abbrev Col (n : ℕ) := Fin n → Fin 3
abbrev Data3 := Fin 3 → ℕ
variable {n : ℕ} {P : Col n → Prop} {p : Fin 4 → Fin n} {x y : Fin n}

def is22 (r : Trace) : Prop :=
  (∀ i, r i = 0 ∨ r i = 1) ∧ (univ.filter fun i => r i = 1).card = 2

instance (r : Trace) : Decidable (is22 r) := by unfold is22; infer_instance

def Switch (P : Col n → Prop) (p : Fin 4 → Fin n) (z : Col n)
    (t : Fin 3) (d : ℕ) : Prop :=
  ∃ f : {v // z v ≠ t} → Fin (d),
  let C := fun (b : Fin (d) → Bool) (v : Fin n) =>
    if h : z v ≠ t then
      if b (f ⟨v, h⟩) then Equiv.swap (t + 1) (t + 2) (z v) else z v
    else t
  Function.Injective (fun b => C b ∘ p) ∧
  ∀ w, (P w ∧ ∀ v, w v = t ↔ z v = t) ↔ ∃ b, C b = w

def HasProf (P : Col n → Prop) (p : Fin 4 → Fin n) (x y : Fin n)
    (z : Col n) (k g : Data3) : Prop :=
  (∑ t, g t) + 5 = (∑ t, k t) ∧
  ∀ t, let s := (univ.filter fun i => z (p i) = t).card
       let d := (if z x = t then 1 else 0) + (if z y = t then 1 else 0)
       3 * (univ.filter fun v => z v = t).card + 5 + g t = n + 2 * s + d + k t ∧
       Switch P p z t (k t)

def Clean (P : Col n → Prop) (p : Fin 4 → Fin n) (r : Trace) : Prop :=
  is22 r ∧ ∀ z, P z → z ∘ p = r → ∀ w, P w → (∀ v, w v = 2 ↔ z v = 2) → is22 (w ∘ p)

def single (i : Fin 4) : Trace := fun j => if j = i then 1 else 0
def opp (r : Trace) : Trace := fun i => if r i = 0 then 1 else 0
def pool : Finset Trace :=
  univ.filter fun r => (∀ i, r i ≠ 2) ∧ ¬ ∀ i, r i = r 0
def balanced : Finset Trace := univ.filter is22
def fixTrace (r : Trace) (t : Fin 3) : Finset Trace :=
  univ.filter fun q => ∀ i, q i = t ↔ r i = t

theorem pool_size : pool.card = 14 := by decide +kernel
theorem balanced_size : balanced.card = 6 := by decide +kernel

lemma splitPool : ∀ r ∈ pool, is22 r ∨ ∃ i, r = single i ∨ r = opp (single i) := by
  decide +kernel
lemma balanced_pool : ∀ r : Trace, is22 r → r ∈ pool := by decide +kernel
lemma single_unbalanced : ∀ i, ¬ is22 (single i) := by decide +kernel
lemma four_distinct : ∀ i j : Fin 4, i ≠ j →
    ({single i, opp (single i), single j, opp (single j)} : Finset Trace).card = 4 := by
  decide +kernel
lemma freq : ∀ r : Trace, is22 r →
    (univ.filter fun i => r i = 0).card = 2 ∧
    (univ.filter fun i => r i = 1).card = 2 ∧
    (univ.filter fun i => r i = 2).card = 0 := by
  decide +kernel
lemma small : ∀ r : Trace, is22 r →
    (fixTrace r 0).card = 4 ∧ (fixTrace r 1).card = 4 := by
  decide +kernel

noncomputable def fibre (P : Col n → Prop) (p : Fin 4 → Fin n) (t : Fin 3)
    (z : Col n) : Finset Trace := by
  classical
  exact univ.filter fun r => ∃ w, P w ∧ (∀ v, w v = t ↔ z v = t) ∧ w ∘ p = r

variable {t : Fin 3} {z w : Col n} {k g : Data3} {r : Trace}

lemma mem_fibre : r ∈ fibre P p t z ↔
    ∃ w, P w ∧ (∀ v, w v = t ↔ z v = t) ∧ w ∘ p = r := by
  classical
  simp only [fibre, mem_filter, mem_univ, true_and]

lemma fibre_size (a : Fin 3) {d : ℕ} (hp : Switch P p z a d) :
    (fibre P p a z).card = 2 ^ d := by
  obtain ⟨f,hf⟩ := hp
  let C := fun (b : Fin (d) → Bool) (v : Fin n) =>
    if h : z v ≠ a then
      if b (f ⟨v,h⟩) then Equiv.swap (a+1) (a+2) (z v) else z v
    else a
  have eq : fibre P p a z = univ.image (fun b => C b ∘ p) := by
    ext s
    rw [mem_fibre, mem_image]
    constructor
    · rintro ⟨u,hu,ha,rfl⟩
      obtain ⟨b,hb⟩ := (hf.2 u).mp ⟨hu,ha⟩
      exact ⟨b, mem_univ _, congrArg (fun m : Col n => m ∘ p) hb⟩
    · rintro ⟨b,_,rfl⟩
      obtain ⟨hu,ha⟩ := (hf.2 (C b)).mpr ⟨b,rfl⟩
      exact ⟨C b,hu,ha,rfl⟩
  rw [eq, card_image_of_injective _ hf.1, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

lemma fixes (hr : r ∈ fibre P p t z) : r ∈ fixTrace (z ∘ p) t := by
  obtain ⟨w,_,hw,rfl⟩ := mem_fibre.mp hr
  exact mem_filter.mpr ⟨mem_univ _,fun i => hw (p i)⟩

lemma flip_mem {d : ℕ} (hp : Switch P p z 2 d) (h : ∀ i, z (p i) ≠ 2) :
    opp (z ∘ p) ∈ fibre P p 2 z := by
  obtain ⟨f,hf⟩ := hp
  let w : Col n := fun v =>
    if h : z v ≠ 2 then
      if (fun _ : Fin (d) => true) (f ⟨v,h⟩) then
        Equiv.swap (2 + 1 : Fin 3) (2 + 2) (z v) else z v
    else 2
  have hh := (hf.2 w).mpr ⟨fun _ => true,rfl⟩
  refine mem_fibre.mpr ⟨w,hh.1,hh.2,?_⟩
  funext i
  simp only [Function.comp_apply, w, dite_eq_left (h i), ↓reduceIte, opp]
  exact (show ∀ a : Fin 3, a ≠ 2 →
    Equiv.swap (2 + 1 : Fin 3) (2 + 2) a = if a = 0 then 1 else 0 by decide) _ (h i)

def class2 (w : Col n) : Set (Fin n) := {v | w v = 2}

lemma equal_class (z w : Col n) :
    class2 w = class2 z ↔ ∀ v, w v = 2 ↔ z v = 2 := by
  exact Set.ext_iff

lemma fibre_eq (eq : class2 w = class2 z) : fibre P p 2 w = fibre P p 2 z := by
  ext a
  rw [mem_fibre,mem_fibre]
  have h := (equal_class z w).mp eq
  exact ⟨fun ⟨u,hu,e,r⟩ => ⟨u,hu,fun i => (e i).trans (h i),r⟩,
    fun ⟨u,hu,e,r⟩ => ⟨u,hu,fun i => (e i).trans (h i).symm,r⟩⟩

lemma sep (hinj : ∀ a b, P a → P b → a ∘ p = b ∘ p → a = b)
    (hne : class2 z ≠ class2 w) : Disjoint (fibre P p 2 z) (fibre P p 2 w) := by
  refine disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨a,ha,ea,ra⟩ := mem_fibre.mp hs
  obtain ⟨b,hb,eb,rb⟩ := mem_fibre.mp ht
  obtain rfl := hinj a b ha hb (ra.trans rb.symm)
  exact hne ((equal_class w z).mpr fun i => (ea i).symm.trans (eb i))

lemma in_pool (hn : ∀ u, P u → ¬ ∀ i, u (p i) = u (p 0))
    (hb : ∀ i, z (p i) ≠ 2) : fibre P p 2 z ⊆ pool := by
  intro r hr
  obtain ⟨w,hw,he,rfl⟩ := mem_fibre.mp hr
  exact mem_filter.mpr ⟨mem_univ _, fun i h => hb i ((he (p i)).mp h), hn w hw⟩

/-- The unique-partner condition partitions the four singleton indices into two pairs. -/
lemma twoClasses {α : Type} (u : Fin 4 → α)
    (hp : ∀ i, ∃! j, j ≠ i ∧ u j = u i) :
    ∃ a b, u a ≠ u b ∧ ∀ i, u i = u a ∨ u i = u b := by
  classical
  let part (i : Fin 4) := univ.filter fun j => u j = u i
  have card_part (i : Fin 4) : (part i).card = 2 := by
    obtain ⟨j,⟨hne,hj⟩,hu⟩ := hp i
    refine card_eq_two.mpr ⟨i,j,Ne.symm hne,?_⟩
    ext k
    simp only [part,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro h
      by_cases e : k = i
      · exact Or.inl e
      · exact Or.inr (hu k ⟨e,h⟩)
    · rintro (rfl | rfl)
      · rfl
      · exact hj
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show (part 0).card < (univ : Finset (Fin 4)).card by
      rw [card_part,card_univ,Fintype.card_fin]; decide)
  have ne : u 0 ≠ u b := fun h => hb (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  have dj : Disjoint (part 0) (part b) := by
    refine disjoint_left.mpr ?_
    intro k h₁ h₂
    exact ne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have total : part 0 ∪ part b = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint dj,card_part,card_part,card_univ,Fintype.card_fin]
  refine ⟨0,b,ne,?_⟩
  intro i
  have hi : i ∈ part 0 ∪ part b := total.symm ▸ mem_univ i
  simpa only [mem_union,part,mem_filter,mem_univ,true_and] using hi

lemma complement_size (a b : ℕ)
    (ha : 4 ≤ 2^a) (hb : 4 ≤ 2^b) (hu : 2^a + 2^b ≤ 14) :
    14 - (2^a + 2^b) = 2 ∨ 14 - (2^a + 2^b) = 6 := by
  have values : ∀ m : ℕ, 4 ≤ 2^m → 2^m ≤ 10 → 2^m = 4 ∨ 2^m = 8 := by
    intro m lo hi
    have h : m < 4 := by
      by_contra! hm
      have hh : 2^4 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
      omega
    have h' : 2 ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lo
    rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> decide
  have va := values a ha (by omega)
  have vb := values b hb (by omega)
  omega

lemma count (hn : ∀ u, P u → ¬ ∀ i, u (p i) = u (p 0))
    (hi : ∀ a b, P a → P b → a ∘ p = b ∘ p → a = b)
    (hp : ∀ z, P z → ∃ d, Switch P p z 2 d)
    (Z : Fin 4 → Col n) (hz : ∀ i, P (Z i))
    (ht : ∀ i j, Z i (p j) = if j = i then 1 else 0)
    (hu : ∀ i, ∃! j, j ≠ i ∧ class2 (Z j) = class2 (Z i)) :
    ∃ S : Finset Trace, (∀ r, r ∈ S ↔ Clean P p r) ∧ (S.card = 2 ∨ S.card = 6) := by
  classical
  let F := fun i => fibre P p 2 (Z i)
  have tr (i) : Z i ∘ p = single i := funext (ht i)
  have outside (i j) : Z i (p j) ≠ 2 := by
    rw [ht]; split <;> decide
  have both (i) : single i ∈ F i ∧ opp (single i) ∈ F i := by
    obtain ⟨k,h⟩ := hp (Z i) (hz i)
    exact ⟨mem_fibre.mpr ⟨Z i,hz i,fun _ => Iff.rfl,tr i⟩,
      tr i ▸ flip_mem h (outside i)⟩
  have minsize (i) : 4 ≤ (F i).card := by
    obtain ⟨j,⟨hne,he⟩,_⟩ := hu i
    have hj : F j = F i := fibre_eq he
    have b := both j
    rw [hj] at b
    rw [← four_distinct i j (Ne.symm hne)]
    apply card_le_card
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (both i).1
    · exact (both i).2
    · exact b.1
    · exact b.2
  obtain ⟨a,b,ne,cover⟩ := twoClasses (fun i => class2 (Z i)) hu
  let U := F a ∪ F b
  have memU (s : Trace) : s ∈ U ↔ ∃ i, s ∈ F i := by
    rw [show U = F a ∪ F b from rfl, mem_union]
    constructor
    · rintro (ha | hb)
      · exact ⟨a,ha⟩
      · exact ⟨b,hb⟩
    · rintro ⟨i,h⟩
      rcases cover i with e|e
      · exact Or.inl ((show F i = F a from fibre_eq e) ▸ h)
      · exact Or.inr ((show F i = F b from fibre_eq e) ▸ h)
  have sub : U ⊆ pool := by
    intro s hs
    obtain ⟨i,h⟩ := (memU s).mp hs
    exact in_pool hn (outside i) h
  refine ⟨pool \ U,?_,?_⟩
  · intro s
    rw [mem_sdiff,memU]
    constructor
    · rintro ⟨hs,he⟩
      have hbal : is22 s := by
        rcases splitPool s hs with h|⟨i,rfl|rfl⟩
        · exact h
        · exact False.elim (he ⟨i,(both i).1⟩)
        · exact False.elim (he ⟨i,(both i).2⟩)
      refine ⟨hbal,?_⟩
      intro z hz' htrace w hw hwz
      have hwp : w ∘ p ∈ pool := by
        have hbin := (mem_filter.mp hs).2.1
        rw [← htrace] at hbin
        exact in_pool hn hbin (mem_fibre.mpr ⟨w,hw,hwz,rfl⟩)
      rcases splitPool _ hwp with h | ⟨i,heq⟩
      · exact h
      have hwi : w ∘ p ∈ F i := by
        rcases heq with h|h <;> rw [h]
        · exact (both i).1
        · exact (both i).2
      obtain ⟨u,pu,eu,ru⟩ := mem_fibre.mp hwi
      have e : u = w := hi _ _ pu hw ru
      subst u
      exact False.elim (he ⟨i,mem_fibre.mpr ⟨z,hz',fun v =>
        (hwz v).symm.trans (eu v),htrace⟩⟩)
    · rintro ⟨hs,h⟩
      refine ⟨balanced_pool _ hs,?_⟩
      rintro ⟨i,hi'⟩
      obtain ⟨z,hz',hzi,htrace⟩ := mem_fibre.mp hi'
      have hsingle := h z hz' htrace (Z i) (hz i) fun v => (hzi v).symm
      rw [tr] at hsingle
      exact single_unbalanced i hsingle
  · obtain ⟨ka,pa⟩ := hp _ (hz a)
    obtain ⟨kb,pb⟩ := hp _ (hz b)
    have sizes : U.card = 2 ^ ka + 2 ^ kb :=
      (card_union_of_disjoint (sep hi ne)).trans
        (congrArg₂ (· + ·) (fibre_size 2 pa) (fibre_size 2 pb))
    rw [card_sdiff_of_subset sub,pool_size,sizes]
    apply complement_size
    · rw [← fibre_size 2 pa]
      exact minsize a
    · rw [← fibre_size 2 pb]
      exact minsize b
    · rw [← sizes,← pool_size]
      exact card_le_card sub

lemma parameters (hm : n % 3 = 1) (hz : P z) (hc : Clean P p (z ∘ p))
    (hp : HasProf P p x y z k g) :
    ((z x = 0 ∧ z y = 1) ∨ (z x = 1 ∧ z y = 0)) ∧
    k 0 = 2 ∧ k 1 = 2 ∧ g 0 = 0 ∧ g 1 = 0 ∧
    1 ≤ k 2 ∧ k 2 ≤ 2 ∧ g 2 + 1 = k 2 := by
  have le (a : Fin 3) : 2^k a ≤ (fixTrace (z ∘ p) a).card := by
    rw [← fibre_size a (hp.2 a).2]
    exact card_le_card fun _ h => fixes h
  have sub : fibre P p 2 z ⊆ balanced := by
    intro s h
    obtain ⟨w,hw,hwz,rfl⟩ := mem_fibre.mp h
    exact mem_filter.mpr ⟨mem_univ _,hc.2 z hz rfl w hw hwz⟩
  have k2 : k 2 ≤ 2 := by
    have h := card_le_card sub
    rw [balanced_size,fibre_size 2 (hp.2 2).2] at h
    by_contra! h'
    have h8 : 2^3 ≤ 2^(k 2) := Nat.pow_le_pow_right (by decide) h'
    omega
  obtain ⟨f0,f1⟩ := small _ hc.1
  have k0 : k 0 ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((le 0).trans_eq f0)
  have k1 : k 1 ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((le 1).trans_eq f1)
  obtain ⟨n0,n1,_⟩ := freq _ hc.1
  have h0 := (hp.2 0).1
  have h1 := (hp.2 1).1
  simp only [Function.comp_apply] at n0 n1
  rw [n0] at h0
  rw [n1] at h1
  have hs := hp.1
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,Fin.succ_zero_eq_one] at hs
  change g 0 + (g 1 + g 2) + 5 = k 0 + (k 1 + k 2) at hs
  generalize z x = a at h0 h1 ⊢
  generalize z y = b at h0 h1 ⊢
  fin_cases a <;> fin_cases b <;> norm_num at h0 h1 ⊢ <;> omega

lemma class_sizes (hm : n % 3 = 1) (hz : P z) (hc : Clean P p (z ∘ p))
    (hp : HasProf P p x y z k g) :
    3 * (univ.filter fun v => z v = 0).card = n + 2 ∧
    3 * (univ.filter fun v => z v = 1).card = n + 2 ∧
    3 * (univ.filter fun v => z v = 2).card + 4 = n ∧ x ≠ y := by
  obtain ⟨hxy, hk0, hk1, hg0, hg1, _, _, hg2⟩ := parameters hm hz hc hp
  obtain ⟨n0, n1, n2⟩ := freq _ hc.1
  simp only [Function.comp_apply] at n0 n1 n2
  have h0 := (hp.2 0).1
  have h1 := (hp.2 1).1
  have h2 := (hp.2 2).1
  rw [n0] at h0
  rw [n1] at h1
  rw [n2] at h2
  have hne : x ≠ y := by
    rintro rfl
    rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at h' <;> contradiction
  refine ⟨?_, ?_, ?_, hne⟩ <;>
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [hx, hy] at h0 h1 h2 <;> norm_num at h0 h1 h2 <;> omega

end Boundary

theorem OG.S10b52277c31b5c7bb01223e235cbc74e : open Finset in
∀ (n : ℕ) (P : (Fin n → Fin 3) → Prop) (p : Fin 4 → Fin n) (x y : Fin n),
let is22 : (Fin 4 → Fin 3) → Prop := fun r =>
  (∀ i, r i = 0 ∨ r i = 1) ∧ (univ.filter fun i => r i = 1).card = 2
let HasProf : (Fin n → Fin 3) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop := fun z k g =>
  (∑ t, g t) + 5 = (∑ t, k t) ∧
  ∀ t, let s := (univ.filter fun i => z (p i) = t).card
       let d := (if z x = t then 1 else 0) + (if z y = t then 1 else 0)
       3 * (univ.filter fun v => z v = t).card + 5 + g t = n + 2 * s + d + k t ∧
       ∃ f : {v // z v ≠ t} → Fin (k t),
       let C := fun (b : Fin (k t) → Bool) (v : Fin n) =>
         if h : z v ≠ t then
           if b (f ⟨v, h⟩) then Equiv.swap (t + 1) (t + 2) (z v) else z v
         else t
       Function.Injective (fun b => C b ∘ p) ∧
       ∀ w, (P w ∧ ∀ v, w v = t ↔ z v = t) ↔ ∃ b, C b = w
let Clean : (Fin 4 → Fin 3) → Prop := fun r =>
  is22 r ∧ ∀ z, P z → z ∘ p = r → ∀ w, P w → (∀ v, w v = 2 ↔ z v = 2) → is22 (w ∘ p)
n % 3 = 1 →
(∀ z, P z → ¬ ∀ i, z (p i) = z (p 0)) →
(∀ a b, P a → P b → a ∘ p = b ∘ p → a = b) →
(∀ r : Fin 4 → Fin 3, is22 r → ∃ z, P z ∧ z ∘ p = r) →
(∀ z, P z → ∃ k g, HasProf z k g) →
(∃ Z : Fin 4 → Fin n → Fin 3,
  (∀ i, P (Z i)) ∧
  (∀ i j, Z i (p j) = if j = i then 1 else 0) ∧
  (∀ i, ∃! j, j ≠ i ∧ {v | Z j v = 2} = {v | Z i v = 2})) →
(∃ S : Finset (Fin 4 → Fin 3), (∀ r, r ∈ S ↔ Clean r) ∧ (S.card = 2 ∨ S.card = 6)) ∧
∀ z k g, P z → Clean (z ∘ p) → HasProf z k g →
  ((z x = 0 ∧ z y = 1) ∨ (z x = 1 ∧ z y = 0)) ∧
  k 0 = 2 ∧ k 1 = 2 ∧ g 0 = 0 ∧ g 1 = 0 ∧ 1 ≤ k 2 ∧ k 2 ≤ 2 ∧ g 2 + 1 = k 2 := by
  intro n P p x y is22 HasProf Clean hm hn hi _hl hp hZ
  obtain ⟨Z,hz,ht,hu⟩ := hZ
  have sw : ∀ z, P z → ∃ d, Boundary.Switch P p z 2 d := by
    intro z hz'
    obtain ⟨k, g, h⟩ := hp z hz'
    exact ⟨k 2, (h.2 2).2⟩
  exact ⟨Boundary.count hn hi sw Z hz ht hu,
    fun _ _ _ h c prof => Boundary.parameters hm h c prof⟩
