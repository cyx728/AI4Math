import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Choose

namespace ChainCover

open Relation

-- In a directed graph with at most one predecessor, paths to the same
-- terminal vertex are nested. The relation need not be total.
private lemma comparable {α : Type} {R : α → α → Prop}
    (unq : ∀ {x y z}, R x z → R y z → x = y) {x y z : α}
    (hx : ReflTransGen R x z) (hy : ReflTransGen R y z) :
    ReflTransGen R x y ∨ ReflTransGen R y x := by
  induction hx with
  | refl => exact Or.inr hy
  | @tail b c hxb hbc ih =>
    rcases hy.cases_tail with rfl | ⟨d, hyd, hdc⟩
    · exact Or.inl (hxb.tail hbc)
    · have hbd := unq hbc hdc
      subst d
      exact ih hyd

-- Attach k formal endpoints. The vertices of S left out by the upper
-- neighbourhood of S form an antichain, so Hall gives an injection.
private lemma matchEnds (n k : ℕ) (lt : Fin n → Fin n → Prop)
    (width : ∀ s : Finset (Fin n),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ lt x y ∧ ¬ lt y x) → s.card ≤ k) :
    ∃ f : Fin n → Fin n ⊕ Fin k, Function.Injective f ∧
      ∀ x y, f x = Sum.inl y → lt x y := by
  classical
  let U (x : Fin n) := Finset.univ.filter (fun y => lt x y)
  let T (x : Fin n) := (U x).disjSum (Finset.univ : Finset (Fin k))
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion T).card := by
    rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    let N := S.biUnion U
    have hc : (S \ N).card ≤ k := by
      apply width
      intro a ha b hb _
      obtain ⟨ha,ha'⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
      constructor
      · exact fun h => hb' (Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
      · exact fun h => ha' (Finset.mem_biUnion.mpr
          ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have hsub : N.disjSum (Finset.univ : Finset (Fin k)) ⊆ S.biUnion T := by
      intro v hv
      cases v with
      | inl y =>
        obtain ⟨u,hu,hy⟩ := Finset.mem_biUnion.mp (Finset.inl_mem_disjSum.mp hv)
        exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.inl_mem_disjSum.mpr hy⟩
      | inr c =>
        exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_disjSum,Finset.card_univ,Fintype.card_fin] at h1
    have h2 : S.card ≤ (S \ N).card + N.card := Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨f,hf,?_⟩
  intro x y he
  have h := hm x
  rw [he] at h
  exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)).2

theorem partition (n k : ℕ) (lt : Fin n → Fin n → Prop)
    (irr : ∀ x, ¬ lt x x)
    (tr : ∀ x y z, lt x y → lt y z → lt x z)
    (width : ∀ s : Finset (Fin n),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ lt x y ∧ ¬ lt y x) → s.card ≤ k) :
    ∃ c : Fin n → Fin k, ∀ u v, u ≠ v → c u = c v → lt u v ∨ lt v u := by
  classical
  obtain ⟨f,hf,up⟩ := matchEnds n k lt width
  let R (x y : Fin n) := f x = Sum.inl y
  have unq : ∀ {x y z}, R x z → R y z → x = y :=
    fun {_ _ _} h h' => hf (h.trans h'.symm)
  have reaches {x y} (h : ReflTransGen R x y) : x = y ∨ lt x y := by
    induction h with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      right
      rcases ih with rfl | hxa
      · exact up _ _ hab
      · exact tr _ _ _ hxa (up _ _ hab)
  let U (x : Fin n) := Finset.univ.filter (fun y => lt x y)
  have endpoint (x : Fin n) : ∃ c : Fin k, ∃ z, ReflTransGen R x z ∧ f z = Sum.inr c := by
    let S := Finset.univ.filter (fun y => ReflTransGen R x y)
    have hx : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
    obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image S (fun y => (U y).card) ⟨x,hx⟩
    have hpath := (Finset.mem_filter.mp hz).2
    cases eq : f z with
    | inr c => exact ⟨c,z,hpath,eq⟩
    | inl w =>
      have hzw := up _ _ eq
      have hw : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpath.tail eq⟩
      have hlt : U w ⊂ U z := by
        have hs : U w ⊆ U z := by
          intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tr _ _ _ hzw (Finset.mem_filter.mp hv).2⟩
        exact (Finset.ssubset_iff_of_subset hs).mpr ⟨w,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩,
          fun h => irr w (Finset.mem_filter.mp h).2⟩
      exact False.elim ((not_lt_of_ge (hmin w hw)) (Finset.card_lt_card hlt))
  choose c hc using endpoint
  refine ⟨c, ?_⟩
  intro u v huv he
  obtain ⟨z,huz,hz⟩ := hc u
  obtain ⟨w,hvw,hw⟩ := hc v
  rw [he] at hz
  have hzw := hf (hz.trans hw.symm)
  subst w
  rcases comparable (R := R) (@unq) huz hvw with h | h
  · exact Or.inl ((reaches h).resolve_left huv)
  · exact Or.inr ((reaches h).resolve_left huv.symm)

end ChainCover

theorem OG.Sf2f68548fe2fa25a8c859425c675641d : ∀ (n : ℕ) (lt : Fin n → Fin n → Prop),
  (∀ x, ¬ lt x x) →
  (∀ x y z, lt x y → lt y z → lt x z) →
  (∀ s : Finset (Fin n),
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ lt x y ∧ ¬ lt y x) → s.card ≤ 3) →
  ∃ c : Fin n → Fin 3, ∀ u v : Fin n, u ≠ v → c u = c v → lt u v ∨ lt v u := by
  exact fun n => ChainCover.partition n 3
