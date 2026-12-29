import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

theorem OG.S180786f8dedab957078225045de97aae : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), 2 ≤ n → (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → Nat.lt S.card (Finset.univ.filter (fun j ↦ ∃ i ∈ S, A i j ≠ 0)).card) → ∃ σ : Equiv.Perm (Fin n), ∀ i, A i (σ i) ≠ 0 := by
  intro n A hn h
  let T (i : Fin n) := Finset.univ.filter fun j => A i j ≠ 0
  have aux (S : Finset (Fin n)) (hs : S.Nonempty) (hp : S ≠ Finset.univ) :
      S.card < (S.biUnion T).card := by
    have e : S.biUnion T = Finset.univ.filter (fun j ↦ ∃ i ∈ S, A i j ≠ 0) := by
      ext j
      simp [T]
    rw [e]
    exact h S hs hp
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion T).card := by
    by_cases hs : S = ∅
    · simp [hs]
    by_cases hu : S = Finset.univ
    · subst S
      let x : Fin n := ⟨0, by omega⟩
      let y : Fin n := ⟨1, by omega⟩
      have hy : y ≠ x := by
        intro he
        have hval := congrArg Fin.val he
        exact (by decide : 1 ≠ (0 : ℕ)) hval
      have hh := aux (Finset.univ.erase x) ⟨y, by simp [hy]⟩ (by
        intro he
        have he' := Finset.notMem_erase x Finset.univ
        rw [he] at he'
        exact he' (Finset.mem_univ _))
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hh
      have hm : (Finset.univ.erase x).biUnion T ⊆ Finset.univ.biUnion T := by
        intro j hj
        obtain ⟨i, _, hij⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hij⟩
      have hle := Finset.card_le_card hm
      omega
    exact (aux S (Finset.nonempty_iff_ne_empty.mpr hs) hu).le
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  exact fun i => (Finset.mem_filter.mp (hm i)).2
