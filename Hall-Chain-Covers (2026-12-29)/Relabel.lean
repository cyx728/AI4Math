import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

private lemma strictRelabel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (σ τ : Equiv.Perm (Fin n))
    (h : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      S.card < (Finset.univ.filter (fun j ↦ ∃ i ∈ S, A i j ≠ 0)).card)
    (S : Finset (Fin n)) (hs : S.Nonempty) (hn : S ≠ Finset.univ) :
    S.card < (Finset.univ.filter (fun j ↦ ∃ i ∈ S, A (σ i) (τ j) ≠ 0)).card := by
  let T := S.map σ.toEmbedding
  have hc : T.card = S.card := Finset.card_map _
  have ht : T ≠ Finset.univ := by
    rw [← Finset.card_lt_iff_ne_univ, hc]
    exact (Finset.card_lt_iff_ne_univ S).mpr hn
  have hp := h T (Finset.map_nonempty.mpr hs) ht
  rw [hc] at hp
  apply lt_of_lt_of_le hp
  apply Finset.card_le_card_of_injOn τ.symm
  · intro j hj
    obtain ⟨i, hi, hij⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, by simpa using hij⟩
  · exact τ.symm.injective.injOn

theorem OG.Sb9d73a845457d67d80b991ca38f1b98c : ∀ (A : Matrix (Fin 5) (Fin 5) ℚ) (σ τ : Equiv.Perm (Fin 5)), (∀ S : Finset (Fin 5), S.Nonempty → S ≠ Finset.univ → Nat.lt S.card (Finset.univ.filter (fun j ↦ ∃ i ∈ S, A i j ≠ 0)).card) → ∀ S : Finset (Fin 5), S.Nonempty → S ≠ Finset.univ → Nat.lt S.card (Finset.univ.filter (fun j ↦ ∃ i ∈ S, A (σ i) (τ j) ≠ 0)).card := by
  exact fun A σ τ => strictRelabel A σ τ
