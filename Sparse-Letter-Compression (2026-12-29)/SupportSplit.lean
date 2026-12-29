import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- A matching transports the support to a matrix with unit diagonal. -/
namespace SmallSupport

open Finset

private lemma missingPair (M : Matrix (Fin 5) (Fin 5) ℚ) (hd : ∀ i, M i i = 1)
    (hs : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 13) :
    ∃ i j, M i j = 0 ∧ M j i = 0 := by
  let S := univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
  let T := S.image Prod.swap
  have ht : T.card = S.card := card_image_of_injective _ (Equiv.prodComm _ _).injective
  let d : Fin 5 → Fin 5 × Fin 5 := fun i => (i, i)
  have di : Function.Injective d := fun _ _ h => congrArg Prod.fst h
  have ds : univ.image d ⊆ S ∩ T := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    have hi : d i ∈ S := by simp [d, S, hd]
    exact mem_inter.mpr ⟨hi, mem_image.mpr ⟨d i, hi, rfl⟩⟩
  have dc := card_le_card ds
  rw [card_image_of_injective _ di, card_univ, Fintype.card_fin] at dc
  have u := card_union_add_card_inter S T
  have size : S.card ≤ 13 := hs
  by_contra! hall
  have full : S ∪ T = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,j⟩
    by_cases h : M i j = 0
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i), by simp [S, hall i j h], rfl⟩)
    · exact mem_union_left _ (by simp [S, h])
  rw [full, card_univ, Fintype.card_prod, Fintype.card_fin] at u
  omega

private lemma splitSupport (M : Matrix (Fin 5) (Fin 5) ℚ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (hd : ∀ i, M i i = 1)
    (hr : M.rank ≤ 2)
    (hs : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 13) :
    ∃ J : Finset (Fin 5), J.card = 2 ∧ ∀ i j, (M i j ≠ 0 ↔ (i ∈ J ↔ j ∈ J)) := by
  obtain ⟨p,q,pq,qp⟩ := missingPair M hd hs
  have factor (i j) : M i j = M i p * M p j + M i q * M q j := by
    have hz : (M.submatrix ![p,q,i] ![p,q,j]).det = 0 := by
      by_contra hn
      have h := (Matrix.rank_submatrix_le M ![p,q,i] ![p,q,j]).trans hr
      rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at h
      exact (by decide : ¬ (3 : ℕ) ≤ 2) h
    rw [Matrix.det_fin_three] at hz
    change M p p * M q q * M i j - M p p * M q j * M i q -
      M p q * M q p * M i j + M p q * M q j * M i p +
      M p j * M q p * M i q - M p j * M q q * M i p = 0 at hz
    rw [hd, hd, pq, qp] at hz
    linarith
  let J := univ.filter fun i => M i p * M p i = 1
  have across (i) : i ∉ J → M i q * M q i = 1 := by
    intro hi
    have e := factor i i
    rw [hd] at e
    have f : M i p * M p i ≠ 1 := by simpa [J] using hi
    have z : M i p * M p i = 0 := by
      rcases hb i p with a|a
      · rw [a, zero_mul]
      rcases hb p i with b|b
      · rw [b, mul_zero]
      simp [a,b] at f
    linarith
  have solid (r i j : Fin 5) (hi : M i r * M r i = 1) (hj : M j r * M r j = 1) :
      M i r * M r j = 1 := by
    have a : M i r = 1 := (hb i r).resolve_left (by intro h; simp [h] at hi)
    have b : M r j = 1 := (hb r j).resolve_left (by intro h; simp [h] at hj)
    simp [a,b]
  have hn (i j) : 0 ≤ M i j := by rcases hb i j with h|h <;> simp [h]
  let S := univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
  let U := J ×ˢ J ∪ Jᶜ ×ˢ Jᶜ
  have inc : U ⊆ S := by
    rintro ⟨i,j⟩ hu
    change (i,j) ∈ J ×ˢ J ∪ Jᶜ ×ˢ Jᶜ at hu
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change M i j ≠ 0
    rw [factor]
    rcases mem_union.mp hu with h|h
    · obtain ⟨hi,hj⟩ := mem_product.mp h
      rw [solid p i j (mem_filter.mp hi).2 (mem_filter.mp hj).2]
      linarith [mul_nonneg (hn i q) (hn q j)]
    · obtain ⟨hi,hj⟩ := mem_product.mp h
      rw [solid q i j (across i (mem_compl.mp hi)) (across j (mem_compl.mp hj))]
      linarith [mul_nonneg (hn i p) (hn p j)]
  have dis : Disjoint (J ×ˢ J) (Jᶜ ×ˢ Jᶜ) := by
    exact disjoint_left.mpr fun _ h k => (mem_compl.mp (mem_product.mp k).1) (mem_product.mp h).1
  have cnt : U.card = J.card * J.card + (5-J.card) * (5-J.card) := by
    dsimp only [U]
    rw [card_union_of_disjoint dis, card_product, card_product, card_compl, Fintype.card_fin]
  have few : S.card ≤ 13 := hs
  have bound := (card_le_card inc).trans few
  rw [cnt] at bound
  have jc := card_le_univ J
  rw [Fintype.card_fin] at jc
  have k : J.card = 2 ∨ J.card = 3 := by
    have step : ∀ x : Fin 6, x.val * x.val + (5-x.val) * (5-x.val) ≤ 13 →
        x.val = 2 ∨ x.val = 3 := by decide
    exact step ⟨J.card, by omega⟩ bound
  have full : U = S := eq_of_subset_of_card_le inc (few.trans (by rw [cnt]; rcases k with h|h <;> rw [h]))
  have iffJ (i j) : M i j ≠ 0 ↔ (i ∈ J ↔ j ∈ J) := by
    have e : (i,j) ∈ S ↔ (i,j) ∈ U := by rw [full]
    simp only [S, U, mem_filter, mem_univ, true_and, mem_union, mem_product, mem_compl] at e
    rw [e]
    by_cases a : i ∈ J <;> by_cases b : j ∈ J <;> simp [a,b]
  rcases k with h|h
  · exact ⟨J,h,iffJ⟩
  · refine ⟨Jᶜ, by rw [card_compl, Fintype.card_fin, h], fun i j => ?_⟩
    rw [iffJ, mem_compl, mem_compl, not_iff_not]

end SmallSupport

theorem OG.Sf3ba0eef1364d8f70c9fd690dbe6fcd3 : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)), (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))).rank = 2 → (∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, (A (σ i) i).isSome = true) → (Finset.univ.filter fun p : Fin 5 × Fin 5 => (A p.1 p.2).isSome).card ≤ 13 → ∃ I J : Finset (Fin 5), I.card = 2 ∧ J.card = 2 ∧ ∀ i j : Fin 5, ((A i j).isSome = true ↔ (i ∈ I ↔ j ∈ J)) := by
  intro A hr hmatch hsize
  obtain ⟨σ, hσ⟩ := hmatch
  let B : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => (A i j).elim 0 (1 : Fin 6 → ℚ)
  let M := B.submatrix σ id
  have hb (i j) : M i j = 0 ∨ M i j = 1 := by
    change (A (σ i) j).elim (0 : ℚ) (1 : Fin 6 → ℚ) = 0 ∨
      (A (σ i) j).elim (0 : ℚ) (1 : Fin 6 → ℚ) = 1
    cases A (σ i) j <;> simp
  have hm (i j) : M i j ≠ 0 ↔ (A (σ i) j).isSome = true := by
    change (A (σ i) j).elim (0 : ℚ) (1 : Fin 6 → ℚ) ≠ 0 ↔ _
    cases A (σ i) j <;> simp
  have diag (i) : M i i = 1 := (hb i i).resolve_left ((hm i i).mpr (hσ i))
  have rk : M.rank ≤ 2 := (Matrix.rank_submatrix_le B σ id).trans hr.le
  have size : (Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 13 := by
    let S := Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
    let e := Equiv.prodCongr σ (Equiv.refl (Fin 5))
    change S.card ≤ 13
    rw [← Finset.card_image_of_injective S e.injective]
    apply le_trans _ hsize
    apply Finset.card_le_card
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm _ _).mp (Finset.mem_filter.mp hp).2⟩
  obtain ⟨J,cJ,hJ⟩ := SmallSupport.splitSupport M hb diag rk size
  refine ⟨J.image σ,J, by rw [Finset.card_image_of_injective _ σ.injective, cJ],cJ,?_⟩
  intro i j
  obtain ⟨u, rfl⟩ := σ.surjective i
  rw [← hm, hJ]
  simp [Finset.mem_image]
