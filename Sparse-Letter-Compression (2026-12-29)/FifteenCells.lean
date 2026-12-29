import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The sharp lower bound with a supported matching. The signed assumption implies this bound, and the example only addresses the matching formulation. -/

theorem SparseLetters.matchingOfSign : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)), (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (fun l => if l.val < 3 then (1 : ℚ) else -1))).det ≠ 0 → ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, (A (σ i) i).isSome = true := by
  intro A hd
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ, fun i => ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)
  cases hs : A (σ i) i with
  | none => simp [Matrix.of_apply, hs] at hi
  | some a => rfl

/- A matching transports the support to a matrix with unit diagonal. -/
namespace SmallSupport

open Finset

private lemma missingPair (M : Matrix (Fin 5) (Fin 5) ℚ) (hd : ∀ i, M i i = 1)
    (hs : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 14) :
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
  have size : S.card ≤ 14 := hs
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
    (hs : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 14) :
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
  have few : S.card ≤ 14 := hs
  have bound := (card_le_card inc).trans few
  rw [cnt] at bound
  have jc := card_le_univ J
  rw [Fintype.card_fin] at jc
  have k : J.card = 2 ∨ J.card = 3 := by
    have step : ∀ x : Fin 6, x.val * x.val + (5-x.val) * (5-x.val) ≤ 14 →
        x.val = 2 ∨ x.val = 3 := by decide
    exact step ⟨J.card, by omega⟩ bound
  have ucard : U.card = 13 := by rw [cnt]; rcases k with h|h <;> rw [h]
  have once : (S \ U).card ≤ 1 := by rw [card_sdiff_of_subset inc, ucard]; omega
  have partner (i : Fin 5) : ∃ a, a ≠ i ∧ (a ∈ J ↔ i ∈ J) := by
    by_cases e : i ∈ J
    · obtain ⟨a,ha,ne⟩ := exists_mem_ne (show 1 < J.card by omega) i
      exact ⟨a,ne,iff_of_true ha e⟩
    · obtain ⟨a,ha,ne⟩ := exists_mem_ne
        (show 1 < Jᶜ.card by rw [card_compl, Fintype.card_fin]; omega) i
      exact ⟨a,ne,iff_of_false (mem_compl.mp ha) e⟩
  have inU (a b : Fin 5) : (a,b) ∈ U ↔ (a ∈ J ↔ b ∈ J) := by
    simp only [U, mem_union, mem_product, mem_compl]
    by_cases ea : a ∈ J <;> by_cases eb : b ∈ J <;> simp [ea,eb]
  have full : U = S := by
    apply Finset.Subset.antisymm inc
    rintro ⟨i,j⟩ h
    by_contra hbad
    have wrong := mt (inU i j).mpr hbad
    obtain ⟨a,na,ea⟩ := partner i
    obtain ⟨b,nb,eb⟩ := partner j
    have ex : (i,j) ∈ S \ U := mem_sdiff.mpr ⟨h,hbad⟩
    have z (u v : Fin 5) (dif : ¬ (u ∈ J ↔ v ∈ J)) (ne : (u,v) ≠ (i,j)) :
        M u v = 0 := by
      by_contra nz
      have e : (u,v) ∈ S \ U := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,nz⟩, mt (inU u v).mp dif⟩
      exact ne (card_le_one.mp once _ e _ ex)
    have ib := z i b (fun f => wrong (f.trans eb)) (fun e => nb (congrArg Prod.snd e))
    have aj := z a j (fun f => wrong (ea.symm.trans f)) (fun e => na (congrArg Prod.fst e))
    have ab := z a b (fun f => wrong ((ea.symm.trans f).trans eb))
      (fun e => na (congrArg Prod.fst e))
    have ij : M i j ≠ 0 := (mem_filter.mp h).2
    have ai : M a i ≠ 0 := (mem_filter.mp (inc ((inU a i).mpr ea))).2
    have jb : M j b ≠ 0 := (mem_filter.mp (inc ((inU j b).mpr eb.symm))).2
    have dn : (M.submatrix ![i,a,j] ![i,j,b]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      change M i i * M a j * M j b - M i i * M a b * M j j -
        M i j * M a i * M j b + M i j * M a b * M j i +
        M i b * M a i * M j j - M i b * M a j * M j i ≠ 0
      simp [aj,ab,ib,ij,ai,jb]
    have hsub := (Matrix.rank_submatrix_le M ![i,a,j] ![i,j,b]).trans hr
    rw [Matrix.rank_of_det_ne_zero dn, Fintype.card_fin] at hsub
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hsub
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

theorem SparseLetters.twoBlocks : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)), (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))).rank = 2 → (∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, (A (σ i) i).isSome = true) → (Finset.univ.filter fun p : Fin 5 × Fin 5 => (A p.1 p.2).isSome).card ≤ 14 → ∃ I J : Finset (Fin 5), I.card = 2 ∧ J.card = 2 ∧ ∀ i j : Fin 5, ((A i j).isSome = true ↔ (i ∈ I ↔ j ∈ J)) := by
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
  have size : (Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 14 := by
    let S := Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
    let e := Equiv.prodCongr σ (Equiv.refl (Fin 5))
    change S.card ≤ 14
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

/- The two-element block supplies a difference vector on each side. -/
namespace SparseCompression

open Matrix LinearMap

private lemma lift_difference (B : Matrix (Fin 5) (Fin 5) ℚ)
    (R : Matrix (Fin 5) (Fin 3) ℚ)
    (rankB : B.rank = 2) (rankR : R.rank = 3) (z : B * R = 0)
    (j j' : Fin 5) (eqc : ∀ i, B i j = B i j') :
    ∃ x : Fin 3 → ℚ, R *ᵥ x = Pi.single j 1 - Pi.single j' 1 := by
  have inc : range R.mulVecLin ≤ ker B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, z, zero_mulVec]
  have e := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at e
  have eq : range R.mulVecLin = ker B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq inc
    rw [← Matrix.rank, rankR]
    rw [← Matrix.rank, rankB] at e
    omega
  change (Pi.single j (1 : ℚ) - Pi.single j' 1 : Fin 5 → ℚ) ∈ range R.mulVecLin
  rw [eq, mem_ker, mulVecLin_apply]
  ext i
  simp [Matrix.mulVec, dotProduct_sub, dotProduct_single, eqc]

private lemma opposite (B : Matrix (Fin 5) (Fin 5) ℚ)
    (R : Matrix (Fin 5) (Fin 3) ℚ)
    (z : B * R = 0) (i j j' : Fin 5) (ne : j ≠ j')
    (one : B i j = 1) (one' : B i j' = 1)
    (other : ∀ k, k ≠ j → k ≠ j' → B i k = 0) (l : Fin 3) :
    R j' l = -R j l := by
  have e := congrArg (fun T : Matrix (Fin 5) (Fin 3) ℚ => T i l) z
  change (B * R) i l = 0 at e
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({j,j'} : Finset (Fin 5)))] at e
  · simp [ne, one, one'] at e
    linarith
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [other k hk.1 hk.2, zero_mul]

private lemma compress_pair (K : Matrix (Fin 3) (Fin 5) ℚ)
    (M : Matrix (Fin 5) (Fin 5) ℚ) (R : Matrix (Fin 5) (Fin 3) ℚ)
    (i i' j j' : Fin 5) (hi : i ≠ i') (hk : ∀ l, K l i' = -K l i)
    (zero : ∀ u, u ≠ i → u ≠ i' → M u j = 0 ∧ M u j' = 0)
    (x : Fin 3 → ℚ) (hx : R *ᵥ x = Pi.single j 1 - Pi.single j' 1)
    (l : Fin 3) :
    ((K * M * R) *ᵥ x) l =
      K l i * ((M i j - M i j') - (M i' j - M i' j')) := by
  rw [← mulVec_mulVec, hx, ← mulVec_mulVec]
  have inner (u : Fin 5) :
      (M *ᵥ (Pi.single j 1 - Pi.single j' 1)) u = M u j - M u j' := by
    simp [Matrix.mulVec, dotProduct_sub, dotProduct_single]
  change (∑ u, K l u * (M *ᵥ (Pi.single j 1 - Pi.single j' 1)) u) = _
  simp only [inner]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,i'} : Finset (Fin 5)))]
  · simp only [Finset.sum_insert (by simpa using hi : i ∉ ({i'} : Finset (Fin 5))),
      Finset.sum_singleton, hk]
    ring
  · intro u _ hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    rw [(zero u hu.1 hu.2).1, (zero u hu.1 hu.2).2, sub_zero, mul_zero]

private lemma coordinate_vanish (u a b s t : ℚ)
    (h1 : u = a * s) (h2 : b = 0 ∨ s = 0) (h3 : u = b * t) : u = 0 := by
  rcases h2 with hb|hs
  · rw [h3, hb, zero_mul]
  · rw [h1, hs, mul_zero]

private lemma dual_test (w x : Fin 3 → ℚ) (K : Matrix (Fin 3) (Fin 5) ℚ)
    (i i' : Fin 5) (ne : i ≠ i') (hw : Kᵀ *ᵥ w = Pi.single i 1 - Pi.single i' 1)
    (w0 : w 0 = 0) (x2 : x 2 = 0)
    (Z : Matrix (Fin 3) (Fin 3) ℚ) (t : ℚ)
    (h10 : Z 1 0 = 0) (h11 : Z 1 1 = 0) (h20 : Z 2 0 = 0) (h21 : Z 2 1 = 0)
    (H : ∀ l, (Z *ᵥ x) l = K l i * t) : t = 0 := by
  have norm : ∑ l, w l * K l i = 1 := by
    rw [Matrix.mulVec_transpose] at hw
    change (w ᵥ* K) i = 1
    rw [hw]
    simp [Pi.single_eq_of_ne ne]
  have e : w ⬝ᵥ (Z *ᵥ x) = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, w0, x2, h10, h11, h20, h21]
  simp only [dotProduct, H, ← mul_assoc, ← Finset.sum_mul, norm, one_mul] at e
  exact e

private lemma obstruction (x w : Fin 3 → ℚ) (K : Matrix (Fin 3) (Fin 5) ℚ)
    (R : Matrix (Fin 5) (Fin 3) ℚ) (i i' j j' : Fin 5)
    (hi : i ≠ i') (hj : j ≠ j')
    (hw : Kᵀ *ᵥ w = Pi.single i 1 - Pi.single i' 1)
    (hx : R *ᵥ x = Pi.single j 1 - Pi.single j' 1)
    (rich : ∀ a b c d : ℚ, ∃ (Z : Matrix (Fin 3) (Fin 3) ℚ) (s t : ℚ),
      Z 1 0 = 0 ∧ Z 1 1 = 0 ∧ Z 2 0 = 0 ∧ Z 2 1 = 0 ∧
      Z 0 0 = a ∧ Z 0 1 = b ∧ Z 1 2 = c ∧ Z 2 2 = d ∧
      (∀ l, (Z *ᵥ x) l = K l i * s) ∧ (∀ l, (Zᵀ *ᵥ w) l = R j l * t)) :
    False := by
  obtain ⟨A,s,t,a10,a11,a20,a21,a00,a01,_,_,ax,aw⟩ := rich 1 0 0 0
  obtain ⟨B,p,q,b10,b11,b20,b21,b00,b01,_,_,bx,bw⟩ := rich 0 1 0 0
  have w0 : w 0 = 0 := by
    have e1 := aw 0
    have e2 := aw 1
    have e3 := bw 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, a00, a01, a10, a11, a20, a21,
      b01, b11, b21] at e1 e2 e3
    exact coordinate_vanish _ _ _ _ _ e1 e2 e3
  have x2 : x 2 = 0 := by
    obtain ⟨C,u,_,c10,c11,c20,c21,_,_,c12,c22,cx,_⟩ := rich 0 0 1 0
    obtain ⟨D,v,_,_,_,d20,d21,_,_,_,d22,dx,_⟩ := rich 0 0 0 1
    have e1 := cx 1
    have e2 := cx 2
    have e3 := dx 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, c10, c11, c12, c20, c21, c22,
      d20, d21, d22] at e1 e2 e3
    exact coordinate_vanish _ _ _ _ _ e1 e2 e3
  have hs := dual_test w x K i i' hi hw w0 x2 A s a10 a11 a20 a21 ax
  have hp := dual_test w x K i i' hi hw w0 x2 B p b10 b11 b20 b21 bx
  have x0 := ax 0
  have x1 := bx 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, a00, a01, b00, b01, x2, hs, hp] at x0 x1
  have zero : x = 0 := by
    ext l
    fin_cases l
    · exact x0
    · exact x1
    · exact x2
  have bad := congrFun hx j
  simp [zero, Pi.single_eq_of_ne hj] at bad

end SparseCompression

open SparseCompression Matrix

theorem SparseLetters.noBlocks : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)) (R : Matrix (Fin 5) (Fin 3) ℚ) (K : Matrix (Fin 3) (Fin 5) ℚ) (I J : Finset (Fin 5)), I.card = 2 → J.card = 2 → (∀ i j : Fin 5, ((A i j).isSome = true ↔ (i ∈ I ↔ j ∈ J))) → (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))).rank = 2 → (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))) * R = 0 → K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))) = 0 → R.rank = 3 → K.rank = 3 → (∀ y : Fin 6 → ℚ, y 0 + y 1 + y 2 = y 3 + y 4 + y 5 → (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 1 0 = 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 1 1 = 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 2 0 = 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 2 1 = 0) → (∀ v : Fin 4 → ℚ, ∃ y : Fin 6 → ℚ, y 0 + y 1 + y 2 = y 3 + y 4 + y 5 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 0 0 = v 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 0 1 = v 1 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 1 2 = v 2 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 2 2 = v 3) → False := by
  intro A R K I J cI cJ supp hr hR hK rr rk planar onto
  obtain ⟨i,i',hi,rfl⟩ := Finset.card_eq_two.mp cI
  obtain ⟨j,j',hj,rfl⟩ := Finset.card_eq_two.mp cJ
  let M : (Fin 6 → ℚ) → Matrix (Fin 5) (Fin 5) ℚ :=
    fun y => Matrix.of fun u v => (A u v).elim 0 y
  let B := M 1
  change B.rank = 2 at hr
  change B * R = 0 at hR
  change K * B = 0 at hK
  have pat (u v) : (A u v).isSome = true ↔ ((u = i ∨ u = i') ↔ (v = j ∨ v = j')) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using supp u v
  have hb (u v) : B u v = if ((u = i ∨ u = i') ↔ (v = j ∨ v = j')) then 1 else 0 := by
    simp only [← pat]
    unfold B M
    cases h : A u v <;> simp [h]
  have absent (y : Fin 6 → ℚ) (u v) (h : ¬ ((u = i ∨ u = i') ↔ (v = j ∨ v = j'))) :
      M y u v = 0 := by
    rw [← pat] at h
    cases e : A u v <;> simp [M,e] at h ⊢
  have kt : Bᵀ * Kᵀ = 0 := by rw [← Matrix.transpose_mul, hK, Matrix.transpose_zero]
  obtain ⟨x,hx⟩ := lift_difference B R hr rr hR j j' (by intro u; simp [hb])
  obtain ⟨w,hw⟩ := lift_difference Bᵀ Kᵀ (by rw [rank_transpose,hr])
    (by rw [rank_transpose,rk]) kt i i' (by intro u; simp [hb])
  have ro (l) : R j' l = -R j l :=
    opposite B R hR i j j' hj (by simp [hb]) (by simp [hb])
      (by intro u a b; simp [hb,a,b]) l
  have ko (l) : K l i' = -K l i :=
    opposite Bᵀ Kᵀ kt j i i' hi (by simp [hb]) (by simp [hb])
      (by intro u a b; simp [hb,a,b]) l
  apply obstruction x w K R i i' j j' hi hj hw hx
  intro a b c d
  obtain ⟨y, hy, e00, e01, e12, e22⟩ := onto ![a,b,c,d]
  obtain ⟨e10, e11, e20, e21⟩ := planar y hy
  refine ⟨K * M y * R,
    (M y i j - M y i j') - (M y i' j - M y i' j'),
    (M y i j - M y i' j) - (M y i j' - M y i' j'),
    e10, e11, e20, e21, e00, e01, e12, e22, ?_, ?_⟩
  · apply compress_pair K (M y) R i i' j j' hi ko _ x hx
    intro u hu hu'
    exact ⟨absent y u j (by simp [hu,hu']), absent y u j' (by simp [hu,hu'])⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
    apply compress_pair Rᵀ (M y)ᵀ Kᵀ j j' i i' hj ro _ w hw
    intro v hv hv'
    exact ⟨absent y i v (by simp [hv,hv']), absent y i' v (by simp [hv,hv'])⟩

namespace SparseLetters

open Matrix

abbrev Pattern := Fin 5 → Fin 5 → Option (Fin 6)

def cells (A : Pattern) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => (A p.1 p.2).isSome).card

def matched (A : Pattern) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), ∀ i, (A (σ i) i).isSome = true

def letters (A : Pattern) (y : Fin 6 → ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => (A i j).elim 0 y

def balanced (y : Fin 6 → ℚ) : Prop := y 0 + y 1 + y 2 = y 3 + y 4 + y 5

def compression (A : Pattern) (R : Matrix (Fin 5) (Fin 3) ℚ)
    (K : Matrix (Fin 3) (Fin 5) ℚ) : Prop :=
  (letters A 1).rank = 2 ∧ letters A 1 * R = 0 ∧ K * letters A 1 = 0 ∧
  R.rank = 3 ∧ K.rank = 3 ∧
  (∀ y, balanced y →
    (K * letters A y * R) 1 0 = 0 ∧ (K * letters A y * R) 1 1 = 0 ∧
    (K * letters A y * R) 2 0 = 0 ∧ (K * letters A y * R) 2 1 = 0) ∧
  (∀ v : Fin 4 → ℚ, ∃ y, balanced y ∧
    (K * letters A y * R) 0 0 = v 0 ∧ (K * letters A y * R) 0 1 = v 1 ∧
    (K * letters A y * R) 1 2 = v 2 ∧ (K * letters A y * R) 2 2 = v 3)

def sample : Pattern :=
  ![![some 3, some 4, none, none, none],
    ![some 3, some 3, none, none, none],
    ![none, none, some 0, some 1, some 2],
    ![none, none, some 0, some 0, some 0],
    ![some 3, some 5, some 0, some 0, some 0]]

def rightBasis : Matrix (Fin 5) (Fin 3) ℚ :=
  !![0,0,1; 0,0,-1; 1,1,0; -1,0,0; 0,-1,0]

def leftBasis : Matrix (Fin 3) (Fin 5) ℚ :=
  !![0,0,1,-1,0; 1,-1,0,0,0; 0,-1,0,-1,1]

theorem sampleSize : cells sample = 15 := by decide +kernel

theorem sampleMatch : matched sample := by
  exact ⟨Equiv.refl _, by decide +kernel⟩

private lemma values (y : Fin 6 → ℚ) : letters sample y =
    !![y 3,y 4,0,0,0; y 3,y 3,0,0,0; 0,0,y 0,y 1,y 2;
      0,0,y 0,y 0,y 0; y 3,y 5,y 0,y 0,y 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sampleCompression : compression sample rightBasis leftBasis := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · let U : Matrix (Fin 5) (Fin 2) ℚ := !![1,0; 1,0; 0,1; 0,1; 1,1]
    let V : Matrix (Fin 2) (Fin 5) ℚ := !![1,1,0,0,0; 0,0,1,1,1]
    have prod : letters sample 1 = U * V := by decide +kernel
    have sub : ((letters sample 1).submatrix ![0,2] ![0,2]).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      decide +kernel
    have h := Matrix.rank_submatrix_le (letters sample 1) ![0,2] ![0,2]
    rw [Matrix.rank_of_det_ne_zero sub, Fintype.card_fin] at h
    refine le_antisymm ?_ h
    rw [prod]
    exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)
  · decide +kernel
  · decide +kernel
  · have sub : (rightBasis.submatrix ![3,4,0] id).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      decide +kernel
    have h := Matrix.rank_submatrix_le rightBasis ![3,4,0] id
    rw [Matrix.rank_of_det_ne_zero sub, Fintype.card_fin] at h
    exact le_antisymm (by simpa using Matrix.rank_le_card_width rightBasis) h
  · have sub : (leftBasis.submatrix id ![2,0,4]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      decide +kernel
    have h := Matrix.rank_submatrix_le leftBasis id ![2,0,4]
    rw [Matrix.rank_of_det_ne_zero sub, Fintype.card_fin] at h
    exact le_antisymm (by simpa using Matrix.rank_le_card_height leftBasis) h
  · intro y _
    simp [Matrix.mul_apply, Fin.sum_univ_succ, values, rightBasis, leftBasis]
  · intro v
    let a := (v 0 + v 1) / 3
    let b := (v 2 + v 3) / 3
    refine ⟨![a, a-v 0, a-v 1, b, b-v 2, b-v 3], ?_⟩
    simp [balanced, Matrix.mul_apply, Fin.sum_univ_succ, values, rightBasis,
      leftBasis, a, b]
    ring

theorem sampleSingular :
    (letters sample (fun k => if k.val < 3 then 1 else -1)).det = 0 := by
  apply Matrix.det_zero_of_row_eq (show (0 : Fin 5) ≠ 1 by decide)
  decide +kernel

theorem lowerBound {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ} (m : matched A) (h : compression A R K) :
    15 ≤ cells A := by
  obtain ⟨r, br, kb, rr, rk, plane, onto⟩ := h
  by_contra! hs
  obtain ⟨I,J,ci,cj,shape⟩ := twoBlocks A r m (show cells A ≤ 14 by omega)
  exact noBlocks A R K I J ci cj shape r br kb rr rk plane onto

theorem signedLowerBound {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ}
    (hd : (letters A (fun k => if k.val < 3 then 1 else -1)).det ≠ 0)
    (h : compression A R K) : 15 ≤ cells A :=
  lowerBound (matchingOfSign A hd) h

theorem leastSize : IsLeast {n : ℕ | ∃ (A : Pattern) (R : Matrix (Fin 5) (Fin 3) ℚ)
    (K : Matrix (Fin 3) (Fin 5) ℚ), matched A ∧ compression A R K ∧ cells A = n} 15 := by
  refine ⟨⟨sample,rightBasis,leftBasis,sampleMatch,sampleCompression,sampleSize⟩,?_⟩
  rintro n ⟨A,R,K,hm,hc,rfl⟩
  exact lowerBound hm hc

end SparseLetters
