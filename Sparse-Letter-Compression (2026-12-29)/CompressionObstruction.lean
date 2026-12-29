import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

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

theorem OG.Sf04591733b1cec8792ea137404ee0d8f : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)) (R : Matrix (Fin 5) (Fin 3) ℚ) (K : Matrix (Fin 3) (Fin 5) ℚ) (I J : Finset (Fin 5)), I.card = 2 → J.card = 2 → (∀ i j : Fin 5, ((A i j).isSome = true ↔ (i ∈ I ↔ j ∈ J))) → (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))).rank = 2 → (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))) * R = 0 → K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (1 : Fin 6 → ℚ))) = 0 → R.rank = 3 → K.rank = 3 → (∀ y : Fin 6 → ℚ, y 0 + y 1 + y 2 = y 3 + y 4 + y 5 → (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 1 0 = 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 1 1 = 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 2 0 = 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 2 1 = 0) → (∀ v : Fin 4 → ℚ, ∃ y : Fin 6 → ℚ, y 0 + y 1 + y 2 = y 3 + y 4 + y 5 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 0 0 = v 0 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 0 1 = v 1 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 1 2 = v 2 ∧ (K * (Matrix.of (fun i j => (A i j).elim (0 : ℚ) y)) * R) 2 2 = v 3) → False := by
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
