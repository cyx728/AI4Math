import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 1400000

namespace TwoColumnSigns

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Expanding a determinant with just two variable rows.
private lemma twoRows (A B : Matrix ι ι ℂ) (a b : ι) (hab : a ≠ b)
    (supp : ∀ i, i ≠ a → i ≠ b → B i = 0) :
    ∃ c d e : ℂ, ∀ t : ℂ, (A + t • B).det = c + t * d + t ^ 2 * e := by
  let F (x y : ι → ℂ) := ((A.updateRow b y).updateRow a x).det
  refine ⟨F (A a) (A b), F (A a) (B b) + F (B a) (A b), F (B a) (B b), ?_⟩
  intro t
  have h : A + t • B =
      (A.updateRow a (A a + t • B a)).updateRow b (A b + t • B b) := by
    ext i j
    by_cases hb : i = b
    · subst i
      simp
    by_cases ha : i = a
    · subst i
      simp [hab]
    · simp [ha, hb, supp i ha hb]
  rw [h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_comm A hab, Matrix.updateRow_comm A hab]
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, F]
  ring

-- Subtract a representative from every other nonzero row of B.
private lemma twoTypesAux (a b : ι) (hab : a ≠ b) (s : Finset ι)
    (A B : Matrix ι ι ℂ)
    (hs : ∀ i, i ≠ a → i ≠ b → B i ≠ 0 → i ∈ s ∧ (B i = B a ∨ B i = B b)) :
    ∃ c d e : ℂ, ∀ t : ℂ, (A + t • B).det = c + t * d + t ^ 2 * e := by
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    apply twoRows A B a b hab
    intro i ha hb
    by_contra hi
    exact Finset.notMem_empty i (hs i ha hb hi).1
  | @insert i s _ ih =>
    by_cases h : i ≠ a ∧ i ≠ b ∧ B i ≠ 0
    · obtain ⟨ha, hb, hn⟩ := h
      obtain ⟨j, hij, heq⟩ : ∃ j, i ≠ j ∧ B i = B j := by
        rcases (hs i ha hb hn).2 with hj | hj
        · exact ⟨a, ha, hj⟩
        · exact ⟨b, hb, hj⟩
      let C := A.updateRow i (A i + (-1 : ℂ) • A j)
      let D := B.updateRow i 0
      have hD : ∀ k, k ≠ a → k ≠ b → D k ≠ 0 → k ∈ s ∧ (D k = D a ∨ D k = D b) := by
        intro k ka kb hkn
        have ki : k ≠ i := by
          rintro rfl
          exact hkn Matrix.updateRow_self
        simp only [D, Matrix.updateRow_ne ki, Matrix.updateRow_ne ha.symm,
          Matrix.updateRow_ne hb.symm] at hkn ⊢
        obtain ⟨hm, ht⟩ := hs k ka kb hkn
        exact ⟨(Finset.mem_insert.mp hm).resolve_left ki, ht⟩
      obtain ⟨c,d,e,hq⟩ := ih C D hD
      refine ⟨c,d,e,fun t => ?_⟩
      have hc : C + t • D = (A + t • B).updateRow i
          ((A + t • B) i + (-1 : ℂ) • (A + t • B) j) := by
        ext k l
        by_cases hk : k = i
        · subst k
          simp [C, D, heq]
        · simp [C, D, hk]
      rw [← hq, hc, Matrix.det_updateRow_add_smul_self _ hij]
    · apply ih A B
      intro k ha hb hn
      obtain ⟨hm, ht⟩ := hs k ha hb hn
      have ki : k ≠ i := by
        rintro rfl
        exact h ⟨ha,hb,hn⟩
      exact ⟨(Finset.mem_insert.mp hm).resolve_left ki, ht⟩

private lemma scaledDet (A B : Matrix ι ι ℂ) (a b : ι) (hab : a ≠ b)
    (cols : ∀ j, B.transpose j = B.transpose a ∨ B.transpose j = B.transpose b)
    (hzero : ∀ t : ℂ, 3 * t ^ 2 + 1 = 0 → (A + t • B).det = 0) :
    ∀ u : ℂ, (A + u • B).det = (1 + 3 * u ^ 2) * A.det := by
  obtain ⟨c,d,e,hq⟩ := twoTypesAux a b hab Finset.univ A.transpose B.transpose
    (fun j _ _ _ => ⟨Finset.mem_univ _, cols j⟩)
  have f (t : ℂ) : (A + t • B).det = c + t * d + t^2 * e := by
    rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_smul]
    exact hq t
  let z : ℂ := Complex.I * (Real.sqrt 3 : ℂ) / 3
  have hz : 3 * z ^ 2 + 1 = 0 := by
    unfold z
    rw [div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hn : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz
    norm_num at hz
  have hp := hzero z hz
  have hm := hzero (-z) (by rw [neg_sq]; exact hz)
  rw [f] at hp hm
  have hd : d = 0 := by
    have h : (2 * z) * d = 0 := by linear_combination hp - hm
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
  have he : e = 3 * c := by linear_combination -3 * hp + e * hz + 3 * z * hd
  have hc : A.det = c := by simpa using f 0
  intro u
  rw [f, hd, he, hc]
  ring

open Equiv

private noncomputable def weights (t : ℂ) (v : Fin 3 × Fin 3) : ℂ :=
  (!![-2*t, -2*t, -2*t;
        1, -(1+3*t)/2, (3*t-1)/2;
        1, (3*t-1)/2, -(1+3*t)/2] : Matrix (Fin 3) (Fin 3) ℂ) v.1 v.2

private lemma signsThree (t : ℂ) (ht : 3 * t^2 + 1 = 0) (σ : Perm (Fin 3)) :
    (∏ k, weights t (k, σ k)) = (((Perm.sign σ : ℤˣ) : ℤ) : ℂ) + t := by
  let s : Finset (Perm (Fin 3)) :=
    {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 0 2, swap 0 2 * swap 0 1}
  have hs : s = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin]
    decide +kernel
  have h : σ ∈ s := hs.symm ▸ Finset.mem_univ σ
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.prod_univ_three, weights, Perm.sign_swap', swap_apply_def, Perm.mul_apply] <;>
    first
    | linear_combination ht
    | linear_combination -ht
    | linear_combination (-3*t/2 - 1) * ht
    | linear_combination (-3*t/2 + 1) * ht

-- The support may have arbitrary row patterns. Only its column types matter.
theorem twoColumnPolynomial (mask : ι → ι → Bool)
    (σ : ι → ι → Equiv.Perm (Fin 3)) (a b : ι) (hab : a ≠ b)
    (types : ∀ j, (∀ i, mask i j = mask i a) ∨ (∀ i, mask i j = mask i b)) :
    let E : Matrix ι ι (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
      Matrix.of fun i j => if mask i j then ∏ k : Fin 3, MvPolynomial.X (k, σ i j k) else 0
    let S : Matrix ι ι ℂ :=
      Matrix.of fun i j => if mask i j then ((((Equiv.Perm.sign (σ i j)) : ℤˣ) : ℤ) : ℂ) else 0
    let B : Matrix ι ι ℂ := Matrix.of fun i j => if mask i j then 1 else 0
    E.det = 0 → ∀ t : ℂ, (S + t • B).det = (1 + 3 * t ^ 2) * S.det := by
  intro E S B hE
  apply scaledDet S B a b hab
  · intro j
    rcases types j with ha | hb
    · left
      funext i
      simp only [B, Matrix.transpose_apply, Matrix.of_apply, ha]
    · right
      funext i
      simp only [B, Matrix.transpose_apply, Matrix.of_apply, hb]
  · intro t ht
    let f := MvPolynomial.eval₂Hom (Rat.castHom ℂ) (weights t)
    have hf : E.map f = S + t • B := by
      ext i j
      change f (E i j) = S i j + t * B i j
      simp only [E, S, B, Matrix.of_apply]
      split
      · rw [map_prod]
        simp only [f, MvPolynomial.eval₂Hom_X', mul_one]
        exact signsThree t ht (σ i j)
      · simp
    rw [← hf]
    exact (f.map_det E).symm.trans (by rw [hE, map_zero])

end TwoColumnSigns
