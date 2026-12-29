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
    (A + B).det = 4 * A.det := by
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
  have h1 := f 1
  rw [one_smul] at h1
  rw [h1, hd, he, hc]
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

end TwoColumnSigns

theorem OG.Sb383a7c93149e42f5531d23691475ae5 : ∀ (p q : ℕ) (σ : Fin (p + q) → Fin (p + q) → Equiv.Perm (Fin 3)), 1 ≤ p → 1 ≤ q →
  let E : Matrix (Fin (p + q)) (Fin (p + q)) (MvPolynomial (Fin 3 × Fin 3) ℚ) := fun i j =>
    if (i.val < p - 1 ∧ p ≤ j.val) ∨ (p - 1 ≤ i.val ∧ i.val < p + q - 2 ∧ j.val < p) then 0
    else ∏ k : Fin 3, MvPolynomial.X (k, σ i j k)
  let S : Matrix (Fin (p + q)) (Fin (p + q)) ℤ := fun i j =>
    if (i.val < p - 1 ∧ p ≤ j.val) ∨ (p - 1 ≤ i.val ∧ i.val < p + q - 2 ∧ j.val < p) then 0
    else ((Equiv.Perm.sign (σ i j) : ℤˣ) : ℤ)
  E.det = 0 → S.det = 2 ^ (p + q - 2) * (S.map (fun x => if x = 1 then (1 : ℤ) else 0)).det := by
  intro p q σ hp hq E S hE
  let A := S.map (fun z : ℤ => (z : ℂ))
  let P := S.map (fun z => if z = 1 then (1 : ℤ) else 0)
  let B : Matrix (Fin (p+q)) (Fin (p+q)) ℂ := Matrix.of fun i j =>
    if (i.val < p - 1 ∧ p ≤ j.val) ∨ (p - 1 ≤ i.val ∧ i.val < p + q - 2 ∧ j.val < p)
    then 0 else 1
  let a : Fin (p+q) := ⟨0, by omega⟩
  let b : Fin (p+q) := ⟨p, by omega⟩
  have hab : a ≠ b := by
    intro he
    have ha := congrArg Fin.val he
    change 0 = p at ha
    omega
  have cols : ∀ j, B.transpose j = B.transpose a ∨ B.transpose j = B.transpose b := by
    intro j
    by_cases hj : j.val < p
    · left
      funext i
      simp [B, a, hj, not_le.mpr hj, Nat.not_le.mpr hp, show 0 < p from hp]
    · right
      funext i
      simp [B, b, hj, le_of_not_gt hj]
  have hz : ∀ t : ℂ, 3 * t ^ 2 + 1 = 0 → (A + t • B).det = 0 := by
    intro t ht
    let f := MvPolynomial.eval₂Hom (Rat.castHom ℂ) (TwoColumnSigns.weights t)
    have hf : E.map f = A + t • B := by
      ext i j
      change f (E i j) = (S i j : ℂ) + t * B i j
      simp only [E, S, B, Matrix.of_apply]
      split
      · simp
      · rw [map_prod]
        simp only [f, MvPolynomial.eval₂Hom_X', mul_one]
        exact TwoColumnSigns.signsThree t ht (σ i j)
    rw [← hf]
    exact (f.map_det E).symm.trans (by rw [hE, map_zero])
  have hscale : A + B = (2 : ℂ) • P.map (fun z => (z : ℂ)) := by
    ext i j
    change (S i j : ℂ) + B i j = 2 * (((if S i j = 1 then 1 else 0) : ℤ) : ℂ)
    simp only [S, B, Matrix.of_apply]
    split
    · norm_num
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i j)) with h | h <;> norm_num [h]
  have main := TwoColumnSigns.scaledDet A B a b hab cols hz
  rw [hscale, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det] at main
  have ha : A.det = (S.det : ℂ) := (Int.cast_det S).symm
  rw [ha] at main
  have hexp : (2 : ℂ) ^ (p+q) = 4 * 2 ^ (p+q-2) := by
    calc
      _ = (2 : ℂ) ^ ((p+q-2)+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ p+q)]
      _ = _ := by rw [pow_add]; ring
  rw [hexp, mul_assoc] at main
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) main.symm
