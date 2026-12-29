import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.NormNum

namespace LetterDet

open MvPolynomial
abbrev Poly := MvPolynomial (Fin 6) ℤ
abbrev Expo := Fin 6 →₀ ℕ

private lemma productOfLetters {n : ℕ} (p : Fin n → Poly)
    (h : ∀ i, ∃ l, p i = X l) (s : Finset (Fin n)) :
    ∃ m : Expo, ∏ i ∈ s, p i = monomial m 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.prod_empty, monomial_zero', C_1]
  | @insert i s hi ih =>
    obtain ⟨l,hl⟩ := h i
    obtain ⟨m,hm⟩ := ih
    refine ⟨Finsupp.single l 1 + m, ?_⟩
    rw [Finset.prod_insert hi, hl, hm]
    change monomial (Finsupp.single l 1) (1 : ℤ) * monomial m 1 = _
    rw [monomial_mul_monomial, one_mul]

private lemma oneTerm {n : ℕ} (L : Fin n → Fin n → Option (Fin 6))
    (σ : Equiv.Perm (Fin n)) (s : Finset Expo) :
    let p : Fin n → Poly := fun i => (L i (σ i)).elim 0 X
    let t := (↑((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Poly) * ∏ i, p i
    (∑ m ∈ s, (t.coeff m).natAbs) ≤ if (∀ i, (L i (σ i)).isSome) then 1 else 0 := by
  intro p t
  split
  next h =>
    have hp (i : Fin n) : ∃ l, p i = X l := by
      have hi := h i
      cases eq : L i (σ i) with
      | none => simp [eq] at hi
      | some l => exact ⟨l, by simp [p,eq]⟩
    obtain ⟨m,hm⟩ := productOfLetters p hp Finset.univ
    have hc (e : Expo) : (t.coeff e).natAbs = if m = e then 1 else 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
        by_cases he : m = e <;> simp [t, hsign, hm, coeff_monomial, he]
    simp only [hc, Finset.sum_ite_eq]
    split <;> decide
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hp : p i = 0 := by
      cases eq : L i (σ i) with
      | none => simp [p, eq]
      | some l => simp [eq] at hi
    have hz : ∏ j, p j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hp
    simp [t, hz]

private lemma mass {n : ℕ} (L : Fin n → Fin n → Option (Fin 6)) (s : Finset Expo) :
    let A : Matrix (Fin n) (Fin n) Poly := Matrix.of fun i j => (L i j).elim 0 X
    (∑ m ∈ s, (A.det.coeff m).natAbs) ≤
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, (L i (σ i)).isSome)).card := by
  intro A
  let term (σ : Equiv.Perm (Fin n)) : Poly :=
    (↑((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Poly) * ∏ i, A i (σ i)
  have hd : A.det = ∑ σ, term σ := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [hd]
  simp only [coeff_sum]
  calc
    _ ≤ ∑ m ∈ s, ∑ σ, ((term σ).coeff m).natAbs :=
      Finset.sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
    _ = ∑ σ, ∑ m ∈ s, ((term σ).coeff m).natAbs := Finset.sum_comm
    _ ≤ ∑ σ : Equiv.Perm (Fin n), if (∀ i, (L i (σ i)).isSome) then 1 else 0 :=
      Finset.sum_le_sum fun σ _ => oneTerm L σ s
    _ = _ := by rw [Finset.sum_boole]; rfl

end LetterDet

theorem OG.Sfb11a35f7292215129f4a479887c8842 : ∀ (n : ℕ) (L : Fin n → Fin n → Option (Fin 6)), (Matrix.of (fun i j => (L i j).elim (0 : MvPolynomial (Fin 6) ℤ) MvPolynomial.X)).det.support.sum (fun m => ((Matrix.of (fun i j => (L i j).elim (0 : MvPolynomial (Fin 6) ℤ) MvPolynomial.X)).det.coeff m).natAbs) ≤ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, (L i (σ i)).isSome)).card := by
  intro n L
  exact LetterDet.mass L (Matrix.of (fun i j => (L i j).elim
    (0 : MvPolynomial (Fin 6) ℤ) MvPolynomial.X)).det.support
