import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.NormNum

namespace LetterParity

open MvPolynomial

/-- In any integer polynomial the mass and the evaluation at ones agree in
characteristic two. -/
theorem evalOnes {α : Type} (p : MvPolynomial α ℤ) :
    ((∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) : ZMod 2) =
      ((eval (fun _ : α => (1 : ℤ)) p : ℤ) : ZMod 2) := by
  rw [eval_eq, Int.cast_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ => by simp

/-- Each occupied position may have a label from any alphabet. -/
theorem parity {α : Type} (n : ℕ) (L : Fin n → Fin n → Option α) :
    let A := Matrix.of (fun i j => (L i j).elim (0 : MvPolynomial α ℤ) X)
    ((∑ m ∈ A.det.support, (A.det.coeff m).natAbs : ℕ) : ZMod 2) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, (L i (σ i)).isSome)).card : ZMod 2) := by
  intro A
  let h : MvPolynomial α ℤ →+* ZMod 2 :=
    (Int.castRingHom (ZMod 2)).comp (eval (fun _ : α => (1 : ℤ)))
  rw [evalOnes]
  change h A.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply', map_sum, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro σ _
  have hsign : h (↑((Equiv.Perm.sign σ : ℤˣ) : ℤ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simp [hσ]
    · simp only [hσ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one]
      decide
  rw [map_mul, hsign, one_mul, map_prod]
  split
  next occ =>
    apply Finset.prod_eq_one
    intro i _
    have hi := occ i
    cases eq : L i (σ i) with
    | none => simp [eq] at hi
    | some l => simp [h, A, eq]
  next miss =>
    obtain ⟨i,hi⟩ := not_forall.mp miss
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases eq : L i (σ i) with
    | none => simp [A, eq]
    | some l => simp [eq] at hi

end LetterParity
