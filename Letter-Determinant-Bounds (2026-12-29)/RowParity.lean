import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.NormNum

theorem OG.S5c56bbd3a306e35fcd269f912c9fefa3 : ∀ (p n : ℕ) (M : Matrix (Fin n) (Fin n) (Option (Fin 6))) (odd : Fin n → Bool) (m R G : MvPolynomial (Fin 6) ℤ), p.Prime → (∀ i j l, M i j = some l → decide (3 ≤ l.val) = odd i) → (M.map (fun o => Option.elim o (0 : MvPolynomial (Fin 6) ℤ) MvPolynomial.X)).det = m * (R + (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5) * G) → MvPolynomial.eval (fun _ : Fin 6 => (1 : ℤ)) m = 1 → MvPolynomial.eval (fun _ : Fin 6 => (1 : ℤ)) R = 3 * (p : ℤ) → ¬ IsUnit (((MvPolynomial.eval (fun l : Fin 6 => if l.val < 3 then (1 : ℤ) else -1) (M.map (fun o => Option.elim o (0 : MvPolynomial (Fin 6) ℤ) MvPolynomial.X)).det : ℤ) : ZMod p)) := by
  intro p n M odd m R G hp hrow hdet hm hR
  let _ : Fact p.Prime := ⟨hp⟩
  let A := M.map (fun o => Option.elim o (0 : MvPolynomial (Fin 6) ℤ) MvPolynomial.X)
  let s : Fin 6 → ℤ := fun l => if l.val < 3 then 1 else -1
  let one : Fin 6 → ℤ := fun _ => 1
  let d : Fin n → ℤ := fun i => if odd i then -1 else 1
  have hval : MvPolynomial.eval one A.det = 3 * (p : ℤ) := by
    change MvPolynomial.eval one m = 1 at hm
    change MvPolynomial.eval one R = 3 * (p : ℤ) at hR
    change A.det = _ at hdet
    rw [hdet, map_mul, hm, one_mul, map_add, hR, map_mul, map_sub]
    simp [one]
  have same (i j : Fin n) : MvPolynomial.eval s (A i j) =
      d i * MvPolynomial.eval one (A i j) := by
    simp only [A, Matrix.map_apply]
    cases eq : M i j with
    | none => simp
    | some l =>
      have h := hrow i j l eq
      by_cases hl : l.val < 3
      · have he : odd i = false := by simpa [not_le.mpr hl] using h.symm
        simp [s, d, one, hl, he]
      · have he : odd i = true := by simpa [le_of_not_gt hl] using h.symm
        simp [s, d, one, hl, he]
  have mat : (MvPolynomial.eval s).mapMatrix A =
      Matrix.diagonal d * (MvPolynomial.eval one).mapMatrix A := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact same i j
  have hs : MvPolynomial.eval s A.det = (Matrix.diagonal d).det * (3 * (p : ℤ)) := by
    rw [RingHom.map_det, mat, Matrix.det_mul, ← RingHom.map_det, hval]
  change ¬ IsUnit ((MvPolynomial.eval s A.det : ℤ) : ZMod p)
  rw [hs]
  simp
