import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.NormNum

namespace IntegralBorder

variable {n : ℕ}
abbrev Rows (n : ℕ) := Fin (n+1)
abbrev Rect (n : ℕ) := Rows n → Fin n → ℤ
abbrev Square (n : ℕ) := Matrix (Rows n) (Rows n) ℤ

-- The square matrix A is obtained by adjoining the coordinate column e_d.
def border (M : Rect n) (d : Rows n) : Square n :=
  Matrix.of fun i => Fin.cons (if i = d then (1 : ℤ) else 0) (M i)

def minor (M : Rect n) (r : Rows n) : ℤ :=
  (-1 : ℤ) ^ (r : ℕ) * (Matrix.of fun i j => M (r.succAbove i) j).det

lemma recover (M : Rect n) (d : Rows n) (X : Square n) (h : border M d * X = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ r, minor M r = s * X 0 r := by
  let A := border M d
  have h' : A * X = 1 := h
  have unit : IsUnit A.det := by
    apply isUnit_of_dvd_one
    exact ⟨X.det, by rw [← Matrix.det_mul, h', Matrix.det_one]⟩
  refine ⟨A.det, Int.isUnit_iff.mp unit, ?_⟩
  intro r
  have adj : A.adjugate = A.det • X := by
    calc
      A.adjugate = A.adjugate * (A * X) := by rw [h', Matrix.mul_one]
      _ = A.det • X := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have sub : A.submatrix r.succAbove (0 : Rows n).succAbove =
      Matrix.of (fun i j => M (r.succAbove i) j) := by
    apply Matrix.ext
    intro i j
    simp [A, border]
  have entry := congrArg (fun Y : Square n => Y 0 r) adj
  simpa only [minor, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, Nat.add_zero,
    sub, Matrix.smul_apply, smul_eq_mul] using entry

end IntegralBorder

open IntegralBorder

set_option maxHeartbeats 3000000

private def incidence : Rect 15 := ![
  ![0,0,0,0,0,0,0,0,1,0,0,1,0,0,0],
  ![0,0,0,0,0,1,0,0,0,0,0,0,0,0,1],
  ![0,0,1,0,0,0,0,0,0,0,1,0,0,0,0],
  ![1,0,0,0,0,0,0,1,0,1,0,0,0,0,0],
  ![0,1,0,0,0,0,1,0,0,0,0,0,1,0,0],
  ![0,0,0,0,0,0,0,1,0,0,0,0,1,1,0],
  ![0,0,0,1,1,1,0,0,0,0,0,0,0,0,0],
  ![1,0,0,0,0,0,1,0,0,0,0,1,0,0,0],
  ![0,0,0,1,0,0,0,0,0,0,1,1,0,0,0],
  ![0,0,0,0,1,0,0,0,0,0,1,0,0,0,1],
  ![0,1,0,0,0,1,0,1,0,0,0,0,0,0,0],
  ![0,1,1,0,0,0,0,0,0,0,0,0,0,1,0],
  ![0,0,0,1,0,0,0,0,0,1,0,0,1,0,0],
  ![0,0,0,0,0,0,0,0,1,1,0,0,0,0,1],
  ![1,0,0,0,0,0,0,0,1,0,0,0,0,1,0],
  ![0,0,1,0,1,0,1,0,0,0,0,0,0,0,0]]

private def inverseEx : Square 15 := Matrix.of ![
  ![1,1,1,4,4,1,4,-2,1,-2,-5,1,-5,1,-2,-2],
  ![0,1,-2,-2,-3,-2,-5,0,0,2,4,-1,5,-3,3,3],
  ![0,0,-1,-1,-1,-1,-2,0,0,1,2,0,2,-1,1,1],
  ![0,1,-2,-3,-4,-2,-6,0,0,2,5,-1,6,-3,3,4],
  ![0,2,-3,-1,-2,-2,-5,-2,2,1,3,-1,4,-3,3,4],
  ![0,-1,0,-1,-1,0,0,1,-1,1,1,0,1,0,0,0],
  ![0,-1,3,2,3,2,6,1,-1,-2,-4,1,-5,3,-3,-4],
  ![0,0,2,4,5,2,6,-1,1,-3,-6,1,-7,3,-3,-3],
  ![0,1,-2,-1,-2,-1,-4,-1,1,1,3,-1,3,-2,2,3],
  ![0,0,-1,-2,-2,-1,-3,0,0,1,3,-1,3,-1,2,2],
  ![0,-2,4,4,5,3,9,1,-1,-3,-7,2,-8,5,-5,-6],
  ![0,-1,3,3,4,2,6,0,0,-2,-5,1,-6,3,-3,-4],
  ![0,-1,0,-2,-2,0,-1,2,-1,1,2,0,2,0,0,0],
  ![0,0,-1,-3,-3,-1,-4,1,-1,2,4,-1,5,-2,2,2],
  ![0,-1,3,4,5,3,8,0,0,-3,-7,2,-8,4,-4,-5],
  ![0,2,-3,-2,-3,-2,-6,-1,1,2,4,-1,5,-3,3,4]]

private def Q : Matrix (Fin 16) (Fin 15) ℚ :=
  Matrix.of fun i j => (incidence i j : ℚ)

private lemma minorUnit :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∀ r : Fin 16, (r : ℕ) < 3 →
      (-1 : ℚ) ^ (r : ℕ) * (Q.submatrix r.succAbove id).det = s := by
  have mul : border incidence 0 * inverseEx = 1 := by
    have e : ∀ ij : Fin 16 × Fin 16,
        (border incidence 0 * inverseEx) ij.1 ij.2 = (1 : Square 15) ij.1 ij.2 :=
      by decide +kernel
    exact Matrix.ext fun i j => e (i,j)
  obtain ⟨s, hs, hy⟩ := recover incidence 0 inverseEx mul
  have first : ∀ r : Fin 16, (r : ℕ) < 3 → inverseEx 0 r = 1 := by decide +kernel
  refine ⟨(s : ℚ), ?_, ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · intro r hr
    have h := hy r
    rw [first r hr, mul_one] at h
    have u := congrArg (Int.cast : ℤ → ℚ) h
    simp only [minor, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_det] at u
    exact u

theorem OG.S8c3fbd48acd269279ee236ad0c82e549 : ∃ B : Matrix (Fin 16) (Fin 15) ℚ, (∀ i j, B i j = 0 ∨ B i j = 1) ∧ (∀ j, ∑ i, B i j = 3) ∧ (∀ i : Fin 16, ∑ j, B i j = if (i : ℕ) < 3 then 2 else 3) ∧ (∀ i k, i ≠ k → ∑ j, B i j * B k j ≤ 1) ∧ (∀ r : Fin 16, (r : ℕ) < 3 → (-1 : ℚ) ^ (r : ℕ) * (B.submatrix r.succAbove id).det = 1) := by
  obtain ⟨s, hs, hy⟩ := minorUnit
  -- Choose the parity of the column order so all three signed minors are positive.
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin 15), (Equiv.Perm.sign p : ℤ) = (if s = 1 then 1 else -1) := by
    by_cases t : s = 1
    · exact ⟨1, by simp [t]⟩
    · exact ⟨Equiv.swap 0 1, by rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 15) ≠ 1)]; simp [t]⟩
  have h01 : ∀ ij : Fin 16 × Fin 15, Q ij.1 ij.2 = 0 ∨ Q ij.1 ij.2 = 1 := by decide +kernel
  have hc : ∀ j, ∑ i, Q i j = 3 := by decide +kernel
  have hr : ∀ i, ∑ j, Q i j = if i.val < 3 then 2 else 3 := by decide +kernel
  have hl : ∀ i k, i ≠ k → ∑ j, Q i j * Q k j ≤ 1 := by decide +kernel
  refine ⟨Q.submatrix id p, fun i j => h01 (i,p j), fun j => hc (p j), ?_, ?_, ?_⟩
  · intro i
    exact (Equiv.sum_comp p (fun j => Q i j)).trans (hr i)
  · intro i k hik
    exact (Equiv.sum_comp p (fun j => Q i j * Q k j)).trans_le (hl i k hik)
  · intro r hr'
    change (-1 : ℚ) ^ r.val * ((Q.submatrix r.succAbove id).submatrix id p).det = 1
    rw [Matrix.det_permute', mul_left_comm, hy r hr', hp]
    rcases hs with rfl | rfl <;> norm_num
