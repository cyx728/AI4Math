import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Group.Int.Units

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

def Cross (M : Rect n) (S : Finset (Rows n)) : Prop :=
  ∃ c, ∃ r ∈ S, ∃ r' ∉ S, M r c = 1 ∧ M r' c = 1

-- A nonempty component missing d gives a nonzero row indicator killed modulo three.
lemma cut (M : Rect n) (d : Rows n) (X : Square n)
    (h : border M d * X = 1)
    (hb : ∀ r c, M r c = 0 ∨ M r c = 1)
    (hc : ∀ c, ∑ i, M i c = 3)
    (S : Finset (Rows n)) (hne : S.Nonempty) (hd : d ∉ S) : Cross M S := by
  by_contra no
  have col (c : Fin n) : (3 : ℤ) ∣ ∑ i ∈ S, M i c := by
    by_cases hit : ∃ i ∈ S, M i c = 1
    · obtain ⟨i, hi, h1⟩ := hit
      have eq : ∑ r ∈ S, M r c = ∑ r, M r c := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr
        exact (hb r c).resolve_right (fun e => no ⟨c, i, hi, r, hr, h1, e⟩)
      rw [eq, hc]
    · have z : ∑ i ∈ S, M i c = 0 :=
        Finset.sum_eq_zero fun i hi =>
          (hb i c).resolve_right (fun e => hit ⟨i, hi, e⟩)
      rw [z]
      exact dvd_zero _
  have every (c : Rows n) : (3 : ℤ) ∣ ∑ i ∈ S, border M d i c := by
    cases c using Fin.cases with
    | zero => simp [border, hd]
    | succ c => simpa [border] using col c
  obtain ⟨r, hr⟩ := hne
  have absurdSum : (3 : ℤ) ∣ ∑ i ∈ S, (border M d * X) i r := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.dvd_sum
    intro j _
    rw [← Finset.sum_mul]
    exact dvd_mul_of_dvd_left (every j) _
  rw [h] at absurdSum
  simp [Matrix.one_apply, hr] at absurdSum

lemma connected (M : Rect n) (d : Rows n) (X : Square n)
    (h : border M d * X = 1)
    (hb : ∀ r c, M r c = 0 ∨ M r c = 1)
    (hc : ∀ c, ∑ i, M i c = 3)
    (S : Finset (Rows n)) (hne : S.Nonempty) (hall : S ≠ Finset.univ) : Cross M S := by
  by_cases hd : d ∈ S
  · have ne : Sᶜ.Nonempty := by
      by_contra hn
      apply hall
      exact Finset.eq_univ_of_forall fun r => by
        by_contra nr
        exact hn ⟨r, Finset.mem_compl.mpr nr⟩
    obtain ⟨c, i, hi, j, hj, h1, h2⟩ :=
      cut M d X h hb hc Sᶜ ne (by simpa using hd)
    exact ⟨c, j, by simpa using hj, i, Finset.mem_compl.mp hi, h2, h1⟩
  · exact cut M d X h hb hc S hne hd

end IntegralBorder

open IntegralBorder

set_option maxHeartbeats 2000000

private def matrixEx : Rect 11 := ![
  ![0,0,1,0,0,1,0,0,0,0,0],
  ![0,0,1,0,0,0,0,0,0,1,0],
  ![1,0,0,0,0,0,0,0,1,0,0],
  ![0,1,1,0,1,0,0,0,0,0,0],
  ![0,1,0,1,0,0,0,0,0,1,0],
  ![1,0,0,0,1,0,0,1,0,0,0],
  ![1,0,0,0,0,1,1,0,0,0,0],
  ![0,0,0,0,0,0,1,1,0,0,1],
  ![0,0,0,1,0,0,0,1,1,0,0],
  ![0,0,0,0,0,0,0,0,1,1,1],
  ![0,0,0,1,1,0,1,0,0,0,0],
  ![0,1,0,0,0,1,0,0,0,0,1]]

private def inverseEx : Square 11 := Matrix.of ![
  ![10,-11,1,1,7,1,-2,4,-5,4,-2,-8],
  ![-13,15,0,-2,-9,-1,2,-5,6,-6,3,11],
  ![2,-3,0,1,2,0,0,1,-1,1,-1,-2],
  ![-8,10,0,-1,-6,-1,1,-3,4,-4,2,7],
  ![-10,12,0,-2,-7,-1,1,-4,5,-5,3,9],
  ![6,-7,0,1,4,1,-1,2,-3,3,-1,-5],
  ![9,-10,0,1,6,1,-1,3,-4,4,-2,-7],
  ![4,-5,0,1,3,0,0,2,-2,2,-1,-4],
  ![7,-8,0,1,5,1,-1,3,-3,3,-2,-6],
  ![3,-4,0,1,2,0,0,1,-1,2,-1,-3],
  ![8,-9,0,1,6,1,-1,3,-4,4,-2,-7],
  ![-11,13,0,-2,-8,-1,1,-4,5,-5,3,10]]

theorem OG.S1a36ea85c58d5ce7b5a29f17adf0d64b : ∃ (n : ℕ) (M : Fin (n + 1) → Fin n → ℤ), n ≤ 53 ∧ let y := fun r : Fin (n + 1) => (-1 : ℤ) ^ (r : ℕ) * (Matrix.of fun i j => M (r.succAbove i) j).det; (∀ r c, M r c = 0 ∨ M r c = 1) ∧ (∀ c, ∑ r, M r c = 3) ∧ (∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ Finset.univ → ∃ c, ∃ r ∈ S, ∃ r' ∉ S, M r c = 1 ∧ M r' c = 1) ∧ ∃ a b d : Fin (n + 1), a < b ∧ b < d ∧ (∀ r, ∑ c, M r c = if r = a ∨ r = b ∨ r = d then 2 else 3) ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ y a = s * 10 ∧ y b = s * (-1 - 10) ∧ y d = s := by
  have mul : border matrixEx 2 * inverseEx = 1 := by
    have entries : ∀ ij : Rows 11 × Rows 11,
        (border matrixEx 2 * inverseEx) ij.1 ij.2 =
        (1 : Square 11) ij.1 ij.2 := by decide +kernel
    exact Matrix.ext fun i j => entries (i,j)
  have binary : ∀ ij : Rows 11 × Fin 11,
      matrixEx ij.1 ij.2 = 0 ∨ matrixEx ij.1 ij.2 = 1 := by decide +kernel
  have hb (i j) : matrixEx i j = 0 ∨ matrixEx i j = 1 := binary (i,j)
  have hc : ∀ c, ∑ r, matrixEx r c = 3 := by decide +kernel
  obtain ⟨s, hs, hy⟩ := recover matrixEx 2 inverseEx mul
  refine ⟨11, matrixEx, by decide, hb, hc, connected matrixEx 2 inverseEx mul hb hc,
    0, 1, 2, by decide, by decide, ?_, s, hs, ?_, ?_, ?_⟩
  · decide +kernel
  · exact hy 0
  · exact hy 1
  · have hd : minor matrixEx 2 = s * 1 := hy 2
    rw [mul_one] at hd
    exact hd
