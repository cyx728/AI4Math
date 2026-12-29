import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

open Matrix
open Sum

set_option maxHeartbeats 1500000

-- Two crossed unit entries contribute the negative product of two cofactors.
private lemma crossed {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (B : Matrix n n ℤ) (i j : m) (r c : n) :
    ((fromBlocks A 0 (Matrix.of fun x y => if x = r ∧ y = j then (1 : ℤ) else 0) B).updateRow
        (inl i) (Pi.single (inr c) 1)).det =
    -(A.adjugate j i * B.adjugate c r) := by
  let C : Matrix n m ℤ := Matrix.of fun x y => if x = r ∧ y = j then 1 else 0
  let H := (fromBlocks A 0 C B).updateRow (inl i) (Pi.single (inr c) 1)
  let b : m ⊕ n → ℤ := Sum.elim (fun _ => 0) (B r)
  let U : Matrix m n ℤ := Matrix.of fun x y => if x = i ∧ y = c then 1 else 0
  let T := fromBlocks (A.updateRow i (Pi.single j 1)) (0 : Matrix m n ℤ)
    (0 : Matrix n m ℤ) (B.updateRow r (Pi.single c 1))
  have row : H (inr r) = b + Pi.single (inl j) 1 := by
    funext y
    cases y <;> simp [H, b, C, updateRow_apply, Pi.single_apply]
  have clear : H.updateRow (inr r) b =
      fromBlocks (A.updateRow i 0) U 0 B := by
    apply Matrix.ext
    rintro (x | x) (y | y)
    · by_cases h : x = i <;> simp [H, updateRow_apply, h]
    · by_cases h : x = i <;> simp [H, U, updateRow_apply, Pi.single_apply, h]
    · by_cases h : x = r <;> simp [H, b, C, updateRow_apply, h]
    · by_cases h : x = r <;> simp [H, b, updateRow_apply, h]
  have cross : H.updateRow (inr r) (Pi.single (inl j) 1) =
      T.submatrix (Equiv.swap (inl i) (inr r)) id := by
    apply Matrix.ext
    rintro (x | x) (y | y)
    · by_cases h : x = i <;>
        simp [H, T, Equiv.swap_apply_def, updateRow_apply, h]
    · by_cases h : x = i <;>
        simp [H, T, Equiv.swap_apply_def, updateRow_apply, Pi.single_apply, h]
    · by_cases h : x = r <;>
        simp [H, T, C, Equiv.swap_apply_def, updateRow_apply, Pi.single_apply, h]
    · by_cases h : x = r <;>
        simp [H, T, Equiv.swap_apply_def, updateRow_apply, h]
  have hz : (A.updateRow i 0).det = 0 :=
    det_eq_zero_of_row_eq_zero i (by simp)
  have diff : (inl i : m ⊕ n) ≠ inr r := by simp
  change H.det = _
  calc
    H.det = (H.updateRow (inr r) (b + Pi.single (inl j) 1)).det := by
      rw [← row, updateRow_eq_self]
    _ = _ := by
      rw [det_updateRow_add, clear, cross, det_fromBlocks_zero₂₁, hz,
        zero_mul, zero_add, det_permute, Equiv.Perm.sign_swap diff]
      simp [T, adjugate_apply]

theorem OG.Sd492da75fcaac73d0a0774563e3ca706 : ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m m ℤ) (B : Matrix n n ℤ) (i j : m) (r c : n), B.adjugate c r = -B.det → (Matrix.fromBlocks (Matrix.of fun x y => if x = i ∧ y = j then 0 else A x y) (Matrix.of fun x y => if x = i ∧ y = c then A i j else 0) (Matrix.of fun x y => if x = r ∧ y = j then 1 else 0) B).det = B.det * A.det := by
  intro m n _ _ _ _ A B i j r c hb
  let A' := A.updateRow i (A i + (-A i j) • Pi.single j 1)
  let C : Matrix n m ℤ := Matrix.of fun x y => if x = r ∧ y = j then 1 else 0
  let G := fromBlocks A' (0 : Matrix m n ℤ) C B
  have eq :
      fromBlocks (Matrix.of fun x y => if x = i ∧ y = j then 0 else A x y)
        (Matrix.of fun x y => if x = i ∧ y = c then A i j else 0) C B =
        G.updateRow (inl i) (G (inl i) + A i j • Pi.single (inr c) 1) := by
    apply Matrix.ext
    rintro (x | x) (y | y)
    · by_cases h : x = i <;> by_cases k : y = j <;>
        simp [G, A', updateRow_apply, h, k]
    · by_cases h : x = i <;> by_cases k : y = c <;>
        simp [G, updateRow_apply, h, k]
    · simp [G, updateRow_apply]
    · simp [G, updateRow_apply]
  have ha : A'.adjugate j i = A.adjugate j i := by
    simp [A', adjugate_apply]
  have hz : A'.det = A.det + (-A i j) * A.adjugate j i := by
    unfold A'
    rw [det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
      adjugate_apply]
  rw [eq, det_updateRow_add, updateRow_eq_self, det_updateRow_smul]
  unfold G C
  rw [det_fromBlocks_zero₁₂, crossed, hb, ha, hz]
  ring
