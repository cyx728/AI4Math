import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Composition
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ZPow
namespace BlockReduction
open Matrix
noncomputable section

abbrev Six := Fin 6
abbrev Block (d : ℕ) (K : Type*) := Matrix (Fin d) (Fin d) K

variable {K : Type*} [Field K] {d : ℕ}

abbrev flat := compRingEquiv Six (Fin d) K

lemma diag_apply (A : Six → Block d K) (v : Six × Fin d → K)
    (i : Six) (j : Fin d) :
    (flat (diagonal A)).mulVecLin v (i,j) = (A i).mulVecLin (fun l => v (i,l)) j := by
  change (comp _ _ _ _ _ (diagonal A)).mulVec v (i,j) = (A i).mulVec (fun l => v (i,l)) j
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, comp_apply]
  rw [Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq]
  · intro b _ h
    simp [diagonal_apply_ne _ (Ne.symm h)]
  · simp

theorem diagonal_rank (A : Six → Block d K) :
    (flat (diagonal A)).rank = ∑ i, (A i).rank := by
  let L := (flat (diagonal A)).mulVecLin
  let F (i : Six) := (A i).mulVecLin
  let E : LinearMap.range L →ₗ[K] ((i : Six) → LinearMap.range (F i)) := {
    toFun := fun u i => ⟨fun j => u.val (i,j), by
      obtain ⟨v,hv⟩ := u.property
      rw [← hv]
      exact ⟨fun j => v (i,j),funext fun j => (diag_apply A v i j).symm⟩⟩
    map_add' := by intro u v; rfl
    map_smul' := by intro c u; rfl }
  have hE : Function.Bijective E := by
    constructor
    · intro u v h
      apply Subtype.ext
      funext ij
      exact congrFun (congrArg Subtype.val (congrFun h ij.1)) ij.2
    · intro u
      have ex (i : Six) : ∃ v, F i v = (u i).val := (u i).property
      choose v hv using ex
      let z : Six × Fin d → K := fun ij => v ij.1 ij.2
      refine ⟨⟨L z, LinearMap.mem_range_self L z⟩,?_⟩
      funext i
      apply Subtype.ext
      funext j
      exact (diag_apply A z i j).trans (congrFun (hv i) j)
  exact (LinearEquiv.ofBijective E hE).finrank_eq.trans
    (Module.finrank_pi_fintype K)

def pencil {R : Type*} [Ring R] (X : R) := (X^2 - 1)^2

def reduced {R : Type*} [Ring R] (X : R) : Matrix Six Six R :=
  diagonal ![1,1,1,1,pencil X,0]

lemma reduced_rank (X : Block d K) :
    (flat (reduced X)).rank = 4*d + (pencil X).rank := by
  rw [reduced,diagonal_rank]
  simp [Six,Fin.sum_univ_succ,Matrix.rank_one,Matrix.rank_zero]
  omega

theorem byReduction (A : Matrix Six Six (Block d K)) (X : Block d K)
    (U V G H : Matrix Six Six (Block d K))
    (e : U * A * V = reduced X) (f : G * reduced X * H = A) :
    (flat A).rank = 4*d + (pencil X).rank := by
  rw [← reduced_rank]
  have sandwich (C D P Q : Matrix Six Six (Block d K)) (eq : P * C * Q = D) :
      (flat D).rank ≤ (flat C).rank := by
    rw [← eq, map_mul, map_mul]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact le_antisymm (sandwich _ _ G H f) (sandwich _ _ U V e)

/- Two polynomial identities are enough for rank equality. The proof works
   in a ring with no commutativity assumption on its elements. -/
namespace Second

section
variable {R : Type*} [Ring R]

def A (X : R) : Matrix Six Six R := Matrix.of ![
  ![1, 0, X, 1, 0, 0],
  ![X, 1, 0, X, 0, 0],
  ![0, 0, X, 0, 1, 1],
  ![0, 0, 1, X, 0, X],
  ![1, X, 0, 0, 1, 0],
  ![0, 1, 0, 0, X, X]]

def U (X : R) : Matrix Six Six R := Matrix.of ![
  ![-X, 1, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0],
  ![X^2, -X, 0, 0, 1, 0],
  ![-X^2, X, 1, 0, -1, 0],
  ![X^3 - X, -X^2, -X, 1, X, 0],
  ![X, -1, -X, 0, 0, 1]]

def V (X : R) : Matrix Six Six R := Matrix.of ![
  ![0, 0, 0, 0, 0, 1],
  ![1, 0, 0, 0, X^2, 0],
  ![0, 0, 0, 0, 1, 0],
  ![0, 1, 0, 0, -X, -1],
  ![0, 0, 1, 0, -X^3, -1],
  ![0, 0, 0, 1, X^3 - X, 1]]

def G (X : R) : Matrix Six Six R := Matrix.of ![
  ![0, 1, 0, 0, 0, 0],
  ![1, X, 0, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0],
  ![0, X, 0, X, 1, 0],
  ![X, 0, 1, 0, 0, 0],
  ![1, 0, X, X, 0, 1]]

def H (X : R) : Matrix Six Six R := Matrix.of ![
  ![0, 1, -X^2, 0, 0, 0],
  ![1, 0, X, 1, 0, 0],
  ![1, 0, X^3, 0, 1, 0],
  ![-1, 0, -X^3 + X, 0, 0, 1],
  ![0, 0, 1, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 4000000 in
lemma forward (X : R) : U X * A X * V X = reduced X := by
  ext i j
  simp only [Matrix.mul_apply, reduced, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Six, Fin.sum_univ_succ, U, A, V, pencil]
  all_goals noncomm_ring

set_option maxHeartbeats 4000000 in
lemma backward (X : R) : G X * reduced X * H X = A X := by
  ext i j
  simp only [Matrix.mul_apply, reduced, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Six, Fin.sum_univ_succ, G, H, A, pencil]
  all_goals noncomm_ring

end

theorem rank_formula (X : Block d K) :
    (flat (A X)).rank = 4*d + ((X^2 - 1)^2).rank :=
  byReduction (A X) X (U X) (V X) (G X) (H X) (forward X) (backward X)

end Second

end
end BlockReduction

open BlockReduction

set_option maxHeartbeats 2200000 in
theorem OG.S004bccf2ed0099082f59910fdf247d3e : ∀ (supp : Fin 6 → Fin 6 → Bool) (J : Matrix (Fin 2) (Fin 2) ℂ) (M : (Fin 6 → Fin 6 → ℤ) → Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℂ) (e : Fin 6 → Fin 6 → ℤ), supp = (fun i j => ![![true,false,true,true,false,false], ![true,true,false,true,false,false], ![false,false,true,false,true,true], ![false,false,true,true,false,true], ![true,true,false,false,true,false], ![false,true,false,false,true,true]] i j) → J = Matrix.of (fun a b => if a = b then (-1 : ℂ) else if a = 0 ∧ b = 1 then 1 else 0) → M = (fun f => Matrix.of (fun p q => if supp p.1 q.1 then (J ^ (f p.1 q.1)) p.2 q.2 else 0)) → e = (fun i j => ![![0,0,1,0,0,0], ![1,0,0,1,0,0], ![0,0,1,0,0,0], ![0,0,0,1,0,1], ![0,1,0,0,0,0], ![0,0,0,0,1,1]] i j) → (M e).rank = 8 := by
  intro supp J M e hs hj hm he
  have hA : M e = flat (Second.A J) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases k <;>
      simp [hm, he, hs, flat, Second.A]
  have hJ : (J^2 - 1)^2 = 0 := by
    rw [hj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sq, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  rw [hA,Second.rank_formula,hJ,Matrix.rank_zero]
