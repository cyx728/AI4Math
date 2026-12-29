import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases

theorem OG.Scc1fa6121ca22f9f2001c5d13af68ba9 : ¬ (∀ H : Matrix (Fin 6) (Fin 6) ℚ, H.IsSymm → H.rank = 3 → H.mulVec (fun _ => 1) = 0 → (Finset.univ.filter (fun i => H i i = 0 ∧ H.mulVec (Pi.single i 1) ≠ 0)).card ≤ 4) := by
  intro h
  let H : Matrix (Fin 6) (Fin 6) ℚ :=
    !![ 0, 1, 1, 0,-1,-1;
        1, 0, 1,-1, 0,-1;
        1, 1, 0,-1,-1, 0;
        0,-1,-1, 0, 1, 1;
       -1, 0,-1, 1, 0, 1;
       -1,-1, 0, 1, 1, 0]
  have hs : H.IsSymm := by
    change H.transpose = H
    decide +kernel
  have hr : H.rank = 3 := by
    apply le_antisymm
    · let B : Matrix (Fin 6) (Fin 3) ℚ :=
        !![1,0,0;0,1,0;0,0,1;-1,0,0;0,-1,0;0,0,-1]
      let C : Matrix (Fin 3) (Fin 6) ℚ :=
        !![0,1,1,0,-1,-1;1,0,1,-1,0,-1;1,1,0,-1,-1,0]
      have he : H = B*C := by decide +kernel
      rw [he]
      exact (Matrix.rank_mul_le_left B C).trans B.rank_le_width
    · let i : Fin 3 → Fin 6 := ![0,1,2]
      have hd : (H.submatrix i i).det ≠ 0 := by
        rw [Matrix.det_fin_three]
        decide +kernel
      have hi := Matrix.rank_submatrix_le H i i
      rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hi
      exact hi
  have hv : H.mulVec (fun _ => 1) = 0 := by decide +kernel
  have count := h H hs hr hv
  have cols (i : Fin 6) : H i i = 0 ∧ H.mulVec (Pi.single i 1) ≠ 0 := by
    fin_cases i <;> decide +kernel
  have hall : (Finset.univ.filter (fun i => H i i = 0 ∧
      H.mulVec (Pi.single i 1) ≠ 0)) = Finset.univ := by
    ext i
    rw [Finset.mem_filter]
    exact and_iff_left (cols i)
  rw [hall, Finset.card_univ, Fintype.card_fin] at count
  exact (by decide : ¬ (6 : ℕ) ≤ 4) count
