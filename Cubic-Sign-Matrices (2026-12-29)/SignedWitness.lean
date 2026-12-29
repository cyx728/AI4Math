import Mathlib.LinearAlgebra.Matrix.Rank

-- An integral right inverse up to a scalar avoids expanding the determinant.
private lemma twiceIdentity (A B : Matrix (Fin 6) (Fin 6) ℤ)
    (h : ∀ ij : Fin 6 × Fin 6,
      (A * B) ij.1 ij.2 = (Matrix.diagonal (fun _ : Fin 6 => (2 : ℤ))) ij.1 ij.2) :
    A.det ≠ 0 := by
  have hx : A * B = Matrix.diagonal (fun _ : Fin 6 => (2 : ℤ)) :=
    Matrix.ext fun i j => h (i,j)
  have hd := congrArg Matrix.det hx
  intro hz
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_diagonal] at hd
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => (by decide : (2 : ℤ) ≠ 0))) hd.symm

theorem OG.S8705352b635ac7715a2cb1c22a42223e : let S : Matrix (Fin 6) (Fin 6) ℤ := !![-1, 1, 1, 1, 1, 1; 1, -1, 1, 1, 1, 1; 1, 1, -1, 1, 1, 1; -1, -1, -1, -1, -1, -1; 1, 1, 1, -1, -1, -1; -1, -1, -1, -1, -1, -1]
let b : Fin 6 → Fin 3 := ![2, 1, 0, 2, 1, 0]
let c : Fin 6 → Fin 3 := ![2, 1, 0, 0, 2, 1]
(Matrix.of fun i j : Fin 6 => S i j *
    (if i.val = 3 ∨ i.val = 4 then (if (b j).val = 0 then (1 : ℤ) else -1)
     else if i.val = 5 then (if (c j).val = 0 then (1 : ℤ) else -1) else 1)).det ≠ 0 := by
  refine twiceIdentity _
    !![0,1,-1,1,-1,0;
       1,0,-1,1,-1,0;
       1,1,-2,1,-1,0;
       0,0,1,0,0,-1;
       0,0,0,0,1,1;
       0,0,1,-1,0,0] ?_
  decide +kernel
