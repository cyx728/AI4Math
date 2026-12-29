import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000

private lemma fourColumns (M : Matrix (Fin 6) (Fin 6) ℂ)
    (L : Matrix (Fin 6) (Fin 4) ℂ) (R : Matrix (Fin 4) (Fin 6) ℂ)
    (h : M = L * R) : M.rank ≤ 4 := by
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (by
    simpa using Matrix.rank_le_card_width L)

theorem OG.S03d04e1e387ba4ac836990de5574a721 : let S : Matrix (Fin 6) (Fin 6) ℤ := !![-1, 1, 1, 1, 1, 1; 1, -1, 1, 1, 1, 1; 1, 1, -1, 1, 1, 1; -1, -1, -1, -1, -1, -1; 1, 1, 1, -1, -1, -1; -1, -1, -1, -1, -1, -1]
let b : Fin 6 → Fin 3 := ![2, 1, 0, 2, 1, 0]
let c : Fin 6 → Fin 3 := ![2, 1, 0, 0, 2, 1]
∀ z : ℂ, z ^ 3 = 1 → ∀ t : ℂ, (t = -1 ∨ t = 2) →
  (Matrix.of fun i j : Fin 6 => (if S i j = 1 then (1 : ℂ) else t) *
    (if i.val = 3 ∨ i.val = 4 then z ^ (b j).val
     else if i.val = 5 then z ^ (c j).val else 1)).rank ≤ 4 := by
  dsimp only
  intro z hz t ht
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k * (t + 2) = 1 := by
    rcases ht with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨1/4, by norm_num⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = k * (z^2 + z + 1) := ⟨_, rfl⟩
  have h1 : q * z = k * (z^2 + z + 1) := by
    rw [hq]
    linear_combination k * hz
  have h2 : q * z^2 = k * (z^2 + z + 1) := by
    rw [hq]
    linear_combination (k*(z+1)) * hz
  -- The first three coordinates are copied. The last three share one new direction.
  refine fourColumns _
    !![t, 1, 1, 0;
       1, t, 1, 0;
       1, 1, t, 0;
       t*z^2, t*z, t, t*(1-q);
       z^2, z, 1, t-q;
       t*z^2, t*z, t, t*(z-q)]
    !![1,0,0,k,k,k;
       0,1,0,k,k,k;
       0,0,1,k,k,k;
       0,0,0,z^2,z,1] ?_
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals first
    | linear_combination -hk
    | linear_combination t * h2 - t * hz
    | linear_combination t * h2
    | linear_combination t * h1
    | linear_combination t * hq
    | linear_combination h2
    | linear_combination h1
    | linear_combination hq
