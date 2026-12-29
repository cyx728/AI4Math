import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic

private lemma lowRankCast :
    ∀ S : Matrix (Fin 6) (Fin 6) ℤ, (S.map (Int.cast : ℤ → ℂ)).rank ≤ 4 → S.det = 0 := by
  intro S hs
  by_contra h
  have hc : (S.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast h
  have hr := Matrix.rank_of_det_ne_zero hc
  rw [hr, Fintype.card_fin] at hs
  exact (by decide : ¬ (6 : ℕ) ≤ 4) hs

theorem OG.S3a2fd836125756d1ae331dfd4b4909ff : ∀ (S : Matrix (Fin 6) (Fin 6) ℤ) (b c : Fin 6 → Fin 3),
  (∀ j, b j = b 0) → (∀ j, c j = c 0) →
  (∀ i j, S i j = 1 ∨ S i j = -1) →
  (∀ z : ℂ, z ^ 3 = 1 → ∀ t : ℂ, (t = -1 ∨ t = 2) →
    (Matrix.of fun i j : Fin 6 => (if S i j = 1 then (1 : ℂ) else t) *
      (if i.val = 3 ∨ i.val = 4 then z ^ (b j).val
       else if i.val = 5 then z ^ (c j).val else 1)).rank ≤ 4) →
  (Matrix.of fun i j : Fin 6 => S i j *
      (if i.val = 3 ∨ i.val = 4 then (if (b j).val = 0 then (1 : ℤ) else -1)
       else if i.val = 5 then (if (c j).val = 0 then (1 : ℤ) else -1) else 1)).det = 0 := by
  intro S b c hb hc hS h
  have hr := h 1 (by simp) (-1) (Or.inl rfl)
  have map : (Matrix.of fun i j : Fin 6 => if S i j = 1 then (1 : ℂ) else -1)
      = S.map (Int.cast : ℤ → ℂ) := by
    apply Matrix.ext
    intro i j
    rcases hS i j with s | s <;> simp [s]
  simp only [one_pow, ite_self, mul_one] at hr
  rw [map] at hr
  have hz := lowRankCast S hr
  let d (i : Fin 6) : ℤ :=
    if i.val = 3 ∨ i.val = 4 then (if (b 0).val = 0 then 1 else -1)
    else if i.val = 5 then (if (c 0).val = 0 then 1 else -1) else 1
  refine Eq.trans (congrArg Matrix.det (a₂ := Matrix.of fun i j => d i * S i j) ?_) ?_
  · apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, hb j, hc j, d, mul_comm]
  · rw [Matrix.det_mul_column, hz, mul_zero]
