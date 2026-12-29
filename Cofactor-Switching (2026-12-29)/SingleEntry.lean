import Mathlib.LinearAlgebra.Matrix.Adjugate

theorem OG.Se6be85a2377d7bdeef18e6b051bc9fad : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (Fin 7)) (i j : Fin n) (k : Fin 7) (s : Fin 6 → ℤ), M i j = 0 →
  ((Matrix.of fun a b => if a = i ∧ b = j then k else M a b).map fun k => if h : k = 0 then (0 : ℤ) else s (k.pred h)).det
    = (M.map fun k => if h : k = 0 then (0 : ℤ) else s (k.pred h)).det
      + (if h : k = 0 then (0 : ℤ) else s (k.pred h)) * (M.map fun k => if h : k = 0 then (0 : ℤ) else s (k.pred h)).adjugate j i := by
  intro n M i j k s hij
  let v (a : Fin 7) : ℤ := if h : a = 0 then 0 else s (a.pred h)
  let A := M.map v
  have E : (Matrix.of fun a b => if a = i ∧ b = j then k else M a b).map v =
      A.updateRow i (A i + v k • Pi.single j 1) := by
    apply Matrix.ext
    intro a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        simp only [Matrix.map_apply, Matrix.of_apply, and_self, ite_true,
          Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]
        simp [A, hij, v]
      · simp [A, hb]
    · simp [A, ha, Matrix.updateRow_apply]
  change ((Matrix.of fun a b => if a = i ∧ b = j then k else M a b).map v).det =
    A.det + v k * A.adjugate j i
  rw [E, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    Matrix.adjugate_apply]
