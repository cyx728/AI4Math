import Mathlib.Tactic.Linarith

theorem OG.S0a360efce0ade0bcab28521344edb470 : ∀ x y : ℚ, x * x - x * y + y * y = 0 → x = 0 ∧ y = 0 := by
  intro x y h
  have hy : y = 0 := by
    by_contra hne
    nlinarith [sq_nonneg (2*x-y), sq_pos_of_ne_zero hne]
  subst y
  simp only [mul_zero, sub_zero, add_zero, mul_eq_zero, or_self] at h
  exact ⟨h, rfl⟩
