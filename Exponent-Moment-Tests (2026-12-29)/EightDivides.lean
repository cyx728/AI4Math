import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

theorem OG.Sf17206981991f86ba365750d6e70332b : ∀ H : MvPolynomial (Fin 3) ℤ,
  H ∈ (Ideal.span {MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1, MvPolynomial.X 2 - 1} : Ideal (MvPolynomial (Fin 3) ℤ)) ^ 3 →
  (8 : ℤ) ∣ MvPolynomial.eval (![1, 1, -1] : Fin 3 → ℤ) H := by
  intro H h
  let f := MvPolynomial.eval (![1, 1, -1] : Fin 3 → ℤ)
  let I : Ideal (MvPolynomial (Fin 3) ℤ) :=
    Ideal.span {MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1, MvPolynomial.X 2 - 1}
  let J : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hle : Ideal.map f I ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;>
      norm_num [Ideal.mem_comap, f, J, Ideal.mem_span_singleton]
  have he : f H ∈ Ideal.map f (I ^ 3) := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow] at he
  have hp : Ideal.map f I ^ 3 ≤ J ^ 3 := pow_le_pow_left' hle 3
  have hm := hp he
  change f H ∈ (Ideal.span {(2 : ℤ)} : Ideal ℤ) ^ 3 at hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  exact hm
