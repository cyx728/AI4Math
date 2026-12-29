import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace BorderWitness

set_option maxHeartbeats 1200000

noncomputable def E (p : ℤ[X]) : ℤ[X] := X * derivative p

lemma Eadd (p q : ℤ[X]) : E (p + q) = E p + E q := by
  simp only [E, derivative_add, mul_add]

lemma Esub (p q : ℤ[X]) : E (p - q) = E p - E q := by
  simp only [E, derivative_sub, mul_sub]

lemma EmulC (z : ℤ) (p : ℤ[X]) : E (C z * p) = C z * E p := by
  simp only [E, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

lemma EX (n : ℕ) : E (X ^ n) = C (n : ℤ) * X ^ n := by
  cases n with
  | zero => simp [E]
  | succ k =>
    rw [E, derivative_X_pow, Nat.add_sub_cancel, pow_succ]
    ring

lemma vanish (p : ℤ[X]) (h : (X + 1) ^ 3 ∣ p) :
    eval (-1) p = 0 ∧ eval (-1) (E p) = 0 ∧ eval (-1) (E (E p)) = 0 := by
  obtain ⟨q, rfl⟩ := h
  norm_num [E, derivative_mul, derivative_add, pow_succ, eval_add, eval_mul]

lemma pairEq (a b c d : ℕ)
    (hs : (a : ℤ) + b = (c : ℤ) + d)
    (ht : (a : ℤ) * a + (b : ℤ) * b = (c : ℤ) * c + (d : ℤ) * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hx : 2 * (((a : ℤ) - c) * ((a : ℤ) - d)) = 0 := by
    linear_combination ((a : ℤ) - b - c - d) * hs + ht
  have hz : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by omega
  rcases mul_eq_zero.mp hz with h | h <;> omega

lemma signCases (k : ℕ) : (-1 : ℤ)^k = 1 ∨ (-1 : ℤ)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> simp [h]

lemma four (a b c d : ℕ)
    (h : (X + 1) ^ 3 ∣ (X ^ a + X ^ b - (X ^ c + X ^ d) : ℤ[X])) :
    (X ^ a + X ^ b - (X ^ c + X ^ d) : ℤ[X]) = 0 := by
  obtain ⟨h0,h1,h2⟩ := vanish _ h
  simp only [Esub, Eadd, EX, EmulC, eval_sub, eval_add, eval_mul, eval_C,
    eval_pow, eval_X] at h0 h1 h2
  suffices hh : (a = c ∧ b = d) ∨ (a = d ∧ b = c) by
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [add_comm]
  rcases signCases a with ha|ha <;> rcases signCases b with hb|hb <;>
    rcases signCases c with hc|hc <;> rcases signCases d with hd|hd <;>
    norm_num [ha,hb,hc,hd] at h0 <;> norm_num [ha,hb,hc,hd] at h1 h2
  · exact pairEq a b c d (by linarith) (by linarith)
  · rcases pairEq a d b c (by linarith) (by linarith) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · rcases pairEq a c b d (by linarith) (by linarith) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · rcases pairEq a c b d (by linarith) (by linarith) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · rcases pairEq a d b c (by linarith) (by linarith) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · exact pairEq a b c d (by linarith) (by linarith)

abbrev Exps := Fin 6 → Fin 6 → ℕ

def support (i j : Fin 6) : Bool :=
  ![![true,false,true,true,false,false], ![true,true,false,true,false,false],
    ![false,false,true,false,true,true], ![false,false,true,true,false,true],
    ![true,true,false,false,true,false], ![false,true,false,false,true,true]] i j

noncomputable def mat (e : Exps) : Matrix (Fin 6) (Fin 6) ℤ[X] :=
  Matrix.of fun i j => if support i j then X ^ (e i j) else 0

noncomputable def minor5 (e : Exps) (k l : Fin 6) : ℤ[X] :=
  ((mat e).submatrix ![0,1,3,5,k] ![2,1,5,4,l]).det

lemma expand20 (e : Exps) :
    minor5 e 2 0 =
    X ^ (e 0 2 + e 1 0 + e 3 5 + e 5 1 + e 2 4) +
    X ^ (e 0 0 + e 1 1 + e 3 2 + e 5 4 + e 2 5) -
    (X ^ (e 0 0 + e 1 1 + e 3 2 + e 5 5 + e 2 4) +
     X ^ (e 0 0 + e 1 1 + e 3 5 + e 5 4 + e 2 2)) := by
  unfold minor5
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [mat, support, Fin.succAbove, pow_add]
  ring

lemma expand40 (e : Exps) :
    minor5 e 4 0 =
    X ^ (e 0 2 + e 1 1 + e 3 5 + e 5 4 + e 4 0) +
    X ^ (e 0 2 + e 1 0 + e 3 5 + e 5 1 + e 4 4) -
    (X ^ (e 0 2 + e 1 0 + e 3 5 + e 5 4 + e 4 1) +
     X ^ (e 0 0 + e 1 1 + e 3 2 + e 5 5 + e 4 4)) := by
  unfold minor5
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [mat, support, Fin.succAbove, pow_add]
  ring

lemma expand43 (e : Exps) :
    minor5 e 4 3 =
    X ^ (e 0 2 + e 1 1 + e 3 3 + e 5 5 + e 4 4) +
    X ^ (e 0 2 + e 1 3 + e 3 5 + e 5 1 + e 4 4) -
    (X ^ (e 0 2 + e 1 3 + e 3 5 + e 5 4 + e 4 1) +
     X ^ (e 0 3 + e 1 1 + e 3 2 + e 5 5 + e 4 4)) := by
  unfold minor5
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [mat, support, Fin.succAbove, pow_add]
  ring

end BorderWitness

open BorderWitness

theorem OG.S3247465bcc5b65ec32645a4bef656436 : let supp : Fin 6 → Fin 6 → Bool := fun i j => ![![true,false,true,true,false,false], ![true,true,false,true,false,false], ![false,false,true,false,true,true], ![false,false,true,true,false,true], ![true,true,false,false,true,false], ![false,true,false,false,true,true]] i j; let M : (Fin 6 → Fin 6 → ℕ) → Matrix (Fin 6) (Fin 6) (Polynomial ℤ) := fun e => Matrix.of fun i j => if supp i j then Polynomial.X ^ (e i j) else 0; ∀ (e : Fin 6 → Fin 6 → ℕ) (r : ℕ), (((M e).submatrix ![0, 1, 3, 5, 2] ![2, 1, 5, 4, 0]).det ≠ 0 ∨ ((M e).submatrix ![0, 1, 3, 5, 4] ![2, 1, 5, 4, 0]).det ≠ 0 ∨ ((M e).submatrix ![0, 1, 3, 5, 4] ![2, 1, 5, 4, 3]).det ≠ 0) → (∀ k ∈ ({2, 4} : Finset (Fin 6)), ∀ l ∈ ({0, 3} : Finset (Fin 6)), (Polynomial.X + 1) ^ r ∣ ((M e).submatrix ![0, 1, 3, 5, k] ![2, 1, 5, 4, l]).det) → r ≤ 2 := by
  intro supp M e r hn hd
  change minor5 e 2 0 ≠ 0 ∨ minor5 e 4 0 ≠ 0 ∨ minor5 e 4 3 ≠ 0 at hn
  change ∀ k ∈ ({2,4} : Finset (Fin 6)), ∀ l ∈ ({0,3} : Finset (Fin 6)),
    (X + 1) ^ r ∣ minor5 e k l at hd
  by_contra h
  have h3 : 3 ≤ r := by omega
  have dv (k l : Fin 6) (hk : k ∈ ({2,4} : Finset (Fin 6)))
      (hl : l ∈ ({0,3} : Finset (Fin 6))) : (X + 1) ^ 3 ∣ minor5 e k l :=
    dvd_trans (pow_dvd_pow (X + 1) h3) (hd k hk l hl)
  rcases hn with h20 | h40 | h43
  · have hm := dv 2 0 (by decide) (by decide)
    rw [expand20] at hm h20
    exact h20 (four _ _ _ _ hm)
  · have hm := dv 4 0 (by decide) (by decide)
    rw [expand40] at hm h40
    exact h40 (four _ _ _ _ hm)
  · have hm := dv 4 3 (by decide) (by decide)
    rw [expand43] at hm h43
    exact h43 (four _ _ _ _ hm)
