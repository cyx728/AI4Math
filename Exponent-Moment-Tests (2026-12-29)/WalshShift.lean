import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

private def chi {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Bool) : ℤ :=
  ∏ j ∈ S, (if w j then (-1 : ℤ) else 1)

private def flipBit {n : ℕ} (i : Fin n) (w : Fin n → Bool) :=
  fun j : Fin n => if j = i then !(w j) else w j

private theorem chi_flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (w : Fin n → Bool) :
    chi S (flipBit i w) = if i ∈ S then -chi S w else chi S w := by
  have keep (T : Finset (Fin n)) (h : i ∉ T) : chi T (flipBit i w) = chi T w := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := by rintro rfl; exact h hj
    simp [flipBit, hne]
  split
  · rename_i hi
    have hp := keep (S.erase i) (Finset.notMem_erase _ _)
    unfold chi at hp ⊢
    rw [← Finset.mul_prod_erase S (fun j => if flipBit i w j then (-1 : ℤ) else 1) hi,
        ← Finset.mul_prod_erase S (fun j => if w j then (-1 : ℤ) else 1) hi, hp]
    cases hb : w i <;> simp [flipBit, hb]
  · exact keep S ‹_›

private theorem off_diagonal {n : ℕ} (S U : Finset (Fin n)) (i : Fin n)
    (h : ¬ (i ∈ S ↔ i ∈ U)) : (∑ w : Fin n → Bool, chi S w * chi U w) = 0 := by
  have inv : Function.Involutive (flipBit i) := by
    intro w
    funext j
    by_cases hj : j = i <;> simp [flipBit, hj]
  let e : Equiv.Perm (Fin n → Bool) := ⟨flipBit i, flipBit i, inv, inv⟩
  have opposites : (∑ w : Fin n → Bool, chi S w * chi U w) =
      ∑ w : Fin n → Bool, -(chi S w * chi U w) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro w
    change chi S w * chi U w = -(chi S (flipBit i w) * chi U (flipBit i w))
    by_cases hs : i ∈ S <;> by_cases hu : i ∈ U <;>
      simp [hs, hu, chi_flip] at h ⊢
  rw [Finset.sum_neg_distrib] at opposites
  omega

private theorem diagonal {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Bool) :
    chi S w * chi S w = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases w i <;> simp

theorem OG.S5f820146768a3817f2050d7863f0e75d : ∀ (T : (Fin 4 → Bool) → ℤ) (S : Finset (Fin 4)),
  (∀ U : Finset (Fin 4), (16 : ℤ) ∣ ∑ w : Fin 4 → Bool, T w * ∏ i ∈ U, (if w i then (-1 : ℤ) else 1)) →
  ∀ U : Finset (Fin 4), (16 : ℤ) ∣ ∑ w : Fin 4 → Bool,
    (T w + 2 * ∏ i ∈ S, (if w i then (-1 : ℤ) else 1)) * ∏ i ∈ U, (if w i then (-1 : ℤ) else 1) := by
  intro T S h U
  change (16 : ℤ) ∣ ∑ w : Fin 4 → Bool, (T w + 2 * chi S w) * chi U w
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply dvd_add (h U)
  by_cases he : S = U
  · subst U
    simp only [diagonal]
    have size : Fintype.card (Fin 4 → Bool) = 16 := by decide +kernel
    norm_num [size]
  · have diff : ¬ ∀ i, i ∈ S ↔ i ∈ U := fun h' => he (Finset.ext h')
    obtain ⟨i, hi⟩ := not_forall.mp diff
    rw [off_diagonal S U i hi, mul_zero]
    exact dvd_zero _
