module

public import Mixed
import Mathlib.Data.Fintype.BigOperators

public section

open Real
open scoped BigOperators

namespace CYDistortion

/-- The defect of geometric midpoint convexity for one determinant factor. -/
theorem determinant_factor_midpoint_gap (s x y : ℝ) :
    (1 + s * exp x) * (1 + s * exp y) - (1 + s * exp ((x+y)/2))^2 =
      s * (exp (x/2) - exp (y/2))^2 := by
  have half (z : ℝ) : exp z = exp (z/2)^2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hmid : exp ((x+y)/2) = exp (x/2)*exp (y/2) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hmid, half x, half y]
  ring

private theorem strict_midpoint_product {ι : Type*} [Fintype ι]
    {s : ℝ} (hs : 0 < s) (a b : ι → ℝ) (hex : ∃ i, a i ≠ b i) :
    (∏ i, (1+s*exp ((a i+b i)/2)))^2 <
      (∏ i, (1+s*exp (a i))) * (∏ i, (1+s*exp (b i))) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_lt_prod (fun i _ => by positivity)
  · intro i _
    rw [← sub_nonneg, determinant_factor_midpoint_gap]
    exact mul_nonneg hs.le (sq_nonneg _)
  · obtain ⟨i, hi⟩ := hex
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hd : exp (a i/2) ≠ exp (b i/2) := by
      intro h
      exact hi (by linarith only [exp_injective h])
    rw [← sub_pos, determinant_factor_midpoint_gap]
    exact mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))

private theorem sum_half_block {k : ℕ} (a : Fin k → ℝ) (v : ℝ) :
    (∑ i, (a i+v)/2) = ((∑ i, a i) + (k : ℝ)*v)/2 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For a positive pencil parameter, equality in the determinant bound at a
nonnegative block threshold singles out the two constant extremal blocks. -/
theorem mixedDensity_eq_profile_iff {k l : ℕ} (hl : 0 < l) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (a : Fin k → ℝ) (b : Fin l → ℝ)
    (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (cross : (k : ℝ) * t ≤ ∑ i, a i) :
    mixedDensity s a b = mixedProfile k l s t ↔
      (∀ i, a i = t) ∧ (∀ j, b j = -(k : ℝ)*t/l) := by
  let u := -(k : ℝ)*t/l
  let a₀ : Fin k → ℝ := fun _ => t
  let b₀ : Fin l → ℝ := fun _ => u
  have hmodel : mixedDensity s a₀ b₀ = mixedProfile k l s t :=
    (two_level_mixed_attainment k l hl s t).2.2
  constructor
  · intro heq
    let a' := fun i => (a i+t)/2
    let b' := fun j => (b j+u)/2
    have hl' : (l : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl).ne'
    have center : (k : ℝ)*t + (l : ℝ)*u = 0 := by
      dsimp [u]
      rw [mul_comm (l : ℝ), div_mul_cancel₀ _ hl']
      ring
    have hvol : (∑ i, a' i) + (∑ j, b' j) = 0 := by
      simp only [a', b', sum_half_block]
      linarith only [center, balance]
    have hwide : (k : ℝ)*t ≤ ∑ i, a' i := by
      simp only [a', sum_half_block]
      linarith only [cross]
    have hmid := mixedDensity_ge_profile hl hs.le ht a' b' hvol hwide
    have hp : 0 ≤ mixedProfile k l s t := by unfold mixedProfile; positivity
    have hsq := (sq_le_sq₀ hp (hp.trans hmid)).mpr hmid
    by_contra hbad
    let v : Fin k ⊕ Fin l → ℝ := Sum.elim a b
    let w : Fin k ⊕ Fin l → ℝ := Sum.elim a₀ b₀
    have hdiff : ∃ i, v i ≠ w i := by
      by_contra! h
      exact hbad ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩
    have hstrict : (mixedDensity s a' b')^2 <
        mixedDensity s a b * mixedDensity s a₀ b₀ := by
      simpa only [mixedDensity, a', b', v, w, a₀, b₀, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr] using strict_midpoint_product hs v w hdiff
    rw [heq, hmodel, ← sq] at hstrict
    exact (not_lt_of_ge hsq) hstrict
  · rintro ⟨hA, hB⟩
    have ha : a = a₀ := funext hA
    have hb : b = b₀ := funext hB
    rw [ha, hb]
    exact hmodel

/-- At the symmetric pencil parameter, the absolute block threshold has exactly
two signed extremal spectra. -/
theorem midpoint_eq_profile_iff {k l : ℕ} (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t)
    (a : Fin k → ℝ) (b : Fin l → ℝ)
    (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (cross : (k : ℝ)*t ≤ |∑ i, a i|) :
    mixedDensity 1 a b = mixedProfile k l 1 t ↔
      ((∀ i, a i = t) ∧ (∀ j, b j = -(k : ℝ)*t/l)) ∨
      ((∀ i, -a i = t) ∧ (∀ j, -b j = -(k : ℝ)*t/l)) := by
  let ar : Fin k → ℝ := fun i => -a i
  let br : Fin l → ℝ := fun j => -b j
  have hrev : (∑ i, ar i) + (∑ j, br j) = 0 := by
    simp only [ar, br, Finset.sum_neg_distrib]
    linarith only [balance]
  have hsame : mixedDensity 1 ar br = mixedDensity 1 a b := midpoint_reciprocal a b balance
  constructor
  · intro heq
    by_cases h : 0 ≤ ∑ i, a i
    · rw [abs_of_nonneg h] at cross
      exact Or.inl ((mixedDensity_eq_profile_iff hl zero_lt_one ht a b balance cross).mp heq)
    · rw [abs_of_nonpos (le_of_not_ge h)] at cross
      have hr : (k : ℝ)*t ≤ ∑ i, ar i := by simpa only [ar, Finset.sum_neg_distrib] using cross
      exact Or.inr ((mixedDensity_eq_profile_iff hl zero_lt_one ht ar br hrev hr).mp
        (hsame.trans heq))
  · have attain (x : Fin k → ℝ) (y : Fin l → ℝ) (hx : ∀ i, x i = t)
        (hy : ∀ j, y j = -(k : ℝ)*t/l) : mixedDensity 1 x y = mixedProfile k l 1 t := by
      have hxa : x = (fun _ => t) := funext hx
      have hyb : y = (fun _ => -(k : ℝ)*t/l) := funext hy
      rw [hxa, hyb]
      exact (two_level_mixed_attainment k l hl 1 t).2.2
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact attain a b ha hb
    · exact hsame.symm.trans (attain ar br ha hb)

end CYDistortion
