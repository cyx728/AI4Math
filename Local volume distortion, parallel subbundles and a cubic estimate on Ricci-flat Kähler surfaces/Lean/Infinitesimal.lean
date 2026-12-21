module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace CYDistortion

private theorem block_centered_energy {k : ℕ} (a : Fin k → ℝ) (v : ℝ)
    (hmean : (∑ i, a i) = (k : ℝ) * v) :
    (∑ i, (a i) ^ 2) = (∑ i, (a i - v) ^ 2) + (k : ℝ) * v ^ 2 := by
  have expansion : (∑ i, (a i - v) ^ 2) =
      ∑ i, ((a i) ^ 2 - (2*v) * a i + v ^ 2) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean] at expansion
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at expansion
  linarith only [expansion]

/-- Orthogonal decomposition for a trace-free vector after prescribing the mean
of one block. The two nonnegative remainder terms retain every deviation. -/
theorem tracefree_energy_decomposition {k l : ℕ} (hl : 0 < l)
    (a : Fin k → ℝ) (b : Fin l → ℝ) (v : ℝ)
    (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (hmean : (∑ i, a i) = (k : ℝ) * v) :
    (∑ i, (a i) ^ 2) + (∑ j, (b j) ^ 2) =
      (∑ i, (a i - v) ^ 2) + (∑ j, (b j + (k : ℝ)*v/l) ^ 2) +
        ((k : ℝ) + (k : ℝ)^2/l)*v^2 := by
  let u := -((k : ℝ)*v/l)
  have hl' : (l : ℝ) ≠ 0 := (Nat.cast_pos.mpr hl).ne'
  have htarget : (l : ℝ) * u = -((k : ℝ)*v) := by
    dsimp [u]
    field_simp
  have hb : (∑ j, b j) = (l : ℝ) * u := by linarith only [balance, hmean, htarget]
  have h1 := block_centered_energy a v hmean
  have h2 := block_centered_energy b u hb
  have hscale : (l : ℝ) * u^2 = ((k : ℝ)^2/l)*v^2 := by
    dsimp [u]
    field_simp
  rw [hscale] at h2
  simp only [u, sub_neg_eq_add] at h2
  linarith only [h1, h2]

/-- A large absolute block mean forces a sharp lower bound for the squared
norm. Together with the exact decomposition this also detects equality. -/
theorem tracefree_energy_threshold {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (a : Fin k → ℝ) (b : Fin l → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (cross : (k : ℝ) * t ≤ |∑ i, a i|) :
    ((k : ℝ) + (k : ℝ)^2/l)*t^2 ≤ (∑ i, (a i) ^ 2) + (∑ j, (b j) ^ 2) := by
  let v := (∑ i, a i) / (k : ℝ)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmean : (∑ i, a i) = (k : ℝ) * v := by
    dsimp [v]
    rw [mul_comm, div_mul_cancel₀ _ hk'.ne']
  have hv := tracefree_energy_decomposition hl a b v balance hmean
  rw [hmean, abs_mul, abs_of_pos hk'] at cross
  have hsq : t^2 ≤ v^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ ht (abs_nonneg v)).mpr (le_of_mul_le_mul_left cross hk')
  have hc : 0 ≤ (k : ℝ) + (k : ℝ)^2/l :=
    add_nonneg hk'.le (div_nonneg (sq_nonneg _) (Nat.cast_nonneg l))
  have ha := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k)))
    (fun i _ => sq_nonneg (a i - v))
  have hb := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin l)))
    (fun j _ => sq_nonneg (b j + (k : ℝ)*v/l))
  linarith only [hv, ha, hb, mul_le_mul_of_nonneg_left hsq hc]

/-- Equality at an absolute threshold forces exactly two isotropic blocks,
with the first mean equal to one of the signed thresholds. -/
theorem tracefree_energy_equality_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (a : Fin k → ℝ) (b : Fin l → ℝ) {v t : ℝ} (ht : 0 ≤ t) (cross : t ≤ |v|)
    (balance : (∑ i, a i) + (∑ j, b j) = 0)
    (hmean : (∑ i, a i) = (k : ℝ)*v) :
    (∑ i, (a i)^2) + (∑ j, (b j)^2) = ((k : ℝ) + (k : ℝ)^2/l)*t^2 ↔
      (v = t ∨ v = -t) ∧ (∀ i, a i = v) ∧ (∀ j, b j = -((k : ℝ)*v/l)) := by
  let C := (k : ℝ) + (k : ℝ)^2/l
  have hc : 0 < C := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hk)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg l))
  have hsplit := tracefree_energy_decomposition hl a b v balance hmean
  have ha := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k)))
    (fun i _ => sq_nonneg (a i - v))
  have hb := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin l)))
    (fun j _ => sq_nonneg (b j + (k : ℝ)*v/l))
  have hsq : t^2 ≤ v^2 := by simpa only [sq_abs] using (sq_le_sq₀ ht (abs_nonneg v)).mpr cross
  constructor
  · intro hbound
    have hcost := mul_le_mul_of_nonneg_left hsq hc.le
    dsimp [C] at hcost
    have hzeroA : (∑ i, (a i-v)^2) = 0 := by linarith only [hsplit, hbound, hcost, ha, hb]
    have hzeroB : (∑ j, (b j+(k : ℝ)*v/l)^2) = 0 := by linarith only [hsplit, hbound, hcost, ha, hb]
    have hsqeq : v^2 = t^2 := by
      by_contra h
      have hstrict := mul_lt_mul_of_pos_left (lt_of_le_of_ne hsq (Ne.symm h)) hc
      dsimp [C] at hstrict
      linarith only [hstrict, hsplit, hbound, ha, hb]
    refine ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq, ?_, ?_⟩
    · intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (a i-v))).mp hzeroA i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    · intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (b j+(k : ℝ)*v/l))).mp hzeroB j (Finset.mem_univ j)
      linarith only [sq_eq_zero_iff.mp hj]
  · rintro ⟨hv, hA, hB⟩
    rw [hsplit]
    simp only [hA, hB, sub_self, neg_add_cancel, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, zero_add, sq_eq_sq_iff_eq_or_eq_neg.mpr hv]

end CYDistortion
