import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Self-contained minimum-order proof. The small cases, congruence and order-twelve matrix are also available separately. -/

open Matrix

set_option maxHeartbeats 1200000

namespace CofactorSwitching

-- The order-eight obstruction extends without case enumeration to smaller orders.
theorem noSmallWitness (n : ℕ) (hn : n < 8) :
    ¬ (∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      (∀ i, ∑ j, B i j = if i = 0 then 2 else 3) ∧
      (∀ j, ∑ i, B i j = if j = 0 then 2 else 3) ∧
      (∀ i k, i ≠ k → ∑ j, B i j * B k j ≤ 1) ∧
      IsUnit B.det ∧ IsUnit (B.submatrix (Fin.succ : Fin n → Fin (n+1)) Fin.succ).det) := by
  rintro ⟨B, hb, hr, hc, hp, hu, hv⟩
  -- An integral row of the inverse. Its first coordinate is a unit.
  let z (k : Fin (n+1)) := B.det * B.adjugate 0 k
  have hsq : B.det * B.det = 1 := by
    rcases Int.isUnit_iff.mp hu with q | q <;> simp [q]
  have hcoord : z 0 = 1 ∨ z 0 = -1 := by
    apply Int.isUnit_iff.mp
    apply hu.mul
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using hv
  have left (j : Fin (n+1)) : ∑ k, z k * B k j = if j = 0 then 1 else 0 := by
    simp only [z, mul_assoc, ← Finset.mul_sum]
    change B.det * (B.adjugate * B) 0 j = _
    rw [Matrix.adjugate_mul]
    by_cases h : j = 0 <;> simp [h, eq_comm, hsq]
  have rows (k : Fin (n+1)) : ∑ j, B k j = 3 - if k = 0 then 1 else 0 := by
    rw [hr]; split <;> norm_num
  have cols (j : Fin (n+1)) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
    rw [hc]; split <;> norm_num
  have total : (∑ k, z k) * 3 - z 0 = 1 := by
    have h : ∑ j, ∑ k, z k * B k j = 1 := by simp [left]
    rw [Finset.sum_comm] at h
    simpa only [← Finset.mul_sum, rows, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      using h
  have e0 : z 0 = -1 := by omega
  have ez : ∑ k, z k = 0 := by omega
  -- Row intersections are 0 or 1 away from the diagonal.
  let G (i k : Fin (n+1)) := ∑ j, B i j * B k j
  have diag (i : Fin (n+1)) : G i i = if i = 0 then 2 else 3 := by
    rw [← hr]
    exact Finset.sum_congr rfl fun j _ => by
      rcases hb i j with e | e <;> simp [e]
  have dot (i : Fin (n+1)) : ∑ k, z k * G i k = B i 0 := by
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    have perm (k j : Fin (n+1)) : z k * (B i j * B k j) = B i j * (z k * B k j) :=
      mul_left_comm _ _ _
    simp [perm, ← Finset.mul_sum, left]
  have other (i : Fin (n+1)) (hi : i ≠ 0) : 0 ≤ z i := by
    by_contra hnegI
    let T := (Finset.univ : Finset (Fin (n+1))).erase 0
    have mem : i ∈ T := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    obtain ⟨u, huT, hmin⟩ := Finset.exists_min_image T z ⟨i, mem⟩
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp huT).1
    have hneg : z u < 0 := lt_of_le_of_lt (hmin i mem) (lt_of_not_ge hnegI)
    have low (k : Fin (n+1)) : z u ≤ z k := by
      by_cases h : k = 0
      · rw [h, e0]; omega
      exact hmin k (Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩)
    let w (k : Fin (n+1)) := (1 + (if k = u then 2 else 0) : ℤ) - G u k
    have wn (k : Fin (n+1)) : 0 ≤ w k := by
      by_cases h : k = u
      · simp [w, h, diag, hu0]
      simpa [w, h] using hp u k (Ne.symm h)
    have gs : ∑ k, G u k = 9 - B u 0 := by
      unfold G
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, cols, mul_sub, mul_ite, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hr, hu0]
    have ws : ∑ k, w k ≤ 1 + B u 0 := by
      simp [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, gs]
      omega
    have wz : ∑ k, z k * w k = z u * 2 - B u 0 := by
      simp [w, mul_sub, mul_add, mul_ite, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ez, dot]
    have bound : ∑ k, z u * w k ≤ ∑ k, z k * w k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (low k) (wn k)
    rw [← Finset.mul_sum, wz] at bound
    have q := (mul_le_mul_of_nonpos_left ws (le_of_lt hneg)).trans bound
    rcases hb u 0 with h | h <;> rw [h] at q <;> linarith
  have impossible : ∑ k, z k * G 0 k ≤ ∑ k, (z k - if k = 0 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = 0
    · norm_num [hk, diag, e0]
    rw [ite_eq_right hk, sub_zero]
    exact mul_le_of_le_one_right (other k hk) (hp 0 k (Ne.symm hk))
  rw [dot, Finset.sum_sub_distrib, ez] at impossible
  simp at impossible
  rcases hb 0 0 with h | h <;> omega

end CofactorSwitching

namespace CofactorSwitching

-- The result does not use binary entries or the row-intersection condition.
theorem divisibleByThree (n : ℕ) (B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hc : ∀ j, ∑ i, B i j = if j = 0 then 2 else 3)
    (hu : IsUnit B.det)
    (hv : IsUnit (B.submatrix (Fin.succ : Fin n → Fin (n+1)) Fin.succ).det) :
    (3 : ℤ) ∣ (n : ℤ) + 1 := by
  let X := B.det • B.adjugate
  have hsq : B.det * B.det = 1 := by
    rcases Int.isUnit_iff.mp hu with q | q <;> simp [q]
  have hx : X * B = 1 := by
    unfold X
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
  have hy : B * X = 1 := by
    unfold X
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  have hcoord : X 0 0 = 1 ∨ X 0 0 = -1 := by
    apply Int.isUnit_iff.mp
    change IsUnit (B.det * B.adjugate 0 0)
    apply hu.mul
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using hv
  have rows (k) : ∑ j, B k j = 3 - if k = 0 then 1 else 0 := by
    rw [hr]; split <;> decide
  have cols (j) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
    rw [hc]; split <;> decide
  have hr0 : (∑ k, X 0 k) * 3 - X 0 0 = 1 := by
    have h : ∑ j, (X * B) 0 j = 1 := by rw [hx]; simp [Matrix.one_apply]
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simpa [← Finset.mul_sum, rows, mul_sub, mul_ite,
      Finset.sum_sub_distrib, ← Finset.sum_mul] using h
  have ez : ∑ k, X 0 k = 0 := by omega
  have hk (k) : (3 : ℤ) ∣ X 0 k + 1 := by
    have h : ∑ i, (B * X) i k = 1 := by rw [hy]; simp [Matrix.one_apply]
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simp [← Finset.sum_mul, cols, sub_mul, ite_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h
    exact ⟨∑ i, X i k, by omega⟩
  have h : (3 : ℤ) ∣ ∑ k, (X 0 k + 1) :=
    Finset.dvd_sum fun k _ => hk k
  simpa [Finset.sum_add_distrib, ez] using h

end CofactorSwitching

namespace CofactorSwitching

set_option maxHeartbeats 2000000

abbrev Sq := Matrix (Fin 12) (Fin 12) ℤ

def B : Sq := Matrix.of ![
  ![0,1,0,0,0,0,1,0,0,0,0,0],
  ![0,0,1,1,0,0,0,0,0,0,1,0],
  ![0,0,0,0,0,1,1,0,0,0,1,0],
  ![1,0,0,0,0,1,0,0,1,0,0,0],
  ![0,0,0,0,1,0,1,0,1,0,0,0],
  ![0,1,1,0,0,0,0,1,0,0,0,0],
  ![0,0,0,1,0,0,0,0,0,1,0,1],
  ![0,0,1,0,0,0,0,0,1,1,0,0],
  ![1,0,0,1,0,0,0,1,0,0,0,0],
  ![0,0,0,0,1,0,0,0,0,1,1,0],
  ![0,0,0,0,0,1,0,1,0,0,0,1],
  ![0,1,0,0,1,0,0,0,0,0,0,1]]

def X : Sq := Matrix.of ![
  ![-1,-1,2,-1,-1,-1,-1,2,2,-1,-1,2],
  ![2,1,-2,1,0,0,0,-1,-1,1,1,-1],
  ![-4,-2,4,-1,0,2,1,1,1,-2,-3,2],
  ![-1,0,0,1,1,2,2,-2,-1,0,-1,-1],
  ![-4,-2,3,0,1,3,2,-1,0,-1,-3,1],
  ![-4,-2,3,1,1,4,3,-2,-1,-1,-3,0],
  ![-1,-1,2,-1,0,0,0,1,1,-1,-1,1],
  ![2,1,-2,0,0,-1,-1,0,0,1,2,-1],
  ![5,3,-5,1,0,-3,-2,0,-1,2,4,-2],
  ![-1,-1,1,0,0,1,1,0,0,0,-1,0],
  ![5,3,-4,0,-1,-4,-3,1,0,2,4,-1],
  ![2,1,-1,-1,-1,-3,-2,2,1,0,2,1]]

theorem rightInverse : B * X = 1 := by
  have entry : ∀ p : Fin 12 × Fin 12, (B * X) p.1 p.2 = (1 : Sq) p.1 p.2 := by
    decide +kernel
  exact Matrix.ext fun i j => entry (i,j)

theorem orderTwelve :
    (∀ i j, B i j = 0 ∨ B i j = 1) ∧
    (∀ i, ∑ j, B i j = if i = 0 then 2 else 3) ∧
    (∀ j, ∑ i, B i j = if j = 0 then 2 else 3) ∧
    (∀ i k, i ≠ k → ∑ j, B i j * B k j ≤ 1) ∧
    IsUnit B.det ∧ B.adjugate 0 0 = -B.det ∧
    IsUnit (B.submatrix (Fin.succ : Fin 11 → Fin 12) Fin.succ).det := by
  have hb : ∀ p : Fin 12 × Fin 12, B p.1 p.2 = 0 ∨ B p.1 p.2 = 1 := by decide +kernel
  have d : IsUnit B.det := by
    apply isUnit_of_dvd_one
    exact ⟨X.det, by rw [← Matrix.det_mul, rightInverse, Matrix.det_one]⟩
  have co : B.adjugate 0 0 = -B.det := by
    have eq : B.adjugate = B.det • X := by
      calc
        B.adjugate = B.adjugate * (B * X) := by rw [rightInverse, Matrix.mul_one]
        _ = B.det • X := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [eq, Matrix.smul_apply, smul_eq_mul, show X 0 0 = -1 by decide +kernel, mul_neg_one]
  refine ⟨fun i j => hb (i,j), ?_, ?_, ?_, d, co, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have h : IsUnit (B.adjugate 0 0) := co.symm ▸ d.neg
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using h

end CofactorSwitching

/-!
A direct exclusion of order nine. The argument uses integer sums, an
equality case of the sum-of-squares inequality and the unit determinant.
-/
namespace CofactorSwitching.Nine

abbrev I := Fin 9
abbrev Mat := Matrix I I ℤ
abbrev Vec := I → ℤ

def loadCol (B : Mat) (w : Vec) (j : I) : ℤ := ∑ i, w i * B i j
def gram (B : Mat) (i k : I) : ℤ := ∑ j, B i j * B k j

private lemma loadTotal (B : Mat) (w : Vec)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3) (h0 : w 0 = 0) :
    ∑ j, loadCol B w j = (∑ i, w i) * 3 := by
  unfold loadCol
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, hr]
  by_cases h : i = 0
  · simp [h, h0]
  · simp [h]

private lemma recoverLoad (B X : Mat) (hx : B * X = 1) (w : Vec) (k : I) :
    ∑ j, loadCol B w j * X j k = w k := by
  simp only [loadCol, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Matrix.mul_apply, hx]
  simp [Matrix.one_apply]

private lemma energy (B : Mat) (w : Vec) :
    ∑ i, ∑ k, (w i * w k) * (gram B i k - 1) =
      (∑ j, loadCol B w j ^ 2) - (∑ i, w i)^2 := by
  have h (i k j : I) : w i * w k * (B i j * B k j) =
      (w i * B i j) * (w k * B k j) := by ring
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, gram, Finset.mul_sum, h]
  have row (i : I) : (∑ k, ∑ j, (w i * B i j) * (w k * B k j)) =
      ∑ j, (w i * B i j) * loadCol B w j := by
    rw [Finset.sum_comm]
    simp only [loadCol, Finset.mul_sum]
  simp_rw [row]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, loadCol, sq]

private lemma nonnegative (B X : Mat) (w : Vec)
    (hx : B * X = 1)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hp : ∀ i k, i ≠ k → gram B i k ≤ 1)
    (h0 : w 0 = 0) (hload : ∀ j, loadCol B w j = 1)
    (htot : ∑ i, w i = 3) :
    ∀ i, 0 ≤ w i := by
  let a (i : I) : ℤ := |w i|
  let s := ∑ i, a i
  let u := loadCol B a
  have hu : ∑ j, u j = s * 3 := loadTotal B a hr (by simp [a, h0])
  have hu2 : ∑ j, u j ^ 2 ≤ s ^ 2 := by
    apply sub_nonpos.mp
    rw [show (∑ j, u j ^ 2) - s ^ 2 =
      ∑ i, ∑ k, a i * a k * (gram B i k - 1) from (energy B a).symm]
    have zero : ∑ i, ∑ k, w i * w k * (gram B i k - 1) = 0 := by
      rw [energy, htot]
      norm_num [hload]
    rw [← zero]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    by_cases h : i = k
    · subst k
      simp only [a, ← sq, sq_abs]
      exact le_rfl
    · have hl : w i * w k ≤ a i * a k := by
        change w i * w k ≤ |w i| * |w k|
        rw [← abs_mul]
        exact le_abs_self _
      exact mul_le_mul_of_nonpos_right hl (sub_nonpos.mpr (hp i k h))
  have hsq : ∑ j, (3 * u j - s)^2 = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have form (j : I) : (3 * u j - s)^2 = 9 * u j ^ 2 - (6 * s) * u j + s^2 := by ring
    simp only [form, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu]
    norm_num
    linarith
  have hc (j : I) : 3 * u j = s := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => sq_nonneg (3 * u k - s))).mp hsq j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  intro i
  have hw : 3 * a i = s * w i := by
    rw [← recoverLoad B X hx a i, ← recoverLoad B X hx w i, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, show 3 * loadCol B a j = s from hc j, hload, one_mul]
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
  by_contra! hh
  have ha : 0 < a i := abs_pos.mpr (ne_of_lt hh)
  have hl := mul_nonpos_of_nonneg_of_nonpos hs hh.le
  omega


private lemma binaryWeights (B : Mat) (w : Vec)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hn : ∀ i, 0 ≤ w i) (hl : ∀ j, loadCol B w j = 1) :
    ∀ i, w i = 0 ∨ w i = 1 := by
  intro i
  have ex : ∃ j, B i j = 1 := by
    by_contra! h
    have he (j) : B i j = 0 := (hb i j).resolve_right (h j)
    have bad := hr i
    simp [he] at bad
    split at bad <;> omega
  obtain ⟨j,hj⟩ := ex
  have hle : w i * B i j ≤ ∑ k, w k * B k j := by
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro k _
    exact mul_nonneg (hn k) (by rcases hb k j with h | h <;> omega)
  rw [hj, mul_one, show ∑ k, w k * B k j = 1 from hl j] at hle
  have := hn i
  omega

private lemma gramBound (B : Mat) (w : Vec)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hc : ∀ j, ∑ i, B i j = if j = 0 then 2 else 3)
    (hp : ∀ i k, i ≠ k → gram B i k ≤ 1)
    (h0 : w 0 = 0) (hw : ∀ k, w k = 0 ∨ w k = 1)
    (hl : ∀ j, loadCol B w j = 1) (ht : ∑ i, w i = 3)
    (i : I) (hi : w i = 1) (hz : B i 0 = 0) :
    ∀ k, gram B i k = 1 - w k + if k = i then 3 else 0 := by
  have hi0 : i ≠ 0 := by rintro rfl; omega
  have hr3 : ∑ j, B i j = 3 := by rw [hr, ite_eq_right hi0]
  have diag : gram B i i = 3 := by
    rw [← hr3]
    apply Finset.sum_congr rfl
    intro j _
    rcases hb i j with h | h <;> simp [h]
  have total : ∑ k, gram B i k = 9 := by
    have col (j) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
      rw [hc]; split <;> decide
    unfold gram
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, col, mul_sub, mul_ite, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hr3, hz]
  have weighted : ∑ k, w k * gram B i k = 3 := by
    have perm (k j) : w k * (B i j * B k j) = B i j * (w k * B k j) := mul_left_comm _ _ _
    simp only [gram, Finset.mul_sum, perm]
    rw [Finset.sum_comm]
    have hl' (j) : ∑ k, w k * B k j = 1 := hl j
    simp only [← Finset.mul_sum, hl', mul_one, hr3]
  have gn (k) : 0 ≤ gram B i k := by
    apply Finset.sum_nonneg
    intro j _
    rcases hb i j with h | h <;> rcases hb k j with g | g <;> simp [h, g]
  have inner (k) : w k * gram B i k = if k = i then 3 else 0 := by
    let d (l : I) := w l * gram B i l - if l = i then 3 else 0
    have hn (l) (_ : l ∈ Finset.univ) : 0 ≤ d l := by
      by_cases he : l = i
      · simp [d, he, diag, hi]
      simp only [d, ite_eq_right he, sub_zero]
      exact mul_nonneg (by rcases hw l with h | h <;> omega) (gn l)
    have hd : ∑ l, d l = 0 := by simp [d, Finset.sum_sub_distrib, weighted]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hd k (Finset.mem_univ _))
  let r (k : I) := (1 - w k + if k = i then 3 else 0) - gram B i k
  have hn (k) (_ : k ∈ Finset.univ) : 0 ≤ r k := by
    by_cases he : k = i
    · simp [r, he, hi, diag]
    have hk := inner k
    simp only [r, ite_eq_right he, add_zero] at hk ⊢
    rcases hw k with h | h
    · rw [h, sub_zero]
      exact sub_nonneg.mpr (hp i k (Ne.symm he))
    · rw [h, one_mul] at hk
      rw [h, hk]
      decide
  have hd : ∑ k, r k = 0 := by
    simp [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, ht, total]
  intro k
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hd k
    (Finset.mem_univ _))).symm

private lemma recoverRow (B X : Mat) (hx : X * B = 1) (i j : I) :
    ∑ k, X j k * gram B i k = B i j := by
  have perm (k l) : X j k * (B i l * B k l) = B i l * (X j k * B k l) :=
    mul_left_comm _ _ _
  simp only [gram, Finset.mul_sum, perm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Matrix.mul_apply, hx]
  simp [Matrix.one_apply]

private lemma atMostOne (B X : Mat) (w : Vec)
    (hx : X * B = 1) (hy : B * X = 1)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hc : ∀ j, ∑ i, B i j = if j = 0 then 2 else 3)
    (hp : ∀ i k, i ≠ k → gram B i k ≤ 1)
    (h0 : w 0 = 0) (hw : ∀ k, w k = 0 ∨ w k = 1)
    (hl : ∀ j, loadCol B w j = 1) (ht : ∑ i, w i = 3)
    (i l : I) (hi : w i = 1) (zi : B i 0 = 0) (hl' : w l = 1) (zl : B l 0 = 0) :
    i = l := by
  have form (p : I) (hwp : w p = 1) (hzp : B p 0 = 0) (j : I) :
      B p j = (∑ k, X j k * (1 - w k)) + X j p * 3 := by
    rw [← recoverRow B X hx p j]
    simp [gramBound B w hb hr hc hp h0 hw hl ht p hwp hzp, mul_add, mul_ite,
      Finset.sum_add_distrib]
  have he (j : I) : B i j = B l j := by
    have hi' := form i hi zi j
    have hl'' := form l hl' zl j
    have a := hb i j
    have b := hb l j
    omega
  have eq : (B * X) i i = (B * X) l i := by simp only [Matrix.mul_apply, he]
  by_contra h
  simp [hy, Ne.symm h] at eq

-- The inverse supplies an integral exact cover of the nine columns.
theorem noNine (B : Mat) (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hr : ∀ i, ∑ j, B i j = if i = 0 then 2 else 3)
    (hc : ∀ j, ∑ i, B i j = if j = 0 then 2 else 3)
    (hp : ∀ i k, i ≠ k → ∑ j, B i j * B k j ≤ 1)
    (hu : IsUnit B.det)
    (hv : IsUnit (B.submatrix (Fin.succ : Fin 8 → Fin 9) Fin.succ).det) : False := by
  let X := B.det • B.adjugate
  have hsq : B.det * B.det = 1 := by
    rcases Int.isUnit_iff.mp hu with q | q <;> simp [q]
  have hx : X * B = 1 := by
    unfold X
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
  have hy : B * X = 1 := by
    unfold X
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  have hcoord : X 0 0 = 1 ∨ X 0 0 = -1 := by
    apply Int.isUnit_iff.mp
    change IsUnit (B.det * B.adjugate 0 0)
    apply hu.mul
    simpa [Matrix.adjugate_fin_succ_eq_det_submatrix] using hv
  let w (k : I) := ∑ i, X i k
  have h0 : w 0 = 0 := by
    have col (j) : ∑ k, B k j = 3 - if j = 0 then 1 else 0 := by
      rw [hc]; split <;> decide
    have he : ∑ i, (B * X) i 0 = 1 := by rw [hy]; simp [Matrix.one_apply]
    simp only [Matrix.mul_apply] at he
    rw [Finset.sum_comm] at he
    simp [← Finset.sum_mul, col, sub_mul, ite_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at he
    unfold w
    omega
  have hl (j) : loadCol B w j = 1 := by
    simp only [loadCol, w, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Matrix.mul_apply, hx]
    simp [Matrix.one_apply]
  have ht : ∑ i, w i = 3 := by
    have e := loadTotal B w hr h0
    norm_num [hl, I] at e
    omega
  have hn := nonnegative B X w hy hr hp h0 hl ht
  have hw := binaryWeights B w hb hr hn hl
  let a (i : I) := w i * (1 - B i 0)
  have ha (i : I) : a i = 0 ∨ a i = 1 := by
    rcases hw i with h | h <;> rcases hb i 0 with g | g <;> simp [a, h, g]
  have hs : ∑ i, a i = 2 := by
    simp only [a, mul_sub, mul_one, Finset.sum_sub_distrib, ht,
      show ∑ i, w i * B i 0 = 1 from hl 0]
    decide
  have ex : ∃ i, a i = 1 := by
    by_contra! h
    have hz (i) := (ha i).resolve_right (h i)
    simp [hz] at hs
  obtain ⟨i,hi⟩ := ex
  have splitA (k : I) (hk : a k = 1) : w k = 1 ∧ B k 0 = 0 := by
    rcases hw k with h | h <;> rcases hb k 0 with g | g <;> simp [a,h,g] at hk ⊢
  have single (l : I) : a l = if l = i then 1 else 0 := by
    by_cases he : l = i
    · simp [he, hi]
    rw [ite_eq_right he]
    apply (ha l).resolve_right
    intro h
    obtain ⟨hl',zl⟩ := splitA l h
    obtain ⟨hi',zi⟩ := splitA i hi
    exact he (atMostOne B X w hx hy hb hr hc hp h0 hw hl ht l i hl' zl hi' zi)
  simp [single] at hs

end CofactorSwitching.Nine

namespace CofactorSwitching

/-- Orders are positive. The parameter n counts all indices except index zero. -/
def admissible (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
    (∀ i j, M i j = 0 ∨ M i j = 1) ∧
    (∀ i, ∑ j, M i j = if i = 0 then 2 else 3) ∧
    (∀ j, ∑ i, M i j = if j = 0 then 2 else 3) ∧
    (∀ i k, i ≠ k → ∑ j, M i j * M k j ≤ 1) ∧
    IsUnit M.det ∧ IsUnit (M.submatrix (Fin.succ : Fin n → Fin (n+1)) Fin.succ).det

def orders : Set ℕ := {m | ∃ n, m = n + 1 ∧ admissible n}

/-- The least positive order satisfying all six matrix conditions is twelve.
No exhaustive computation or external enumeration is required. -/
theorem leastOrder : IsLeast orders 12 := by
  constructor
  · obtain ⟨hb,hr,hc,hp,hu,_,hv⟩ := orderTwelve
    exact ⟨11, rfl, B, hb, hr, hc, hp, hu, hv⟩
  · rintro m ⟨n,rfl,h⟩
    by_cases small : n < 8
    · exact False.elim (noSmallWitness n small h)
    obtain ⟨M,hb,hr,hc,hp,hu,hv⟩ := h
    have hd := divisibleByThree n M hr hc hu hv
    by_cases nine : n = 8
    · subst n
      exact False.elim (Nine.noNine M hb hr hc hp hu hv)
    omega

end CofactorSwitching
