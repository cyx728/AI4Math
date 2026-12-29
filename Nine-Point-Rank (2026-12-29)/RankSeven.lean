import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix

namespace CubicIncidence

abbrev I := Fin 9
abbrev Sq := Matrix I I ℚ
set_option maxHeartbeats 600000

-- Construct the orthogonal projection onto the column space over the rationals.
lemma projection (N : Sq) :
    ∃ P : Sq, P * N = N ∧ Pᵀ = P ∧ P * P = P ∧ P.trace = (N.rank : ℚ) := by
  let U := LinearMap.range N.mulVecLin
  let t := Nᵀ.mulVecLin.comp U.subtype
  have hk : LinearMap.ker t = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨y, x, rfl⟩ hy
    apply Subtype.ext
    have hx : x ∈ LinearMap.ker (Nᵀ * N).mulVecLin := by
      rw [Matrix.mulVecLin_mul]
      exact hy
    rw [Matrix.ker_mulVecLin_transpose_mul_self] at hx
    exact hx
  obtain ⟨L, hL⟩ := t.exists_leftInverse_of_injective hk
  let Y : Sq := LinearMap.toMatrix' (U.subtype.comp L)
  let P := Y * Nᵀ
  have hN : P * N = N := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (LinearMap.toMatrix' (U.subtype.comp L) * Nᵀ * N).toLin' x = N.toLin' x
    rw [Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply, Matrix.toLin'_toMatrix']
    have h := LinearMap.congr_fun hL (N.mulVecLin.rangeRestrict x)
    exact congrArg U.subtype h
  have hpp : P * Pᵀ = Pᵀ := by
    have eq : Pᵀ = N * Yᵀ := by simp [P]
    rw [eq, ← Matrix.mul_assoc, hN]
  have hsym : Pᵀ = P := by
    have h := congrArg Matrix.transpose hpp
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hpp] at h
    exact h
  have hid : P * P = P := by simpa only [hsym] using hpp
  have hr : P.rank = N.rank := by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_right Y Nᵀ).trans (Matrix.rank_transpose N).le
    · have h := Matrix.rank_mul_le_left P N
      rwa [hN] at h
  have hproj : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hid]
  refine ⟨P,hN,hsym,hid,?_⟩
  rw [← hr, ← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hproj).trace

lemma gram (N : Sq)
    (h01 : ∀ i j, N i j = 0 ∨ N i j = 1)
    (hr : ∀ i, ∑ j, N i j = 3) (hc : ∀ j, ∑ i, N i j = 3)
    (hpair : ∀ i k, i ≠ k → ∑ j, N i j * N k j ≤ 1) :
    let B := N * Nᵀ
    (∀ i, B i i = 3) ∧ (∀ i, ∑ k, B i k = 9) ∧ (∀ i, ∑ k, B i k * B i k ≤ 15) := by
  let B := N * Nᵀ
  have hd (i : I) : B i i = 3 := by
    change (N * Nᵀ) i i = 3
    rw [Matrix.mul_apply, ← hr i]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.transpose_apply]
    rcases h01 i j with e | e <;> simp [e]
  have hs (i : I) : ∑ k, B i k = 9 := by
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, ← Finset.sum_mul, hr]
    norm_num
  refine ⟨hd, hs, ?_⟩
  intro i
  calc
    ∑ k, B i k * B i k ≤ ∑ k, (B i k + if i = k then 6 else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases he : i = k
      · subst k
        norm_num [hd]
      rw [ite_eq_right he, add_zero]
      have hle : B i k ≤ 1 := by
        simpa only [B, Matrix.mul_apply, Matrix.transpose_apply] using hpair i k he
      have hnonneg (u v : I) : 0 ≤ N u v := by
        rcases h01 u v with h | h <;> simp [h]
      have hge : 0 ≤ B i k := by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg i j) (hnonneg k j)
      exact mul_le_of_le_one_right hge hle
    _ = 15 := by
      rw [Finset.sum_add_distrib, hs]
      norm_num

-- Each diagonal entry of the projection is at least 7/9.
lemma lowerBound (N : Sq)
    (h01 : ∀ i j, N i j = 0 ∨ N i j = 1)
    (hr : ∀ i, ∑ j, N i j = 3) (hc : ∀ j, ∑ i, N i j = 3)
    (hpair : ∀ i k, i ≠ k → ∑ j, N i j * N k j ≤ 1) :
    7 ≤ N.rank := by
  obtain ⟨P, hN, hSym, hId, hTr⟩ := projection N
  let B := N * Nᵀ
  obtain ⟨hd, hs, hb⟩ := gram N h01 hr hc hpair
  have hp (i : I) : ∑ j, P i j = 1 := by
    have h : ∑ k, (P * N) i k = 3 := by rw [hN, hr]
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_comm] at h
    simp only [← Finset.mul_sum, hr, ← Finset.sum_mul] at h
    linarith
  have hpp (i : I) : ∑ j, P i j * P i j = P i i := by
    calc
      _ = (P * Pᵀ) i i := by simp only [Matrix.mul_apply, Matrix.transpose_apply]
      _ = P i i := by rw [hSym, hId]
  have hpb (i : I) : ∑ j, P i j * B i j = 3 := by
    calc
      _ = (P * Bᵀ) i i := by simp only [Matrix.mul_apply, Matrix.transpose_apply]
      _ = B i i := by
        rw [show Bᵀ = B by simp [B]]
        unfold B
        rw [← Matrix.mul_assoc, hN]
      _ = 3 := hd i
  have entry (i : I) : 7 / 9 ≤ P i i := by
    have nn : 0 ≤ ∑ j : I, (B i j - 3 * P i j - 2/3)^2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have expand (j : I) : (B i j - 3 * P i j - 2/3)^2 =
        B i j * B i j + 9 * (P i j * P i j) - 6 * (P i j * B i j)
          - (4/3) * B i j + 4 * P i j + 4/9 := by ring
    have s : ∑ j, B i j = 9 := hs i
    have b : ∑ j, B i j * B i j ≤ 15 := hb i
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hpp, hpb, hp, s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at nn
    norm_num [I] at nn
    linarith
  have total : 7 ≤ P.trace := by
    calc
      (7 : ℚ) = ∑ _ : I, (7/9 : ℚ) := by norm_num [I]
      _ ≤ P.trace := Finset.sum_le_sum fun i _ => entry i
  rw [hTr] at total
  exact_mod_cast total

end CubicIncidence

-- Additional theorem. The three parallel classes of lines in F₃² attain the bound.
namespace CubicIncidence

set_option maxHeartbeats 1600000

-- Rows in order are x=b, y=b and x+y=b for b=0,1,2. Columns are lexicographic.
def witness : Sq := Matrix.of ![
  ![1,1,1,0,0,0,0,0,0],
  ![0,0,0,1,1,1,0,0,0],
  ![0,0,0,0,0,0,1,1,1],
  ![1,0,0,1,0,0,1,0,0],
  ![0,1,0,0,1,0,0,1,0],
  ![0,0,1,0,0,1,0,0,1],
  ![1,0,0,0,0,1,0,1,0],
  ![0,1,0,1,0,0,0,0,1],
  ![0,0,1,0,1,0,1,0,0]]

-- It suffices to keep all rows of the first class and two of each remaining class.
def basisRows : Matrix (Fin 7) I ℚ :=
  Matrix.of fun i j => witness (![0,1,2,3,4,6,7] i) j

-- Rows 5 and 8 are each recovered by subtracting two rows from the all-ones row.
def coefficients : Matrix I (Fin 7) ℚ := Matrix.of ![
  ![1,0,0,0,0,0,0],
  ![0,1,0,0,0,0,0],
  ![0,0,1,0,0,0,0],
  ![0,0,0,1,0,0,0],
  ![0,0,0,0,1,0,0],
  ![1,1,1,-1,-1,0,0],
  ![0,0,0,0,0,1,0],
  ![0,0,0,0,0,0,1],
  ![1,1,1,0,0,-1,-1]]

lemma factorWitness : witness = coefficients * basisRows := by
  have h : ∀ ij : I × I, witness ij.1 ij.2 = ∑ k : Fin 7, coefficients ij.1 k * basisRows k ij.2 := by
    decide +kernel
  exact Matrix.ext fun i j => h (i, j)

theorem attainable :
    ∃ N : Sq, (∀ i j, N i j = 0 ∨ N i j = 1) ∧
      (∀ i, ∑ j, N i j = 3) ∧ (∀ j, ∑ i, N i j = 3) ∧
      (∀ i k, i ≠ k → ∑ j, N i j * N k j ≤ 1) ∧ N.rank = 7 := by
  have binary : ∀ ij : I × I, witness ij.1 ij.2 = 0 ∨ witness ij.1 ij.2 = 1 := by decide +kernel
  have h01 (i j : I) : witness i j = 0 ∨ witness i j = 1 := binary (i, j)
  have hr : ∀ i, ∑ j, witness i j = 3 := by decide +kernel
  have hc : ∀ j, ∑ i, witness i j = 3 := by decide +kernel
  have hpair : ∀ i k, i ≠ k → ∑ j, witness i j * witness k j ≤ 1 := by
    decide +kernel
  refine ⟨witness, h01, hr, hc, hpair, le_antisymm ?_ (lowerBound witness h01 hr hc hpair)⟩
  calc
    witness.rank = (coefficients * basisRows).rank := congrArg Matrix.rank factorWitness
    _ ≤ coefficients.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 7) := Matrix.rank_le_card_width _
    _ = 7 := by simp

end CubicIncidence
