import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

private def formPSD {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, M u v = M v u) ∧ ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j

private abbrev cyc (n : ℕ) [NeZero n] : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n => j = i + 1)

private theorem scaleSum {n : ℕ} (a : ℝ) (f : Fin n → ℝ) :
    (∑ i, a * f i) = a * ∑ i, f i := by rw [Finset.mul_sum]

private theorem sqSum {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, ∑ j, f i * f j) = (∑ i, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem shiftSum {n : ℕ} [NeZero n] (f : Fin n → ℝ) (a : Fin n) :
    (∑ i, f (i + a)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem psdPair {n : ℕ} (M N : Fin n → Fin n → ℝ)
    (hM : formPSD M) (hN : formPSD N) : 0 ≤ ∑ i, ∑ j, M i j * N i j := by
  have h : (Matrix.of M).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply Matrix.ext
      intro i j
      simpa [Matrix.conjTranspose_apply] using hM.1 j i
    · intro x
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hM.2 x
  obtain ⟨k, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  have he (i j : Fin n) : M i j = ∑ t, v t i * v t j := by
    change (Matrix.of M) i j = _
    rw [hv, Matrix.sum_apply]
    simp [Matrix.vecMulVec]
  have inner (i j : Fin n) : M i j * N i j = ∑ t, v t i * N i j * v t j := by
    rw [he, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp_rw [inner]
  calc
    _ ≤ ∑ t, ∑ i, ∑ j, v t i * N i j * v t j :=
      Finset.sum_nonneg fun t _ => hN.2 (v t)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

private theorem weakDual {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ)
    (W X : Fin n → Fin n → ℝ)
    (hw : formPSD W) (ht : ∑ i, W i i = 1)
    (hz : ∀ i j, G.Adj i j → W i j = 0)
    (hx : formPSD X) (hd : ∀ i, X i i = s - 1)
    (hn : ∀ i j, i ≠ j → ¬G.Adj i j → X i j = -1) :
    (∑ i, ∑ j, W i j) ≤ s := by
  have prod (i j : Fin n) : W i j * X i j =
      (if i = j then W i i * s else 0) - W i j := by
    by_cases he : i = j
    · subst j
      simp [hd, mul_sub]
    · by_cases ha : G.Adj i j
      · simp [he, hz i j ha]
      · simp [he, hn i j he ha]
  have pos := psdPair W X hw hx
  simp_rw [prod] at pos
  simpa [Finset.sum_sub_distrib, ← Finset.sum_mul, ht, sub_nonneg] using pos

private theorem divideSum {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, f i / a) = (∑ i, f i) / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem subShift {n : ℕ} [NeZero n] (f : Fin n → ℝ) (a : Fin n) :
    (∑ i, f (i - a)) = ∑ i, f i := by
  simpa only [sub_eq_add_neg] using shiftSum f (-a)

private theorem tripleSquare {n : ℕ} (v : Fin n → Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, v k i * v k j := by
  have hs (k : Fin n) : 0 ≤ ∑ i, ∑ j, v k i * v k j := by
    rw [sqSum]
    exact sq_nonneg _
  calc
    0 ≤ ∑ k, ∑ i, ∑ j, v k i * v k j := Finset.sum_nonneg fun k _ => hs k
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

-- Cyclic translates of the bottom eigenvector supply a Gram matrix.
private theorem primal {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    (v : Fin n → ℝ) (hne : ∃ i, v i ≠ 0)
    (he : ∀ i : Fin n, 2 * r * v i + v (i+1) + v (i-1) = 0) :
    ∃ W : Fin n → Fin n → ℝ, formPSD W ∧ (∑ i, W i i) = 1 ∧
      (∀ i j, (cyc n).Adj i j → W i j = 0) ∧
      (∑ i, ∑ j, W i j) = (n : ℝ) * r / (1+r) := by
  let s := ∑ i, (v i)^2
  let C := fun i j : Fin n => ∑ k, v (k+i) * v (k+j)
  let D := (n : ℝ) * (1+r) * s
  let W := fun i j : Fin n => (r*s + C i j)/D
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : 0 < s := by
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hd : 0 < D := mul_pos (mul_pos hn (by linarith)) hs
  have hz : ∑ i, v i = 0 := by
    have he' : (∑ i, (2*r*v i + v (i+1) + v (i-1))) = 0 :=
      Finset.sum_eq_zero fun i _ => he i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      shiftSum v 1, subShift v 1] at he'
    apply (mul_eq_zero.mp (show (2*r+2) * (∑ i, v i) = 0 by
      linear_combination he')).resolve_left
    linarith
  have hc (i : Fin n) : C i i = s := by
    simp only [C, s, sq]
    exact shiftSum (fun k => v k * v k) i
  have ht : (∑ i, v i * v (i+1)) = -r*s := by
    have hb : (∑ i, v i * v (i-1)) = ∑ i, v i * v (i+1) := by
      simpa only [sub_add_cancel, mul_comm] using subShift (fun k => v k * v (k+1)) 1
    have hE : (∑ i, (2*r*(v i)^2 + v i*v (i+1) + v i*v (i-1))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      linear_combination v i * he i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hb] at hE
    unfold s
    linear_combination hE / 2
  have adj (i : Fin n) : W i (i+1) = 0 := by
    have hg : C i (i+1) = -r*s := by
      unfold C
      rw [← ht]
      simpa only [add_assoc] using shiftSum (fun k => v k * v (k+1)) i
    simp [W, hg, neg_mul]
  have symm (i j : Fin n) : W i j = W j i := by
    simp only [W, C, mul_comm]
  refine ⟨W, ⟨symm, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    have term (i j : Fin n) :
        x i * W i j * x j =
        (r*s*(x i*x j) + ∑ k, (x i * v (k+i)) * (x j * v (k+j))) / D := by
      simp only [W, C, ← mul_div_assoc, div_mul_eq_mul_div, mul_add, add_mul,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      apply congrArg₂ (· + ·)
      · ring
      · apply Finset.sum_congr rfl
        intro k _
        ring
    simp_rw [term]
    simp only [divideSum, Finset.sum_add_distrib, scaleSum (r*s)]
    apply div_nonneg _ hd.le
    apply add_nonneg
    · rw [sqSum]
      exact mul_nonneg (mul_nonneg hr.le hs.le) (sq_nonneg _)
    · exact tripleSquare (fun k i => x i * v (k+i))
  · simp only [W, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_eq_iff hd.ne']
    unfold D
    ring
  · intro i j ha
    rcases ha.2 with h | h
    · rw [h, adj]
    · rw [symm, h, adj]
  · have row (i : Fin n) : ∑ j, C i j = 0 := by
      unfold C
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [← Finset.mul_sum]
      have sh : (∑ j, v (k+j)) = 0 := by simpa only [add_comm k, hz] using shiftSum v k
      rw [sh, mul_zero]
    simp only [W, divideSum, Finset.sum_add_distrib, row, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_eq_div_iff hd.ne' (show 1+r ≠ 0 by linarith)]
    unfold D
    ring

-- Each vertex has two different neighbors even when n = 3.
private theorem neighbors {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, if (cyc n).Adj i j then f j else 0) = f (i+1) + f (i-1) := by
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnz : (1 : Fin n) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    rw [h1, Fin.val_zero] at h
    omega
  have he : (1 : Fin n) + 1 ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt (show 1 + 1 < n by omega), Fin.val_zero] at h
    omega
  have hne : i+1 ≠ i-1 := by
    intro e
    exact he (add_eq_left.mp (by rw [← add_assoc, e, sub_add_cancel]))
  have plus : i ≠ i+1 := fun e => hnz (add_eq_left.mp e.symm)
  have minus : i ≠ i-1 := fun e => hnz (add_eq_left.mp (sub_eq_iff_eq_add.mp e.symm).symm)
  have eq (j : Fin n) : (if (cyc n).Adj i j then f j else 0) =
      (if j = i+1 then f j else 0) + (if j = i-1 then f j else 0) := by
    have ha : (cyc n).Adj i j ↔ j = i+1 ∨ j = i-1 := by
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr (sub_eq_iff_eq_add.mpr h).symm
      · rintro (h | h)
        · exact ⟨by rw [h]; exact plus, Or.inl h⟩
        · exact ⟨by rw [h]; exact minus, Or.inr (sub_eq_iff_eq_add.mp h.symm)⟩
    simp only [ha]
    by_cases h : j = i+1
    · simp [h, hne]
    · simp [h]
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  simp

private theorem edgeSum {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (∑ j, if (cyc n).Adj i j then (1 : ℝ) else 0) = 2 := by
  simpa only [one_add_one_eq_two] using neighbors hn i (fun _ => 1)

private theorem center {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t)
    (M : Fin n → Fin n → ℝ) (hm : formPSD M)
    (row : ∀ i, ∑ j, M i j = t) :
    formPSD (fun i j => (n : ℝ) / t * M i j - 1) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro i j
    simp only [hm.1 i j]
  intro x
  let s := ∑ i, x i
  let d := s / n
  have left : (∑ i, ∑ j, x i * M i j) = s*t := by
    simp only [← Finset.mul_sum, row]
    exact (Finset.sum_mul _ _ _).symm
  have right : (∑ i, ∑ j, x j * M i j) = s*t := by
    rw [Finset.sum_comm]
    apply Eq.trans _ left
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hm.1 j i]
  have all : (∑ i, ∑ j, M i j) = (n:ℝ)*t := by simp [row]
  have term (i j : Fin n) : (x i - d) * M i j * (x j - d) =
      x i * M i j * x j - d * (x i * M i j) - d * (x j * M i j) + d^2 * M i j := by ring
  have shift : 0 ≤ (n : ℝ)/t * (∑ i, ∑ j, (x i - d)*M i j*(x j - d)) :=
    mul_nonneg (div_nonneg hn.le ht.le) (hm.2 (fun i => x i - d))
  simp_rw [term] at shift
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, scaleSum d, scaleSum (d^2),
    left, right, all] at shift
  have eval (i j : Fin n) : x i * ((n : ℝ)/t * M i j - 1) * x j =
      (n : ℝ)/t * (x i * M i j * x j) - x i * x j := by ring
  simp_rw [eval]
  simp only [Finset.sum_sub_distrib, scaleSum ((n:ℝ)/t), sqSum]
  refine le_trans shift (le_of_eq ?_)
  unfold d s
  field_simp
  ring

private theorem dual {n : ℕ} [NeZero n] (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    (pos : ∀ x : Fin n → ℝ, 0 ≤ 2*r*(∑ i, x i ^ 2) +
      ∑ i, ∑ j, if (cyc n).Adj i j then x i * x j else 0) :
    ∃ X : Fin n → Fin n → ℝ, formPSD X ∧
      (∀ i, X i i = (n:ℝ)*r / (1+r) - 1) ∧
      (∀ i j, i ≠ j → ¬ (cyc n).Adj i j → X i j = -1) := by
  let M := fun i j : Fin n =>
    (if i = j then 2*r else 0) + (if (cyc n).Adj i j then (1:ℝ) else 0)
  have ht : 0 < 2*r+2 := by linarith
  have row : ∀ i, ∑ j, M i j = 2*r+2 := by
    intro i
    unfold M
    rw [Finset.sum_add_distrib, edgeSum hn i]
    simp
  have hm : formPSD M := by
    constructor
    · intro i j
      unfold M
      simp only [eq_comm (a := i) (b := j), (cyc n).adj_comm (u := i) (v := j)]
    intro x
    have ex (i j : Fin n) : x i * M i j * x j =
        (if i = j then 2*r*(x i)^2 else 0) +
        (if (cyc n).Adj i j then x i * x j else 0) := by
      by_cases h : i = j
      · subst j
        simp [M]
        ring
      · by_cases ha : (cyc n).Adj i j <;>
          simp only [M, h, ha, ite_false, ite_true, zero_add, mul_one, mul_zero, zero_mul]
    simp_rw [ex]
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using pos x
  refine ⟨_, center ht M hm row, ?_, ?_⟩
  · intro i
    simp [M]
    field_simp
    ring
  · intro i j h hn'
    simp only [M, h, hn', ite_false, add_zero, mul_zero, zero_sub]

private theorem fiveForm (l : ℝ) (hp : 1 < l) (hl : l^2 = l+1)
    (a b c d e : ℝ) :
    0 ≤ l*(a^2+b^2+c^2+d^2+e^2) + 2*(a*b+b*c+c*d+d*e+e*a) := by
  let S := a+b+c+d+e
  let z := fun x y w : ℝ => 5*(l*x + y + w) - (l+2)*S
  have cert : 25*(2*l-1) *
      (l*(a^2+b^2+c^2+d^2+e^2)+2*(a*b+b*c+c*d+d*e+e*a)) =
      (z a e b)^2 + (z b a c)^2 + (z c b d)^2 + (z d c e)^2 + (z e d a)^2 + 25*l*S^2 := by
    dsimp only [z, S]
    linear_combination (25*(a^2+b^2+c^2+d^2+e^2)+5*(a+b+c+d+e)^2) * hl
  apply nonneg_of_mul_nonneg_right _ (show 0 < 25*(2*l-1) by linarith)
  rw [cert]
  have h : 0 < l := by linarith
  positivity

private theorem sum5 (f : Fin 5 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  norm_num [Fin.sum_univ_succ]
  ring

private theorem fiveCases (l : ℝ) (hp : 1 < l) (hl : l^2 = l+1) :
    (0 < l/2) ∧ ((5:ℝ) * (l/2) / (1 + l/2)) ^ 2 = 5 ∧
    (∀ x : Fin 5 → ℝ, 0 ≤ 2*(l/2)*(∑ i, x i^2) +
      ∑ i, ∑ j, if (cyc 5).Adj i j then x i * x j else 0) ∧
    (∃ v : Fin 5 → ℝ, (∃ i, v i ≠ 0) ∧
      ∀ i : Fin 5, 2*(l/2)*v i + v (i+1) + v (i-1) = 0) := by
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [div_pow, div_eq_iff (pow_ne_zero 2 (show (1:ℝ)+l/2 ≠ 0 by linarith))]
    linear_combination 5 * hl
  · intro x
    have edge (i : Fin 5) : (∑ j, if (cyc 5).Adj i j then x i*x j else 0) =
        x i*x (i+1) + x i*x (i-1) := neighbors (by decide) i (fun j => x i*x j)
    simp_rw [edge]
    rw [sum5, sum5]
    change 0 ≤ 2*(l/2)*(x 0^2+x 1^2+x 2^2+x 3^2+x 4^2) +
      ((x 0*x 1 + x 0*x 4) + (x 1*x 2 + x 1*x 0) + (x 2*x 3 + x 2*x 1) +
        (x 3*x 4 + x 3*x 2) + (x 4*x 0 + x 4*x 3))
    linear_combination fiveForm l hp hl (x 0) (x 1) (x 2) (x 3) (x 4)
  · refine ⟨![2,-l,l-1,l-1,-l], ⟨0, ?_⟩, ?_⟩
    · change (2:ℝ) ≠ 0
      norm_num
    · intro i
      fin_cases i
      · change 2*(l/2)*2 + -l + -l = 0
        ring
      · change 2*(l/2)*(-l) + (l-1) + 2 = 0
        linear_combination -hl
      · change 2*(l/2)*(l-1) + (l-1) + -l = 0
        linear_combination hl
      · change 2*(l/2)*(l-1) + -l + (l-1) = 0
        linear_combination hl
      · change 2*(l/2)*(-l) + 2 + (l-1) = 0
        linear_combination -hl

end

theorem OG.S97bb8ce26c8a1e81c7c7a14a1080d0b3 : open Classical in
let PSD : (n : ℕ) → (Fin n → Fin n → ℝ) → Prop :=
  fun n M => (∀ u v, M u v = M v u) ∧
    ∀ x : Fin n → ℝ, 0 ≤ Finset.sum Finset.univ (fun u => Finset.sum Finset.univ (fun v => x u * M u v * x v))
(∀ (m : ℕ) (r : ℝ), 1 ≤ m → 0 < r →
  let n : ℕ := 2 * m + 1
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun i j : Fin n => j = i + 1)
  (∀ x : Fin n → ℝ,
    0 ≤ 2 * r * Finset.sum Finset.univ (fun i => x i ^ 2) +
      Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => if G.Adj i j then x i * x j else 0))) →
  (∃ v : Fin n → ℝ, (∃ i, v i ≠ 0) ∧ ∀ i : Fin n, 2 * r * v i + v (i + 1) + v (i - 1) = 0) →
  let θ : ℝ := (n : ℝ) * r / (1 + r)
  (∃ W : Fin n → Fin n → ℝ,
    PSD n W ∧
    Finset.sum Finset.univ (fun u => W u u) = 1 ∧
    (∀ u v, G.Adj u v → W u v = 0) ∧
    Finset.sum Finset.univ (fun u => Finset.sum Finset.univ (fun v => W u v)) = θ) ∧
  (∃ X : Fin n → Fin n → ℝ,
    PSD n X ∧
    (∀ u, X u u = θ - 1) ∧
    (∀ u v, u ≠ v → ¬ G.Adj u v → X u v = -1)) ∧
  (∀ (θ' : ℝ) (W X : Fin n → Fin n → ℝ),
    PSD n W → Finset.sum Finset.univ (fun u => W u u) = 1 → (∀ u v, G.Adj u v → W u v = 0) →
    PSD n X → (∀ u, X u u = θ' - 1) → (∀ u v, u ≠ v → ¬ G.Adj u v → X u v = -1) →
    Finset.sum Finset.univ (fun u => Finset.sum Finset.univ (fun v => W u v)) ≤ θ')) ∧
(let G5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun i j : Fin 5 => j = i + 1)
  ∃ r : ℝ, 0 < r ∧ ((5 : ℝ) * r / (1 + r)) ^ 2 = 5 ∧
    (∀ x : Fin 5 → ℝ,
      0 ≤ 2 * r * Finset.sum Finset.univ (fun i => x i ^ 2) +
        Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => if G5.Adj i j then x i * x j else 0))) ∧
    (∃ v : Fin 5 → ℝ, (∃ i, v i ≠ 0) ∧ ∀ i : Fin 5, 2 * r * v i + v (i + 1) + v (i - 1) = 0)) := by
  dsimp only
  constructor
  · rintro m r hm hr H ⟨v, hv, he⟩
    exact ⟨primal hr v hv he, dual (n := 2*m+1) (by omega) hr H,
      weakDual (cyc (2*m+1))⟩
  · let l := (1 + Real.sqrt 5) / 2
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : 1 < l := by
      dsimp only [l]
      nlinarith [Real.sqrt_nonneg 5]
    have hl : l ^ 2 = l + 1 := by
      dsimp only [l]
      linear_combination hs / 4
    exact ⟨l / 2, fiveCases l hp hl⟩
