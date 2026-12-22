import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Dirichlet energy of shared indices under two errors.

One distinguished leg and K remaining legs. Entries are scaled by B = 2^b.
The comparison error divisible by 2^q is absorbed into 2B times an integer
in these scaled units. All ranks below are ordinary ranks over the integers.
-/

open Finset Matrix
noncomputable section
namespace SharedEnergy
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- A nonzero diagonal strictly between 0 and 2B survives even when the
remaining matrix contains arbitrary multiples of 2B. -/
theorem pivot_det (b : ℕ) (d : I → ℤ) (G : Matrix I I ℤ)
    (hd : ∀ i, 0 < d i ∧ d i < 2^(b+1)) :
    (diagonal d - (2^(b+1) : ℤ) • G).det ≠ 0 := by
  let M := diagonal d - (2^(b+1) : ℤ) • G
  have evenKer (x : I → ℤ) (hx : M *ᵥ x = 0) (i : I) : (2 : ℤ) ∣ x i := by
    have he := congrFun hx i
    simp only [M, Matrix.sub_mulVec, mulVec_diagonal, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at he
    by_contra hn
    have hdiv := Int.prime_two.pow_dvd_of_dvd_mul_right (b+1) hn
      (show (2:ℤ)^(b+1) ∣ d i * x i from ⟨_, he⟩)
    exact (not_le.mpr (hd i).2) (Int.le_of_dvd (hd i).1 hdiv)
  have powers (n : ℕ) (x : I → ℤ) (hx : M *ᵥ x = 0) (i : I) : (2:ℤ)^n ∣ x i := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      choose y hy using evenKer x hx
      have he : x = (2:ℤ) • y := funext hy
      rw [he, Matrix.mulVec_smul] at hx
      have hker : M *ᵥ y = 0 := by
        funext j
        have hh := congrFun hx j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh ⊢
        omega
      rw [hy, pow_succ']
      exact mul_dvd_mul_left _ (ih y hker)
  intro h
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hx
  funext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (powers (x i).natAbs x hx0 i)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

/-- Low is any collection of the lightest weights, allowing ties. -/
def Light (w : I → ℝ) (L : Finset I) : Prop :=
  ∀ i ∈ L, ∀ j ∉ L, w i ≤ w j

omit [Fintype I] in
theorem light_sum_le {w : I → ℝ} {L S : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) (hcard : L.card ≤ S.card) :
    ∑ i ∈ L, w i ≤ ∑ i ∈ S, w i := by
  have aux : ∑ i ∈ L \ S, w i ≤ ∑ i ∈ S \ L, w i := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(L \ S) ≤ Fintype.card ↥(S \ L) by
        simpa only [Fintype.card_coe] using (Finset.card_sdiff_le_card_sdiff_iff.mpr hcard))
    let g : ↥(L \ S) → I := fun i => (f i).val
    have hi : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
    rw [← Finset.sum_attach]
    apply le_trans (b := ∑ i ∈ (L \ S).attach, w (g i))
    · exact sum_le_sum fun i _ => hl i.val (mem_sdiff.mp i.property).1 (g i)
        (mem_sdiff.mp (f i).property).2
    rw [← sum_image hi.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
    intro i hi'
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi'
    exact (f a).property
  have a := sum_sdiff (f := w) (show L ∩ S ⊆ L from inter_subset_left)
  have c := sum_sdiff (f := w) (show L ∩ S ⊆ S from inter_subset_right)
  have a' : L \ (L ∩ S) = L \ S := by ext; simp
  have c' : S \ (L ∩ S) = S \ L := by ext; simp
  rw [a'] at a
  rw [c'] at c
  linarith

/-- The two-label restriction for a cut: the first leg has label i.
Legs in s have label j; all other legs have label i. -/
def pattern (s : Finset K) (i j : I) : K → I := fun a => if a ∈ s then j else i

def test (Z : I → (K → I) → ℤ) (s : Finset K) : Matrix I I ℤ :=
  Matrix.of fun i j => Z i (pattern s i j)

def diagonalWord (i : I) : K → I := fun _ => i

def cost (w : I → ℝ) (A : I → (K → I) → ℤ) : ℝ :=
  ∑ i, w i * ∑ y, (A i y : ℝ)^2

/-- Scaled comparison on the entire tensor. -/
def Compare (b : ℕ) (Z G A : I → (K → I) → ℤ) : Prop :=
  ∀ i y, Z i y = (if y = diagonalWord i then (2:ℤ)^b else 0)
    - (2:ℤ)^(b+1) * G i y - A i y

def Hit (b : ℕ) (A : I → (K → I) → ℤ) (s : Finset K) (i : I) : Prop :=
  (2:ℤ)^b ≤ |A i (diagonalWord i)| ∨ ∃ j, j ≠ i ∧ A i (pattern s i j) ≠ 0

open scoped Classical in
def hits (b : ℕ) (A : I → (K → I) → ℤ) (s : Finset K) : Finset I :=
  univ.filter (Hit b A s)

theorem hit_card {Z G A : I → (K → I) → ℤ} {b : ℕ} (hc : Compare b Z G A)
    {s : Finset K} (hs : s.Nonempty) :
    Fintype.card I - (test Z s).rank ≤ (hits b A s).card := by
  classical
  let U := (hits b A s)ᶜ
  have clean (i : ↥U) : ¬ Hit b A s i.val := by
    simpa [U, hits] using i.property
  let d : ↥U → ℤ := fun i => 2^b - A i.val (diagonalWord i.val)
  have hd (i : ↥U) : 0 < d i ∧ d i < 2^(b+1) := by
    have ha := abs_lt.mp (lt_of_not_ge (fun h => clean i (.inl h)))
    dsimp [d]
    rw [pow_succ]
    omega
  let f : ↥U → I := Subtype.val
  have he : (test Z s).submatrix f f =
      diagonal d - (2^(b+1) : ℤ) • (test G s).submatrix f f := by
    ext i j
    simp only [submatrix_apply, test, of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hc]
    by_cases h : i = j
    · subst j
      have hp : pattern s (f i) (f i) = diagonalWord (f i) := by
        funext a; simp [pattern, diagonalWord]
      rw [hp, if_pos rfl, diagonal_apply_eq]
      dsimp [d, f]
      ring
    · have hn : f j ≠ f i := fun e => h (Subtype.ext e.symm)
      have hp : pattern s (f i) (f j) ≠ diagonalWord (f i) := by
        obtain ⟨a, ha⟩ := hs
        intro e
        exact hn (by simpa [pattern, diagonalWord, ha] using congrFun e a)
      have hz : A (f i) (pattern s (f i) (f j)) = 0 := by
        by_contra h'
        exact clean i (.inr ⟨_, hn, h'⟩)
      rw [if_neg hp, diagonal_apply_ne _ h, hz, sub_zero]
  have hr := (test Z s).rank_submatrix_le f f
  rw [he, Matrix.rank_of_det_ne_zero (pivot_det b d _ hd), Fintype.card_coe] at hr
  dsimp [U] at hr
  rw [card_compl] at hr
  omega


/-- With a small diagonal error, each cut that hits row i needs a
different nonzero coefficient. With a large one the diagonal pays for
up to 4^b cuts. -/
theorem charge (b : ℕ) (A : I → (K → I) → ℤ) (i : I)
    (C : Finset (Finset K)) (ht : C.card ≤ 4^b) :
    (∑ s ∈ C, if i ∈ hits b A s then (1:ℝ) else 0) ≤ ∑ y, (A i y : ℝ)^2 := by
  classical
  rw [sum_boole]
  let D := C.filter fun s => i ∈ hits b A s
  change (D.card : ℝ) ≤ _
  by_cases h : (2:ℤ)^b ≤ |A i (diagonalWord i)|
  · have h1 : D.card ≤ 4^b := (card_filter_le _ _).trans ht
    have h2 : (4:ℤ)^b ≤ A i (diagonalWord i) ^ 2 := by
      have he : (4:ℤ)^b = ((2:ℤ)^b)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [he, ← sq_abs (A i (diagonalWord i))]
      exact pow_le_pow_left₀ (by positivity) h 2
    apply le_trans _ (single_le_sum (f := fun y => (A i y : ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (diagonalWord i)))
    exact_mod_cast le_trans (show (D.card:ℤ) ≤ (4:ℤ)^b by exact_mod_cast h1) h2
  have he (s : ↥D) : ∃ j, j ≠ i ∧ A i (pattern s.val i j) ≠ 0 := by
    have hmem := (mem_filter.mp s.property).2
    have hhit : Hit b A s.val i := (mem_filter.mp hmem).2
    exact hhit.resolve_left h
  choose j hj using he
  let g : ↥D → (K → I) := fun s => pattern s.val i (j s)
  have hg : Function.Injective g := by
    intro s t hst
    apply Subtype.ext
    ext a
    have eq := congrFun hst a
    constructor
    · intro ha
      by_contra hb
      exact (hj s).1 (by simpa [g, pattern, ha, hb] using eq)
    · intro hb
      by_contra ha
      exact (hj t).1 (by simpa [g, pattern, ha, hb] using eq.symm)
  have hcard : (univ.image g).card = D.card := by
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]
  calc
    _ = ∑ _y ∈ univ.image g, (1:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hcard]
    _ ≤ ∑ y ∈ univ.image g, (A i y : ℝ)^2 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨s, _, rfl⟩ := mem_image.mp hy
      have hn : A i (g s) ≠ 0 := (hj s).2
      have hh : (1:ℤ) ≤ A i (g s) ^ 2 := by
        have hp := sq_pos_of_ne_zero hn
        omega
      exact_mod_cast hh
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

/-- The cut family may be any collection of distinct nonempty subsets.
The rank hypothesis concerns just the two-label submatrices. -/
theorem family_bound {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) {Z G A : I → (K → I) → ℤ} {b : ℕ} (hc : Compare b Z G A)
    (C : Finset (Finset K)) (ht : C.card ≤ 4^b) (hs : ∀ s ∈ C, s.Nonempty)
    (hr : ∀ s ∈ C, (test Z s).rank ≤ Fintype.card I - L.card) :
    (C.card:ℝ) * (∑ i ∈ L, w i) ≤ cost w A := by
  classical
  have h (s : Finset K) (hsc : s ∈ C) : ∑ i ∈ L, w i ≤ ∑ i ∈ hits b A s, w i := by
    apply light_sum_le hw hl
    have ht' := hit_card hc (hs s hsc)
    have ht'' := hr s hsc
    have := L.card_le_univ
    omega
  calc
    _ = ∑ _s ∈ C, ∑ i ∈ L, w i := by simp
    _ ≤ ∑ s ∈ C, ∑ i ∈ hits b A s, w i := sum_le_sum h
    _ = ∑ i, w i * (∑ s ∈ C, if i ∈ hits b A s then (1:ℝ) else 0) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm (s := univ)]
      exact sum_congr rfl fun s _ => by rw [← sum_filter]; simp
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (charge b A i C ht) (hw i)

def factor (m b : ℕ) : ℕ := min (2^m - 1) (4^b)

/-- Main finite inequality. K indexes the legs other than the first. -/
theorem all_cuts {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) {Z G A : I → (K → I) → ℤ} {b : ℕ} (hc : Compare b Z G A)
    (hr : ∀ s : Finset K, s.Nonempty → (test Z s).rank ≤ Fintype.card I - L.card) :
    (factor (Fintype.card K) b : ℝ) * (∑ i ∈ L, w i) ≤ cost w A := by
  classical
  let F : Finset (Finset K) := univ.erase ∅
  have hF : F.card = 2^(Fintype.card K) - 1 := by
    rw [show F = univ.erase ∅ from rfl, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_finset]
  obtain ⟨C, hC, he⟩ := exists_subset_card_eq
    (show factor (Fintype.card K) b ≤ F.card by rw [hF]; exact min_le_left _ _)
  have hs (s) (h : s ∈ C) := nonempty_iff_ne_empty.mpr (mem_erase.mp (hC h)).1
  rw [← he]
  exact family_bound hw hl hc C (he.le.trans (min_le_right _ _)) hs fun s h => hr s (hs s h)


/-- The full congruence condition for the actual modulus 2^q. -/
def Model (b q : ℕ) (Z G A : I → (K → I) → ℤ) : Prop :=
  ∀ i y, Z i y = (if y = diagonalWord i then (2:ℤ)^b else 0)
    - (2:ℤ)^(b+q) * G i y - A i y

def admissible (b q : ℕ) (L : Finset I) (A : I → (K → I) → ℤ) : Prop :=
  ∃ Z G, Model b q Z G A ∧
    ∀ s : Finset K, s.Nonempty → (test Z s).rank ≤ Fintype.card I - L.card

def energy (w : I → ℝ) (b : ℕ) (A : I → (K → I) → ℤ) :=
  cost w A / (4:ℝ)^b

theorem lower {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) {A : I → (K → I) → ℤ} {b q : ℕ} (hq : 1 ≤ q)
    (ha : admissible b q L A) :
    (factor (Fintype.card K) b : ℝ) / (4:ℝ)^b * (∑ i ∈ L, w i) ≤ energy w b A := by
  obtain ⟨Z, G, hc, hr⟩ := ha
  have he : Compare b Z (fun i y => 2^(q-1) * G i y) A := by
    intro i y
    rw [hc, ← mul_assoc, ← pow_add, show b+1+(q-1) = b+q by omega]
  rw [energy, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (all_cuts hw hl he hr) (by positivity)

/-- This separates the finite theorem from the spectral input. A lower
bound D on the sum of the lowest eigenvalues may be substituted here. -/
theorem spectral_transfer {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) {A : I → (K → I) → ℤ} {b q : ℕ} (hq : 1 ≤ q)
    (ha : admissible b q L A) {D : ℝ} (hs : D ≤ ∑ i ∈ L, w i) :
    (factor (Fintype.card K) b : ℝ) / (4:ℝ)^b * D ≤ energy w b A :=
  le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) (lower hw hl hq ha)

/-- Deleting the light labels works with every modulus. -/
theorem deletion (w : I → ℝ) (L : Finset I) (b q : ℕ) :
    ∃ A : I → (K → I) → ℤ, admissible b q L A ∧ energy w b A = ∑ i ∈ L, w i := by
  let A : I → (K → I) → ℤ := fun i y =>
    if i ∈ L then (if y = diagonalWord i then 2^b else 0) else 0
  let Z : I → (K → I) → ℤ := fun i y =>
    if i ∈ L then 0 else (if y = diagonalWord i then 2^b else 0)
  refine ⟨A, ⟨Z, 0, ?_, ?_⟩, ?_⟩
  · intro i y
    by_cases h : i ∈ L <;> simp [Z, A, h]
  · intro s _
    rw [← card_compl]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have h : i ∈ L := by simpa using hi
    funext j
    simp [Matrix.row, test, Z, h]
  · have he : ((2:ℝ)^b)^2 = (4:ℝ)^b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [energy, div_eq_iff (by positivity), cost, Finset.sum_mul]
    calc
      _ = ∑ i, if i ∈ L then w i * (4:ℝ)^b else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ L
        · rw [if_pos h, Fintype.sum_eq_single (diagonalWord i)]
          · simp [A, h, he]
          · intro y hy
            simp [A, h, hy]
        · simp [A, h]
      _ = _ := by rw [← sum_filter]; simp

theorem saturation {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) {b q : ℕ} (hq : 1 ≤ q)
    (hm : 4^b ≤ 2^(Fintype.card K) - 1) :
    IsLeast {e : ℝ | ∃ A : I → (K → I) → ℤ, admissible b q L A ∧ energy w b A = e}
      (∑ i ∈ L, w i) := by
  refine ⟨deletion w L b q, ?_⟩
  rintro _ ⟨A, ha, rfl⟩
  have hlb := lower hw hl hq ha
  have hn : (4:ℝ)^b ≠ 0 := by positivity
  simpa [factor, min_eq_right hm, div_self hn] using hlb


/-- Pair every light label with a different retained label. In a pair
the scaled matrix has rows (B,1) and (B^2,B). -/
theorem pair_construction (w : I → ℝ) (L : Finset I) {b q : ℕ} (hqb : q ≤ b)
    (hk : L.card ≤ Fintype.card I - L.card) :
    ∃ A : I → (Unit → I) → ℤ, admissible b q L A ∧
      energy w b A = (1:ℝ) / 4^b * ∑ i ∈ L, w i := by
  classical
  let H := Lᶜ
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥L ≤ Fintype.card ↥H by
      rw [Fintype.card_coe, Fintype.card_coe, show H = Lᶜ from rfl, card_compl]; exact hk)
  let tag (i : I) : ↥H := if h : i ∈ L then f ⟨i,h⟩ else ⟨i, mem_compl.mpr h⟩
  have high (i : I) (h : i ∉ L) : (tag i).val = i := by simp [tag,h]
  have out (i : I) : (tag i).val ∉ L := mem_compl.mp (tag i).property
  have loweq (i j : I) (hi : i ∈ L) (hj : j ∈ L) : tag i = tag j ↔ j = i := by
    simp [tag, hi, hj, eq_comm]
  have higheq (i j : I) (hi : i ∉ L) (hj : j ∉ L) : tag i = tag j ↔ j = i := by
    rw [← Subtype.val_inj, high i hi, high j hj, eq_comm]
  have mixeq (i j : I) (hj : j ∉ L) : tag i = tag j ↔ j = (tag i).val := by
    rw [← Subtype.val_inj, high j hj, eq_comm]
  let B : ℤ := 2^b
  let u (i : I) : ℤ := if i ∈ L then 1 else B
  let v (j : I) : ℤ := if j ∈ L then B else 1
  let Z : I → (Unit → I) → ℤ := fun i y =>
    if tag i = tag (y ()) then u i * v (y ()) else 0
  let A : I → (Unit → I) → ℤ := fun i y =>
    if i ∈ L then (if y = diagonalWord (tag i).val then -1 else 0) else 0
  let G : I → (Unit → I) → ℤ := fun i y =>
    if i ∉ L ∧ y () ∈ L ∧ tag i = tag (y ()) then -(2^(b-q)) else 0
  refine ⟨A, ⟨Z, G, ?_, ?_⟩, ?_⟩
  · intro i y
    have hcomp : B * B = (2:ℤ)^(b+q) * 2^(b-q) := by
      dsimp [B]
      rw [← pow_add, ← pow_add, show b+q+(b-q) = b+b by omega]
    have hy : ∀ j, y = diagonalWord j ↔ y () = j := by
      intro j
      exact ⟨fun h => congrFun h (), fun h => funext fun a => by cases a; exact h⟩
    by_cases hi : i ∈ L <;> by_cases hj : y () ∈ L
    · have hn : y () ≠ (tag i).val := fun e => out i (e ▸ hj)
      simp [Z, u, v, G, A, hi, hj, hy, hn, loweq i _ hi hj, B]
    · have hn : y () ≠ i := fun e => hj (e.symm ▸ hi)
      simp [Z, u, v, G, A, hi, hj, hy, hn, mixeq i _ hj]
      split <;> norm_num
    · have hn : y () ≠ i := fun e => hi (e ▸ hj)
      by_cases ht : tag i = tag (y ()) <;>
        simp [Z, u, v, G, A, hi, hj, hy, hn, ht, hcomp]
    · simp [Z, u, v, G, A, hi, hj, hy, higheq i _ hi hj, B]
  · intro s hs
    have hs' : () ∈ s := by obtain ⟨a,ha⟩ := hs; cases a; exact ha
    let P : Matrix I ↥H ℤ := Matrix.of fun i a => if tag i = a then u i else 0
    let R : Matrix ↥H I ℤ := Matrix.of fun a j => if a = tag j then v j else 0
    have hZ : test Z s = P * R := by
      ext i j
      simp only [test, Z, pattern, if_pos hs', P, R, Matrix.mul_apply, of_apply]
      rw [Fintype.sum_eq_single (tag i)]
      · simp [mul_ite]
      · intro a ha
        rw [if_neg (Ne.symm ha), zero_mul]
    rw [hZ]
    apply (Matrix.rank_mul_le_left _ _).trans
    simpa only [Fintype.card_coe, H, card_compl] using P.rank_le_card_width
  · rw [energy, div_mul_eq_mul_div, one_mul]
    congr 1
    unfold cost
    calc
      _ = ∑ i, if i ∈ L then w i else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ L
        · rw [if_pos h, Fintype.sum_eq_single (diagonalWord (tag i).val)]
          · simp [A,h]
          · intro y hy
            simp [A,h,hy]
        · simp [A,h]
      _ = _ := by rw [← sum_filter]; simp

theorem wire_minimum {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i)
    (hl : Light w L) {b q : ℕ} (hq : 1 ≤ q) (hqb : q ≤ b)
    (hk : L.card ≤ Fintype.card I - L.card) :
    IsLeast {e : ℝ | ∃ A : I → (Unit → I) → ℤ, admissible b q L A ∧ energy w b A = e}
      ((1:ℝ) / 4^b * ∑ i ∈ L, w i) := by
  refine ⟨pair_construction w L hqb hk, ?_⟩
  rintro _ ⟨A, ha, rfl⟩
  have hf : factor (Fintype.card Unit) b = 1 := by
    simp only [factor, Fintype.card_unit, pow_one, Nat.reduceSub]
    exact min_eq_left (Nat.one_le_iff_ne_zero.mpr (by positivity))
  simpa only [hf, Nat.cast_one] using lower hw hl hq ha


/-- With one cut to spare, a minimizer cannot spend anything away from
the diagonal. Remove an entry, then avoid the only cut that can see it. -/
theorem rigidity {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 < w i)
    (hl : Light w L) {A : I → (K → I) → ℤ} {b q : ℕ} (hq : 1 ≤ q)
    (ha : admissible b q L A) (hm : 4^b < 2^(Fintype.card K) - 1)
    (he : energy w b A = ∑ i ∈ L, w i) (i : I) (y : K → I)
    (hy : y ≠ diagonalWord i) : A i y = 0 := by
  classical
  by_contra hn
  obtain ⟨Z, G, hc, hr⟩ := ha
  let T : Finset K := univ.filter fun a => y a ≠ i
  let F : Finset (Finset K) := (univ.erase ∅).erase T
  have hf : 4^b ≤ F.card := by
    have h2 := card_le_card (show (univ : Finset (Finset K)).erase ∅ ⊆ insert T F by
      intro s hs
      by_cases h : s = T
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h, hs⟩)))
    have h3 := card_insert_le T F
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset] at h2
    omega
  obtain ⟨C, hC, hcard⟩ := exists_subset_card_eq hf
  have hs (s) (h : s ∈ C) := nonempty_iff_ne_empty.mpr
    (mem_erase.mp (mem_erase.mp (hC h)).2).1
  let A' : I → (K → I) → ℤ := fun j z => if j = i ∧ z = y then 0 else A j z
  let G' : I → (K → I) → ℤ := fun j z => 2^(q-1) * G j z
  let Z' : I → (K → I) → ℤ := fun j z => Z j z + A j z - A' j z
  have hc' : Compare b Z' G' A' := by
    intro j z
    dsimp [Z',G']
    rw [hc, ← mul_assoc, ← pow_add, show b+1+(q-1) = b+q by omega, sub_add_cancel]
  have hr' (s) (h : s ∈ C) : (test Z' s).rank ≤ Fintype.card I - L.card := by
    have ht : test Z' s = test Z s := by
      ext j l
      have hab : ¬ (j = i ∧ pattern s j l = y) := by
        rintro ⟨rfl, hpat⟩
        have hne : l ≠ j := by
          intro heq
          apply hy
          rw [← hpat, heq]
          funext a
          simp [pattern, diagonalWord]
        apply (mem_erase.mp (hC h)).1
        ext a
        simp [T, ← hpat, pattern, hne]
      simp [test, Z', A', hab]
    rw [ht]
    exact hr s (hs s h)
  have lb := family_bound (fun j => (hw j).le) hl hc' C hcard.le hs hr'
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at lb
  rw [energy, div_eq_iff (by positivity), mul_comm] at he
  have hlt : cost w A' < cost w A := by
    have hle (j : I) (z : K → I) : (A' j z:ℝ)^2 ≤ (A j z:ℝ)^2 := by
      dsimp [A']
      split
      · simpa using sq_nonneg (A j z:ℝ)
      · exact le_rfl
    apply sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hle j z) (hw j).le
    refine ⟨i, mem_univ _, mul_lt_mul_of_pos_left ?_ (hw i)⟩
    apply sum_lt_sum (fun z _ => hle i z)
    refine ⟨y, mem_univ _, ?_⟩
    have hn' : (A i y:ℝ) ≠ 0 := by exact_mod_cast hn
    simpa [A'] using sq_pos_of_ne_zero hn'
  exact (not_lt.mpr (he.trans_le lb)) hlt

end SharedEnergy

#print axioms SharedEnergy.rigidity

#print axioms SharedEnergy.all_cuts
#print axioms SharedEnergy.spectral_transfer
#print axioms SharedEnergy.saturation
#print axioms SharedEnergy.wire_minimum
