import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Group.Int.Units

set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

namespace IntegralBorder

variable {n : ℕ}
abbrev Rows (n : ℕ) := Fin (n+1)
abbrev Rect (n : ℕ) := Rows n → Fin n → ℤ
abbrev Square (n : ℕ) := Matrix (Rows n) (Rows n) ℤ

-- The square matrix A is obtained by adjoining the coordinate column e_d.
def border (M : Rect n) (d : Rows n) : Square n :=
  Matrix.of fun i => Fin.cons (if i = d then (1 : ℤ) else 0) (M i)

def minor (M : Rect n) (r : Rows n) : ℤ :=
  (-1 : ℤ) ^ (r : ℕ) * (Matrix.of fun i j => M (r.succAbove i) j).det

lemma recover (M : Rect n) (d : Rows n) (X : Square n) (h : border M d * X = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ r, minor M r = s * X 0 r := by
  let A := border M d
  have h' : A * X = 1 := h
  have unit : IsUnit A.det := by
    apply isUnit_of_dvd_one
    exact ⟨X.det, by rw [← Matrix.det_mul, h', Matrix.det_one]⟩
  refine ⟨A.det, Int.isUnit_iff.mp unit, ?_⟩
  intro r
  have adj : A.adjugate = A.det • X := by
    calc
      A.adjugate = A.adjugate * (A * X) := by rw [h', Matrix.mul_one]
      _ = A.det • X := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have sub : A.submatrix r.succAbove (0 : Rows n).succAbove =
      Matrix.of (fun i j => M (r.succAbove i) j) := by
    apply Matrix.ext
    intro i j
    simp [A, border]
  have entry := congrArg (fun Y : Square n => Y 0 r) adj
  simpa only [minor, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, Nat.add_zero,
    sub, Matrix.smul_apply, smul_eq_mul] using entry

def Cross (M : Rect n) (S : Finset (Rows n)) : Prop :=
  ∃ c, ∃ r ∈ S, ∃ r' ∉ S, M r c = 1 ∧ M r' c = 1

-- A nonempty component missing d gives a nonzero row indicator killed modulo three.
lemma cut (M : Rect n) (d : Rows n) (X : Square n)
    (h : border M d * X = 1)
    (hb : ∀ r c, M r c = 0 ∨ M r c = 1)
    (hc : ∀ c, ∑ i, M i c = 3)
    (S : Finset (Rows n)) (hne : S.Nonempty) (hd : d ∉ S) : Cross M S := by
  by_contra no
  have col (c : Fin n) : (3 : ℤ) ∣ ∑ i ∈ S, M i c := by
    by_cases hit : ∃ i ∈ S, M i c = 1
    · obtain ⟨i, hi, h1⟩ := hit
      have eq : ∑ r ∈ S, M r c = ∑ r, M r c := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr
        exact (hb r c).resolve_right (fun e => no ⟨c, i, hi, r, hr, h1, e⟩)
      rw [eq, hc]
    · have z : ∑ i ∈ S, M i c = 0 :=
        Finset.sum_eq_zero fun i hi =>
          (hb i c).resolve_right (fun e => hit ⟨i, hi, e⟩)
      rw [z]
      exact dvd_zero _
  have every (c : Rows n) : (3 : ℤ) ∣ ∑ i ∈ S, border M d i c := by
    cases c using Fin.cases with
    | zero => simp [border, hd]
    | succ c => simpa [border] using col c
  obtain ⟨r, hr⟩ := hne
  have absurdSum : (3 : ℤ) ∣ ∑ i ∈ S, (border M d * X) i r := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.dvd_sum
    intro j _
    rw [← Finset.sum_mul]
    exact dvd_mul_of_dvd_left (every j) _
  rw [h] at absurdSum
  simp [Matrix.one_apply, hr] at absurdSum

lemma connected (M : Rect n) (d : Rows n) (X : Square n)
    (h : border M d * X = 1)
    (hb : ∀ r c, M r c = 0 ∨ M r c = 1)
    (hc : ∀ c, ∑ i, M i c = 3)
    (S : Finset (Rows n)) (hne : S.Nonempty) (hall : S ≠ Finset.univ) : Cross M S := by
  by_cases hd : d ∈ S
  · have ne : Sᶜ.Nonempty := by
      by_contra hn
      apply hall
      exact Finset.eq_univ_of_forall fun r => by
        by_contra nr
        exact hn ⟨r, Finset.mem_compl.mpr nr⟩
    obtain ⟨c, i, hi, j, hj, h1, h2⟩ :=
      cut M d X h hb hc Sᶜ ne (by simpa using hd)
    exact ⟨c, j, by simpa using hj, i, Finset.mem_compl.mp hi, h2, h1⟩
  · exact cut M d X h hb hc S hne hd

-- The signed minor at d is a unit, so the augmented matrix has a right inverse.
lemma takeInverse (M : Rect n) (d : Rows n) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hd : minor M d = s) :
    ∃ X : Square n, border M d * X = 1 ∧ ∀ r, X 0 r = s * minor M r := by
  let A := border M d
  have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> decide
  have eq (r : Rows n) : A.submatrix r.succAbove Fin.succ =
      Matrix.of (fun i j => M (r.succAbove i) j) := by
    ext i j
    simp [A, border]
  have val (r : Rows n) : A r 0 = if r = d then 1 else 0 := by simp [A, border]
  have det : A.det = s := by
    rw [Matrix.det_succ_column_zero]
    simpa [val, eq, ite_mul, mul_ite, minor] using hd
  refine ⟨s • A.adjugate, ?_, ?_⟩
  · change A * (s • A.adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, det, smul_smul, hsq, one_smul]
  intro r
  have sub : A.submatrix r.succAbove (0 : Rows n).succAbove =
      Matrix.of (fun i j => M (r.succAbove i) j) := by
    ext i j
    simp [A, border]
  simp only [Matrix.smul_apply, smul_eq_mul, minor,
    Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, Nat.add_zero, sub]

abbrev Nine := Fin 9
abbrev Patch := Matrix Nine Nine ℤ
abbrev Mixed (n : ℕ) := Rows n ⊕ Nine
abbrev Whole (n : ℕ) := Matrix (Mixed n) (Mixed n) ℤ

def bridge (a b d : Rows n) : Matrix (Rows n) Nine ℤ :=
  Matrix.of fun i j =>
    (if i = a then (if j = 0 then 1 else 0) else 0) +
    (if i = b then (if j = 1 then 1 else 0) else 0) +
    (if i = d then (if j = 2 then 1 else 0) else 0)

abbrev oldFlag (a b d i : Rows n) := i = a ∨ i = b ∨ i = d
abbrev newFlag (i : Nine) := i = 0 ∨ i = 1 ∨ i = 2

lemma bridgeRow (a b d i : Rows n) (hab : a < b) (hbd : b < d) :
    ∑ j, bridge a b d i j = if oldFlag a b d i then 1 else 0 := by
  by_cases e : i = a
  · subst i
    simp [bridge, oldFlag, hab.ne, (lt_trans hab hbd).ne]
  by_cases f : i = b
  · subst i
    simp [bridge, oldFlag, e, hbd.ne]
  by_cases g : i = d
  · subst i
    simp [bridge, oldFlag, e, f]
  simp [bridge, oldFlag, e, f, g]

lemma bridgeCol (a b d : Rows n) (j : Nine) :
    ∑ i, bridge a b d i j = if newFlag j then 1 else 0 := by
  simp only [bridge, Matrix.of_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  revert j
  decide +kernel

lemma bridgeBinary (a b d i : Rows n) (hab : a < b) (hbd : b < d) (j : Nine) :
    bridge a b d i j = 0 ∨ bridge a b d i j = 1 := by
  by_cases ha : i = a
  · subst i
    simp [bridge, hab.ne, (lt_trans hab hbd).ne]
    exact (Classical.em _).symm
  by_cases hb : i = b
  · subst i
    simp [bridge, ha, hbd.ne]
    exact (Classical.em _).symm
  by_cases hd : i = d
  · subst i
    simp [bridge, ha, hb]
    exact (Classical.em _).symm
  simp [bridge, ha, hb, hd]

def join (M : Rect n) (a b d : Rows n) (B : Patch) : Whole n :=
  Matrix.fromBlocks (border M d) (bridge a b d) 0 B

def joinInv (X : Square n) (a b d : Rows n) (C : Patch) : Whole n :=
  Matrix.fromBlocks X (-(X * (bridge a b d * C))) 0 C

lemma joinMul (M : Rect n) (a b d : Rows n) (B C : Patch) (X : Square n)
    (hx : border M d * X = 1) (hc : B * C = 1) :
    join M a b d B * joinInv X a b d C = 1 := by
  unfold join joinInv
  rw [Matrix.fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc (border M d) X, hx, hc]
  simp [Matrix.fromBlocks_one]

lemma bridgeValue (X : Square n) (a b d : Rows n) (C : Patch) (j : Nine) :
    joinInv X a b d C (.inl 0) (.inr j) =
      -(X 0 a * C 0 j + X 0 b * C 1 j + X 0 d * C 2 j) := by
  have col (i : Rows n) : (bridge a b d * C) i j =
      (if i = a then C 0 j else 0) + (if i = b then C 1 j else 0) +
      (if i = d then C 2 j else 0) := by
    rw [Matrix.mul_apply]
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hd : i = d <;>
      simp [bridge, ha, hb, hd, add_mul, ite_mul, Finset.sum_add_distrib]
  unfold joinInv
  rw [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply]
  simp [col, mul_add, mul_ite, Finset.sum_add_distrib]

abbrev put (n : ℕ) : Mixed n ≃ Rows (n+9) := finSumFinEquiv

lemma beginIndex : (put n).symm 0 = .inl 0 := by
  apply (put n).symm_apply_eq.mpr
  rfl

def reindex (Y : Whole n) : Square (n+9) :=
  Y.submatrix (put n).symm (put n).symm

def extend (M : Rect n) (a b d : Rows n) (B : Patch) : Rect (n+9) :=
  fun i j => reindex (join M a b d B) i j.succ

lemma atZero (M : Rect n) (a b d : Rows n) (B : Patch) (i : Mixed n) :
    join M a b d B i (.inl 0) = if i = .inl d then 1 else 0 := by
  cases i <;> simp [join, border]

lemma restore (M : Rect n) (a b d : Rows n) (B : Patch) :
    border (extend M a b d B) (put n (.inl d)) = reindex (join M a b d B) := by
  ext i j
  cases j using Fin.cases with
  | zero =>
    simp only [border, Matrix.of_apply, Fin.cons_zero, reindex, Matrix.submatrix_apply,
      beginIndex, atZero, Equiv.symm_apply_eq]
  | succ j => simp [border, extend]

lemma restoreMul (M : Rect n) (a b d : Rows n) (B C : Patch) (X : Square n)
    (hx : border M d * X = 1) (hc : B * C = 1) :
    border (extend M a b d B) (put n (.inl d)) * reindex (joinInv X a b d C) = 1 := by
  rw [restore, reindex, reindex, Matrix.submatrix_mul_equiv,
    joinMul M a b d B C X hx hc, Matrix.submatrix_one_equiv]

lemma binaryExtend (M : Rect n) (a b d : Rows n) (B : Patch)
    (hab : a < b) (hbd : b < d)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) :
    ∀ i j, extend M a b d B i j = 0 ∨ extend M a b d B i j = 1 := by
  have all (i j : Mixed n) : join M a b d B i j = 0 ∨ join M a b d B i j = 1 := by
    rcases i with i | i <;> rcases j with j | j
    · change border M d i j = 0 ∨ border M d i j = 1
      cases j using Fin.cases with
      | zero => by_cases hi : i = d <;> simp [border, hi]
      | succ j => simpa [border] using hM i j
    · exact bridgeBinary a b d i hab hbd j
    · exact Or.inl rfl
    · exact hB i j
  intro i j
  exact all ((put n).symm i) ((put n).symm j.succ)

lemma columnExtend (M : Rect n) (a b d : Rows n) (B : Patch)
    (hM : ∀ j, ∑ i, M i j = 3)
    (hB : ∀ j, ∑ i, B i j = if newFlag j then 2 else 3) :
    ∀ j, ∑ i, extend M a b d B i j = 3 := by
  have col (j : Mixed n) (hne : j ≠ .inl 0) : ∑ i, join M a b d B i j = 3 := by
    rw [Fintype.sum_sum_type]
    rcases j with j | j
    · cases j using Fin.cases with
      | zero => exact False.elim (hne rfl)
      | succ j => simp [join, border, hM j]
    · simp only [join, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, bridgeCol, hB]
      by_cases h : newFlag j <;> simp [h]
  intro j
  let q := (put n).symm j.succ
  have hq : q ≠ .inl 0 := by
    rw [← beginIndex (n := n)]
    exact fun e => Fin.succ_ne_zero j ((put n).symm.injective e)
  exact ((put n).symm.sum_comp (fun i => join M a b d B i q)).trans (col q hq)

lemma rowExtend (M : Rect n) (a b d : Rows n) (B : Patch)
    (hab : a < b) (hbd : b < d)
    (hM : ∀ i, ∑ j, M i j = if oldFlag a b d i then 2 else 3)
    (hB : ∀ i, ∑ j, B i j = if newFlag i then 2 else 3) :
    ∀ i, ∑ j, extend M a b d B i j =
      if oldFlag (put n (.inr 0)) (put n (.inr 1)) (put n (.inr 2)) i then 2 else 3 := by
  have big (r : Mixed n) : (∑ c, join M a b d B r c) = join M a b d B r (.inl 0) +
      (if r = .inr 0 ∨ r = .inr 1 ∨ r = .inr 2 then 2 else 3) := by
    rw [Fintype.sum_sum_type]
    rcases r with r | r
    · simp only [join, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        bridgeRow a b d r hab hbd]
      rw [Fin.sum_univ_succ (fun j => border M d r j)]
      have e : ∑ j : Fin n, border M d r j.succ = ∑ j, M r j := by simp [border]
      rw [e, hM]
      by_cases h : oldFlag a b d r <;> simp [h, add_assoc]
    · simp [join, hB, newFlag]
  intro i
  have e := ((put n).symm.sum_comp
    (fun j => join M a b d B ((put n).symm i) j)).trans (big ((put n).symm i))
  rw [Fin.sum_univ_succ, beginIndex] at e
  have h := add_left_cancel e
  simpa only [extend, reindex, Matrix.submatrix_apply, oldFlag, Equiv.symm_apply_eq] using h

def Fits (m : ℤ) (M : Rect n) : Prop :=
  (∀ r c, M r c = 0 ∨ M r c = 1) ∧
  (∀ c, ∑ r, M r c = 3) ∧
  (∀ S : Finset (Rows n), S.Nonempty → S ≠ Finset.univ → Cross M S) ∧
  ∃ a b d : Rows n, a < b ∧ b < d ∧
    (∀ i, ∑ j, M i j = if oldFlag a b d i then 2 else 3) ∧
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ minor M a = s * m ∧
      minor M b = s * (-1-m) ∧ minor M d = s

def value (m : ℤ) (C : Patch) (j : Nine) : ℤ :=
  -(m * C 0 j + (-1-m) * C 1 j + C 2 j)

-- Identity of block matrices. The old marked rows receive one incidence each.
theorem advance (m t : ℤ) (M : Rect n) (hM : Fits m M)
    (B C : Patch) (hinv : B * C = 1)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hrow : ∀ i, ∑ j, B i j = if newFlag i then 2 else 3)
    (hcol : ∀ j, ∑ i, B i j = if newFlag j then 2 else 3)
    (v0 : value m C 0 = t) (v1 : value m C 1 = -1-t) (v2 : value m C 2 = 1) :
    ∃ N : Rect (n+9), Fits t N := by
  obtain ⟨hbin, hcols, _, a,b,d, hab,hbd, hrows,s,hs,ha,hb',hd⟩ := hM
  obtain ⟨X, hX, hval⟩ := takeInverse M d s hs hd
  have sq : s*s = 1 := by rcases hs with h | h <;> rw [h] <;> decide
  have xa : X 0 a = m := by rw [hval, ha, ← mul_assoc, sq, one_mul]
  have xb : X 0 b = -1-m := by rw [hval, hb', ← mul_assoc, sq, one_mul]
  have xd : X 0 d = 1 := by rw [hval, hd, sq]
  let N := extend M a b d B
  let e := put n
  let J := reindex (joinInv X a b d C)
  have prod : border N (e (.inl d)) * J = 1 := restoreMul M a b d B C X hX hinv
  have bin := binaryExtend M a b d B hab hbd hbin hb
  have cols := columnExtend M a b d B hcols hcol
  have rows := rowExtend M a b d B hab hbd hrows hrow
  have conn := connected N (e (.inl d)) J prod bin cols
  obtain ⟨u, hu, hminor⟩ := recover N (e (.inl d)) J prod
  have signs (j : Nine) : minor N (e (.inr j)) = u * value m C j := by
    rw [hminor]
    unfold e J reindex value
    rw [Matrix.submatrix_apply, beginIndex, Equiv.symm_apply_apply, bridgeValue,
      xa, xb, xd, one_mul]
  refine ⟨N, bin, cols, conn, e (.inr 0), e (.inr 1), e (.inr 2),
    ?_, ?_, rows, u, hu, ?_, ?_, ?_⟩
  · exact (Fin.natAdd_lt_natAdd_iff (n+1)).mpr (by decide : (0 : Nine) < 1)
  · exact (Fin.natAdd_lt_natAdd_iff (n+1)).mpr (by decide : (1 : Nine) < 2)
  · rw [signs, v0]
  · rw [signs, v1]
  · rw [signs, v2, mul_one]

private def Bminus : Patch := Matrix.of ![
  ![0,0,1,0,0,0,0,0,1],
  ![0,0,0,0,0,1,1,0,0],
  ![0,1,0,0,0,0,0,0,1],
  ![0,0,0,0,1,0,0,1,1],
  ![0,0,0,1,1,0,1,0,0],
  ![0,1,0,0,0,1,1,0,0],
  ![1,0,0,1,0,0,0,1,0],
  ![1,0,1,1,0,0,0,0,0],
  ![0,0,0,0,1,1,0,1,0]]

private def Cminus : Patch := Matrix.of ![
  ![-2,1,0,2,-1,0,-1,2,-1],
  ![0,-1,0,0,0,1,0,0,0],
  ![1,-1,-1,0,0,1,0,0,0],
  ![1,0,1,-2,1,-1,1,-1,1],
  ![-1,0,0,1,0,0,-1,1,0],
  ![0,1,1,-1,0,-1,0,0,1],
  ![0,0,-1,1,0,1,0,0,-1],
  ![1,-1,-1,0,0,1,1,-1,0],
  ![0,1,1,0,0,-1,0,0,0]]

theorem minusStep (m : ℤ) (M : Rect n) (h : Fits m M) :
    ∃ N : Rect (n+9), Fits (2*m - 1) N := by
  have inv : Bminus * Cminus = 1 := by
    have check : ∀ ij : Nine × Nine, (Bminus*Cminus) ij.1 ij.2 = (1 : Patch) ij.1 ij.2 :=
      by decide +kernel
    exact Matrix.ext fun i j => check (i,j)
  have binary : ∀ ij : Nine × Nine, Bminus ij.1 ij.2 = 0 ∨ Bminus ij.1 ij.2 = 1 := by decide +kernel
  refine advance m (2*m - 1) M h Bminus Cminus inv (fun i j => binary (i,j)) ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  all_goals norm_num [value, Cminus]
  all_goals ring

private def Bplus : Patch := Matrix.of ![
  ![0,0,0,0,0,1,1,0,0],
  ![0,0,1,0,0,0,0,0,1],
  ![1,0,0,0,0,0,0,0,1],
  ![0,0,0,0,1,0,0,1,1],
  ![0,0,0,1,1,0,1,0,0],
  ![1,0,0,0,0,1,1,0,0],
  ![0,1,0,1,0,0,0,1,0],
  ![0,1,1,1,0,0,0,0,0],
  ![0,0,0,0,1,1,0,1,0]]

private def Cplus : Patch := Matrix.of ![
  ![-1,0,0,0,0,1,0,0,0],
  ![1,-2,0,2,-1,0,-1,2,-1],
  ![-1,1,-1,0,0,1,0,0,0],
  ![0,1,1,-2,1,-1,1,-1,1],
  ![0,-1,0,1,0,0,-1,1,0],
  ![1,0,1,-1,0,-1,0,0,1],
  ![0,0,-1,1,0,1,0,0,-1],
  ![-1,1,-1,0,0,1,1,-1,0],
  ![1,0,1,0,0,-1,0,0,0]]

theorem plusStep (m : ℤ) (M : Rect n) (h : Fits m M) :
    ∃ N : Rect (n+9), Fits (2*m + 2) N := by
  have inv : Bplus * Cplus = 1 := by
    have check : ∀ ij : Nine × Nine, (Bplus*Cplus) ij.1 ij.2 = (1 : Patch) ij.1 ij.2 :=
      by decide +kernel
    exact Matrix.ext fun i j => check (i,j)
  have binary : ∀ ij : Nine × Nine, Bplus ij.1 ij.2 = 0 ∨ Bplus ij.1 ij.2 = 1 := by decide +kernel
  refine advance m (2*m + 2) M h Bplus Cplus inv (fun i j => binary (i,j)) ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  all_goals norm_num [value, Cplus]
  all_goals ring

private def seedPos : Rect 5 := ![
  ![1,1,0,0,0],
  ![1,0,1,0,0],
  ![0,0,0,1,1],
  ![1,0,1,1,0],
  ![0,1,1,0,1],
  ![0,1,0,1,1]]

private def invPos : Square 5 := Matrix.of ![
  ![1,-2,1,1,1,-2],
  ![0,2,0,-1,-1,1],
  ![1,-2,0,1,1,-1],
  ![0,-1,0,1,1,-1],
  ![0,-1,0,1,0,0],
  ![-1,3,0,-2,-1,2]]

theorem startPos : Fits 1 seedPos := by
  have mul : border seedPos 2 * invPos = 1 := by
    have e : ∀ ij : Rows 5 × Rows 5, (border seedPos 2 * invPos) ij.1 ij.2 =
        (1 : Square 5) ij.1 ij.2 := by decide +kernel
    exact Matrix.ext fun i j => e (i,j)
  have b : ∀ ij : Rows 5 × Fin 5, seedPos ij.1 ij.2 = 0 ∨ seedPos ij.1 ij.2 = 1 :=
    by decide +kernel
  have bin (i j) : seedPos i j = 0 ∨ seedPos i j = 1 := b (i,j)
  have col : ∀ j, ∑ i, seedPos i j = 3 := by decide +kernel
  obtain ⟨s, hs, hy⟩ := recover seedPos 2 invPos mul
  refine ⟨bin, col, connected seedPos 2 invPos mul bin col,
    0, 1, 2, by decide, by decide, ?_, s, hs, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [hy]
    rfl
  · rw [hy]
    norm_num [invPos]
  · rw [hy]
    norm_num [invPos]

private def seedNeg : Rect 5 := ![
  ![1,0,1,0,0],
  ![1,1,0,0,0],
  ![0,0,0,1,1],
  ![1,0,1,1,0],
  ![0,1,1,0,1],
  ![0,1,0,1,1]]

private def invNeg : Square 5 := Matrix.of ![
  ![-2,1,1,1,1,-2],
  ![2,0,0,-1,-1,1],
  ![-2,1,0,1,1,-1],
  ![-1,0,0,1,1,-1],
  ![-1,0,0,1,0,0],
  ![3,-1,0,-2,-1,2]]

theorem startNeg : Fits (-2) seedNeg := by
  have mul : border seedNeg 2 * invNeg = 1 := by
    have e : ∀ ij : Rows 5 × Rows 5, (border seedNeg 2 * invNeg) ij.1 ij.2 =
        (1 : Square 5) ij.1 ij.2 := by decide +kernel
    exact Matrix.ext fun i j => e (i,j)
  have b : ∀ ij : Rows 5 × Fin 5, seedNeg ij.1 ij.2 = 0 ∨ seedNeg ij.1 ij.2 = 1 :=
    by decide +kernel
  have bin (i j) : seedNeg i j = 0 ∨ seedNeg i j = 1 := b (i,j)
  have col : ∀ j, ∑ i, seedNeg i j = 3 := by decide +kernel
  obtain ⟨s, hs, hy⟩ := recover seedNeg 2 invNeg mul
  refine ⟨bin, col, connected seedNeg 2 invNeg mul bin col,
    0, 1, 2, by decide, by decide, ?_, s, hs, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [hy]
    rfl
  · rw [hy]
    norm_num [invNeg]
  · rw [hy]
    norm_num [invNeg]

-- A column sum condition forces divisibility of the determinant.
private lemma sumDivDet {n : ℕ} (d : ℤ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : ∀ j, d ∣ ∑ i, A i j) : d ∣ A.det := by
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h
  have rows : (∑ i, (1 : ℤ) • A i) = d • v := by
    funext j
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_smul] using hv j
  have hd := Matrix.det_updateRow_sum A 0 (fun _ => (1 : ℤ))
  rw [rows, Matrix.det_updateRow_smul, one_smul] at hd
  exact ⟨_, hd.symm⟩

-- Expand the augmented matrix along the difference of two coordinate vectors.
private lemma boundaryDiv (d : ℤ) (n : ℕ) (B : Matrix (Fin (n+1)) (Fin n) ℤ)
    (h : ∀ j, d ∣ ∑ i, B i j) (r s : Fin (n+1)) :
    d ∣ ((-1 : ℤ) ^ (r : ℕ) * (B.submatrix r.succAbove id).det -
      (-1 : ℤ) ^ (s : ℕ) * (B.submatrix s.succAbove id).det) := by
  let delta (i : Fin (n+1)) : ℤ :=
    (if i = r then 1 else 0) - (if i = s then 1 else 0)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i => Fin.cons (delta i) (B i)
  have hd : d ∣ A.det := by
    apply sumDivDet
    intro j
    cases j using Fin.cases with
    | zero => simp [A, delta, Finset.sum_sub_distrib]
    | succ j => simpa [A] using h j
  have sub (i : Fin (n+1)) : A.submatrix i.succAbove Fin.succ =
      B.submatrix i.succAbove id := by
    ext j k
    simp [A]
  rw [Matrix.det_succ_column_zero] at hd
  have eq (i : Fin (n+1)) : A i 0 = delta i := by simp [A]
  simpa [eq, sub, delta, mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib] using hd

-- The value set is one full residue class. Logarithmic width suffices for both signs.
def Within (h : ℕ) (m : ℤ) : Prop :=
  ∃ n : ℕ, n ≤ 5+9*h ∧ ∃ M : Rect n, Fits m M

lemma growBoth {h : ℕ} {m : ℤ} (H : Within h m) :
    Within (h+1) (2*m-1) ∧ Within (h+1) (2*m+2) := by
  obtain ⟨n, hn, M, hm⟩ := H
  exact ⟨⟨n+9, by omega, minusStep m M hm⟩, ⟨n+9, by omega, plusStep m M hm⟩⟩

theorem bothSigns (h k : ℕ) (hk : k < 2^h) :
    Within h (1+3*(k:ℤ)) ∧ Within h (-2-3*(k:ℤ)) := by
  induction h generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst k
    norm_num
    exact ⟨⟨5, by decide, seedPos, startPos⟩, ⟨5, by decide, seedNeg, startNeg⟩⟩
  | succ h ih =>
    rw [pow_succ] at hk
    obtain ⟨p,q⟩ := ih (k/2) (by omega)
    obtain ⟨pm, pp⟩ := growBoth p
    obtain ⟨qm, qp⟩ := growBoth q
    have split : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
    rcases split with he | he
    · constructor
      · rw [show 1+3*(k:ℤ) = 2*(1+3*((k/2:ℕ):ℤ))-1 by omega]
        exact pm
      · rw [show -2-3*(k:ℤ) = 2*(-2-3*((k/2:ℕ):ℤ))+2 by omega]
        exact qp
    · constructor
      · rw [show 1+3*(k:ℤ) = 2*(1+3*((k/2:ℕ):ℤ))+2 by omega]
        exact pp
      · rw [show -2-3*(k:ℤ) = 2*(-2-3*((k/2:ℕ):ℤ))-1 by omega]
        exact qm

theorem classify (m : ℤ) :
    (∃ n : ℕ, ∃ M : Rect n, Fits m M) ↔ (3 : ℤ) ∣ m-1 := by
  constructor
  · rintro ⟨n, M, _, col, _, a, b, d, _, _, _, s, hs, ha, _, hd⟩
    have h : (3:ℤ) ∣ minor M a - minor M d :=
      boundaryDiv 3 n (Matrix.of M) (fun j => by change (3:ℤ) ∣ ∑ i, M i j; rw [col]) a d
    rw [ha, hd] at h
    rcases hs with h1 | h1 <;> rw [h1] at h <;> omega
  · rintro ⟨z,hz⟩
    have hk (k : ℕ) : k < 2^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    by_cases h : 0 ≤ z
    · have e : m = 1+3*(z.toNat:ℤ) := by omega
      obtain ⟨n, _, M, good⟩ := (bothSigns _ _ (hk z.toNat)).1
      rw [e]
      exact ⟨n, M, good⟩
    · have e : m = -2-3*((-z-1).toNat:ℤ) := by omega
      obtain ⟨n, _, M, good⟩ := (bothSigns _ _ (hk (-z-1).toNat)).2
      rw [e]
      exact ⟨n, M, good⟩

end IntegralBorder
