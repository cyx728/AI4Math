import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The sharp minimum for the signed determinant case. All indices start at zero. -/

namespace SparseLetters

open Matrix

abbrev Pattern := Fin 5 → Fin 5 → Option (Fin 6)

def cells (A : Pattern) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => (A p.1 p.2).isSome).card

def matched (A : Pattern) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), ∀ i, (A (σ i) i).isSome = true

def letters (A : Pattern) (y : Fin 6 → ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => (A i j).elim 0 y

def balanced (y : Fin 6 → ℚ) : Prop := y 0 + y 1 + y 2 = y 3 + y 4 + y 5

def compression (A : Pattern) (R : Matrix (Fin 5) (Fin 3) ℚ)
    (K : Matrix (Fin 3) (Fin 5) ℚ) : Prop :=
  (letters A 1).rank = 2 ∧ letters A 1 * R = 0 ∧ K * letters A 1 = 0 ∧
  R.rank = 3 ∧ K.rank = 3 ∧
  (∀ y, balanced y →
    (K * letters A y * R) 1 0 = 0 ∧ (K * letters A y * R) 1 1 = 0 ∧
    (K * letters A y * R) 2 0 = 0 ∧ (K * letters A y * R) 2 1 = 0) ∧
  (∀ v : Fin 4 → ℚ, ∃ y, balanced y ∧
    (K * letters A y * R) 0 0 = v 0 ∧ (K * letters A y * R) 0 1 = v 1 ∧
    (K * letters A y * R) 1 2 = v 2 ∧ (K * letters A y * R) 2 2 = v 3)

end SparseLetters

namespace SparseLetters

open Matrix

def signs : Fin 6 → ℚ := fun k => if k.val < 3 then 1 else -1

private lemma pair_contrasts (a b : Fin 3 → Fin 6) (z : Fin 3 → ℚ)
    (sum : z 0 + z 1 + z 2 = 0)
    (zero : ∀ y : Fin 6 → ℚ, balanced y →
      z 0 * (y (a 0) - y (b 0)) + z 1 * (y (a 1) - y (b 1)) +
        z 2 * (y (a 2) - y (b 2)) = 0) :
    z 0 * (signs (a 0) - signs (b 0)) + z 1 * (signs (a 1) - signs (b 1)) +
      z 2 * (signs (a 2) - signs (b 2)) = 0 := by
  let q : Fin 6 → Fin 6 := ![a 0,a 1,a 2,b 0,b 1,b 2]
  let r : Fin 6 → ℚ := ![z 0,z 1,z 2,-z 0,-z 1,-z 2]
  let F : (Fin 6 → ℚ) → ℚ := fun y => ∑ t, r t * y (q t)
  have expansion (y : Fin 6 → ℚ) : F y =
      z 0 * (y (a 0) - y (b 0)) + z 1 * (y (a 1) - y (b 1)) +
        z 2 * (y (a 2) - y (b 2)) := by
    simp [F,q,r,Fin.sum_univ_succ]
    ring
  have law (y : Fin 6 → ℚ) (h : balanced y) : F y = 0 := by
    rw [expansion]
    exact zero y h
  let d (k : Fin 6) : Fin 6 → ℚ := Pi.single k 1
  let c := F (d 0)
  have eval (k : Fin 6) : F (d k) = signs k * c := by
    have h : balanced (d k - signs k • d 0) := by
      unfold balanced
      fin_cases k <;> decide +kernel
    have eq := law _ h
    rw [expansion] at eq
    dsimp only [c]
    rw [expansion, expansion]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at eq
    linarith
  have cz : c = 0 := by
    by_contra hc
    have surj : Function.Surjective q := by
      intro k
      by_contra! hk
      have e : F (d k) = 0 := Finset.sum_eq_zero fun t _ => by
        simp [d, Pi.single_eq_of_ne (hk t)]
      rw [eval] at e
      exact hc ((mul_eq_zero.mp e).resolve_left (by unfold signs; split <;> norm_num))
    have inj := (Finite.injective_iff_surjective (f := q)).mpr surj
    have atRow (u : Fin 6) : r u = signs (q u) * c := by
      rw [← eval]
      unfold F
      rw [Finset.sum_eq_single u]
      · simp [d]
      · intro t _ ht
        simp [d, Pi.single_eq_of_ne (inj.ne ht)]
      · simp
    have e0 : z 0 = signs (a 0) * c := atRow 0
    have e1 : z 1 = signs (a 1) * c := atRow 1
    have e2 : z 2 = signs (a 2) * c := atRow 2
    rw [e0,e1,e2] at sum
    unfold signs at sum
    apply hc
    split_ifs at sum <;> linarith
  rw [← expansion]
  have allZero (k : Fin 6) : F (d k) = 0 := by rw [eval, cz, mul_zero]
  have decomp (t : Fin 6) : signs (q t) = ∑ k, signs k * d k (q t) := by
    simp [d, Pi.single_apply]
  change (∑ t, r t * signs (q t)) = 0
  simp only [decomp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have w := allZero k
  unfold F at w
  rw [show (∑ t, r t * (signs k * d k (q t))) = signs k * ∑ t, r t * d k (q t) from by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  rw [w, mul_zero]

end SparseLetters

namespace SparseLetters

open Matrix

private def signB (x : Bool) : ℤ := if x then 1 else -1
private def det3 {T : Type} [CommRing T] (a b c d e f g h i : T) : T :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g
private def centered {T : Type} [CommRing T] (a b c d e f g h i : T) : T :=
  (a-b-g+h)*(e-f-h+i) - (b-c-h+i)*(d-e-g+h)

private lemma smallTable : ∀ a b c d e f g h i : Bool,
    det3 (signB a) (signB b) (signB c) (signB d) (signB e) (signB f)
      (signB g) (signB h) (signB i) ≠ 0 →
    centered (signB a) (signB b) (signB c) (signB d) (signB e) (signB f)
      (signB g) (signB h) (signB i) ≠ 0 := by
  decide +kernel

private lemma signedThree (D : Matrix (Fin 3) (Fin 3) ℚ)
    (unit : D.det ≠ 0) (s : ∀ i j, D i j = 1 ∨ D i j = -1)
    (z : Fin 3 → ℚ) (hz : z 0 + z 1 + z 2 = 0)
    (hd : ∀ i j, z 0 * (D 0 i - D 0 j) + z 1 * (D 1 i - D 1 j) +
       z 2 * (D 2 i - D 2 j) = 0) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
  let b := fun i j => decide (D i j = 1)
  have eq (i j) : ((signB (b i j) : ℤ) : ℚ) = D i j := by
    rcases s i j with a|a <;> norm_num [b,a,signB]
  have nz : centered (D 0 0) (D 0 1) (D 0 2) (D 1 0) (D 1 1) (D 1 2) (D 2 0)
      (D 2 1) (D 2 2) ≠ 0 := by
    have tab := smallTable (b 0 0) (b 0 1) (b 0 2) (b 1 0) (b 1 1) (b 1 2)
      (b 2 0) (b 2 1) (b 2 2)
    intro bad
    apply unit
    rw [Matrix.det_fin_three]
    by_contra hn
    unfold centered at bad
    apply tab
    · unfold det3
      intro h
      have h' := congrArg (fun t : ℤ => (t : ℚ)) h
      push_cast at h'
      simp only [eq] at h'
      exact hn h'
    · unfold centered
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp only [eq]
      exact bad
  have e1 := hd 0 1
  have e2 := hd 1 2
  have ez : z 2 = -z 0 - z 1 := by linarith
  rw [ez] at e1 e2
  unfold centered at nz
  have h0 : z 0 = 0 := by
    apply (mul_eq_zero.mp (show z 0 * ((D 0 0-D 0 1-D 2 0+D 2 1)*(D 1 1-D 1 2-D 2 1+D 2 2) -
      (D 0 1-D 0 2-D 2 1+D 2 2)*(D 1 0-D 1 1-D 2 0+D 2 1)) = 0 from by
        linear_combination (D 1 1-D 1 2-D 2 1+D 2 2)*e1 - (D 1 0-D 1 1-D 2 0+D 2 1)*e2)).resolve_right nz
  have h1 : z 1 = 0 := by
    apply (mul_eq_zero.mp (show z 1 * ((D 0 0-D 0 1-D 2 0+D 2 1)*(D 1 1-D 1 2-D 2 1+D 2 2) -
      (D 0 1-D 0 2-D 2 1+D 2 2)*(D 1 0-D 1 1-D 2 0+D 2 1)) = 0 from by
        linear_combination (D 0 0-D 0 1-D 2 0+D 2 1)*e2 - (D 0 1-D 0 2-D 2 1+D 2 2)*e1)).resolve_right nz
  exact ⟨h0,h1,by linarith⟩

end SparseLetters

namespace SparseLetters

open Matrix

private abbrev tailIndex (i : Fin 3) : Fin 5 := i.succ.succ

private def triangle (A : Pattern) : Prop :=
  (∀ j, ((A 0 j).isSome = true ↔ j = 0 ∨ j = 1) ∧
    ((A 1 j).isSome = true ↔ j = 0 ∨ j = 1)) ∧
  (∀ i j, (A (tailIndex i) (tailIndex j)).isSome = true)

private def corner (A : Pattern) (y : Fin 6 → ℚ) :=
  (letters A y).submatrix tailIndex tailIndex

private lemma basics {A : Pattern} (h : triangle A) :
    ((∀ j, letters A 1 0 j = if j = 0 ∨ j = 1 then 1 else 0) ∧
      (∀ j, letters A 1 1 j = if j = 0 ∨ j = 1 then 1 else 0)) ∧
    (∀ y j, letters A y 0 (tailIndex j) = 0 ∧ letters A y 1 (tailIndex j) = 0) ∧
    (∀ i j, letters A 1 (tailIndex i) (tailIndex j) = 1) := by
  have v (i j) : letters A 1 i j = if (A i j).isSome = true then 1 else 0 := by
    cases e : A i j <;> simp [letters,e]
  constructor
  · constructor <;> intro j <;> simp only [v, (h.1 j).1, (h.1 j).2]
  constructor
  · intro y j
    have e (k) (q : (A k (tailIndex j)).isSome = true ↔ tailIndex j = 0 ∨ tailIndex j = 1) :
        letters A y k (tailIndex j) = 0 := by
      have bad : ¬(tailIndex j = 0 ∨ tailIndex j = 1) := by fin_cases j <;> decide
      have empty := mt q.mp bad
      cases p : A k (tailIndex j) <;> simp [letters,p] at empty ⊢
    exact ⟨e _ (h.1 _).1, e _ (h.1 _).2⟩
  intro i j
  simp [v,h.2]

private lemma corner_ne {A : Pattern} (h : triangle A)
    (hd : (letters A signs).det ≠ 0) : (corner A signs).det ≠ 0 := by
  have inj : Function.Injective (letters A signs).mulVec :=
    mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have cornerInj : Function.Injective (corner A signs).mulVec := by
    let pad (u : Fin 3 → ℚ) := (![0,0,u 0,u 1,u 2] : Fin 5 → ℚ)
    have key (u) : (letters A signs) *ᵥ pad u = pad ((corner A signs) *ᵥ u) := by
      have ht := (basics h).2.1 signs
      have z0 : letters A signs 0 2 = 0 ∧ letters A signs 1 2 = 0 := ht 0
      have z1 : letters A signs 0 3 = 0 ∧ letters A signs 1 3 = 0 := ht 1
      have z2 : letters A signs 0 4 = 0 ∧ letters A signs 1 4 = 0 := ht 2
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, pad,
        corner, tailIndex, z0,z1,z2]
    intro u v uv
    have e : pad u = pad v := inj (by rw [key,key,uv])
    ext i
    have e' := congrFun e (tailIndex i)
    fin_cases i <;> exact e'
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp cornerInj))

private lemma corner_vanish {A : Pattern} (h : triangle A)
    (hd : (letters A signs).det ≠ 0)
    (z : Fin 3 → ℚ) (hz : z 0 + z 1 + z 2 = 0)
    (H : ∀ y, balanced y → ∀ i j, z 0 * (corner A y 0 i - corner A y 0 j) +
      z 1 * (corner A y 1 i - corner A y 1 j) +
      z 2 * (corner A y 2 i - corner A y 2 j) = 0) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
  let L : Fin 3 → Fin 3 → Fin 6 := fun i j => (A (tailIndex i) (tailIndex j)).get (h.2 i j)
  have entry (y i j) : corner A y i j = y (L i j) := by
    have hL : A (tailIndex i) (tailIndex j) = some (L i j) :=
      (Option.some_get (h.2 i j)).symm
    simp [corner,letters,hL]
  apply signedThree _ (corner_ne h hd) _ z hz
  · intro i j
    simp only [entry]
    apply pair_contrasts (fun t => L t i) (fun t => L t j) z hz
    intro y hy
    simpa only [entry] using H y hy i j
  · intro i j
    rw [entry]
    unfold signs
    split <;> simp

end SparseLetters

/- The two-element block supplies a difference vector on each side. -/
namespace SparseCompression

open Matrix LinearMap

private lemma lift_difference (B : Matrix (Fin 5) (Fin 5) ℚ)
    (R : Matrix (Fin 5) (Fin 3) ℚ)
    (rankB : B.rank = 2) (rankR : R.rank = 3) (z : B * R = 0)
    (j j' : Fin 5) (eqc : ∀ i, B i j = B i j') :
    ∃ x : Fin 3 → ℚ, R *ᵥ x = Pi.single j 1 - Pi.single j' 1 := by
  have inc : range R.mulVecLin ≤ ker B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, z, zero_mulVec]
  have e := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at e
  have eq : range R.mulVecLin = ker B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq inc
    rw [← Matrix.rank, rankR]
    rw [← Matrix.rank, rankB] at e
    omega
  change (Pi.single j (1 : ℚ) - Pi.single j' 1 : Fin 5 → ℚ) ∈ range R.mulVecLin
  rw [eq, mem_ker, mulVecLin_apply]
  ext i
  simp [Matrix.mulVec, dotProduct_sub, dotProduct_single, eqc]

private lemma opposite (B : Matrix (Fin 5) (Fin 5) ℚ)
    (R : Matrix (Fin 5) (Fin 3) ℚ)
    (z : B * R = 0) (i j j' : Fin 5) (ne : j ≠ j')
    (one : B i j = 1) (one' : B i j' = 1)
    (other : ∀ k, k ≠ j → k ≠ j' → B i k = 0) (l : Fin 3) :
    R j' l = -R j l := by
  have e := congrArg (fun T : Matrix (Fin 5) (Fin 3) ℚ => T i l) z
  change (B * R) i l = 0 at e
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({j,j'} : Finset (Fin 5)))] at e
  · simp [ne, one, one'] at e
    linarith
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [other k hk.1 hk.2, zero_mul]

private lemma compress_pair (K : Matrix (Fin 3) (Fin 5) ℚ)
    (M : Matrix (Fin 5) (Fin 5) ℚ) (R : Matrix (Fin 5) (Fin 3) ℚ)
    (i i' j j' : Fin 5) (hi : i ≠ i') (hk : ∀ l, K l i' = -K l i)
    (zero : ∀ u, u ≠ i → u ≠ i' → M u j = 0 ∧ M u j' = 0)
    (x : Fin 3 → ℚ) (hx : R *ᵥ x = Pi.single j 1 - Pi.single j' 1)
    (l : Fin 3) :
    ((K * M * R) *ᵥ x) l =
      K l i * ((M i j - M i j') - (M i' j - M i' j')) := by
  rw [← mulVec_mulVec, hx, ← mulVec_mulVec]
  have inner (u : Fin 5) :
      (M *ᵥ (Pi.single j 1 - Pi.single j' 1)) u = M u j - M u j' := by
    simp [Matrix.mulVec, dotProduct_sub, dotProduct_single]
  change (∑ u, K l u * (M *ᵥ (Pi.single j 1 - Pi.single j' 1)) u) = _
  simp only [inner]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,i'} : Finset (Fin 5)))]
  · simp only [Finset.sum_insert (by simpa using hi : i ∉ ({i'} : Finset (Fin 5))),
      Finset.sum_singleton, hk]
    ring
  · intro u _ hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    rw [(zero u hu.1 hu.2).1, (zero u hu.1 hu.2).2, sub_zero, mul_zero]

private lemma coordinate_vanish (u a b s t : ℚ)
    (h1 : u = a * s) (h2 : b = 0 ∨ s = 0) (h3 : u = b * t) : u = 0 := by
  rcases h2 with hb|hs
  · rw [h3, hb, zero_mul]
  · rw [h1, hs, mul_zero]

end SparseCompression

namespace SparseLetters

open Matrix SparseCompression

private lemma dual_vector {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ} (h : triangle A) (hc : compression A R K) :
    ∃ w : Fin 3 → ℚ, Kᵀ *ᵥ w = Pi.single 0 1 - Pi.single 1 1 ∧ w 0 = 0 := by
  obtain ⟨rk,br,kb,_,kr,plane,onto⟩ := hc
  have pr := (basics h).1
  have kt : (letters A 1)ᵀ * Kᵀ = 0 := by rw [← transpose_mul, kb, transpose_zero]
  obtain ⟨w,hw⟩ := lift_difference _ _ (by rw [rank_transpose,rk])
    (by rw [rank_transpose,kr]) kt 0 1 (by intro j; simp [pr.1,pr.2])
  have op (l) : R 1 l = -R 0 l :=
    opposite _ _ br 0 0 1 (by decide) (by simp [pr.1]) (by simp [pr.1])
      (by intro j a b; simp [pr.1,a,b]) l
  let Z (y) := K * letters A y * R
  let t (y) := (letters A y 0 0 - letters A y 1 0) -
    (letters A y 0 1 - letters A y 1 1)
  have eq (y l) : ((Z y)ᵀ *ᵥ w) l = R 0 l * t y := by
    unfold Z
    rw [transpose_mul,transpose_mul,← Matrix.mul_assoc]
    apply compress_pair Rᵀ (letters A y)ᵀ Kᵀ 0 1 0 1 (by decide) op _ w hw
    intro j u v
    have ne : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases ne with rfl|rfl|rfl
    · exact (basics h).2.1 y 0
    · exact (basics h).2.1 y 1
    · exact (basics h).2.1 y 2
  refine ⟨w,hw,?_⟩
  obtain ⟨y,hy,y00,y01,_,_⟩ := onto ![1,0,0,0]
  obtain ⟨z,hz,_,z01,_,_⟩ := onto ![0,1,0,0]
  obtain ⟨y10,y11,y20,y21⟩ := plane y hy
  obtain ⟨_,z11,_,z21⟩ := plane z hz
  have e1 := eq y 0
  have e2 := eq y 1
  have e3 := eq z 1
  simp [Z,mulVec,dotProduct,Fin.sum_univ_succ,y10,y11,y20,y21,y00,y01,z11,z21,z01]
    at e1 e2 e3
  exact coordinate_vanish _ _ _ _ _ e1 e2 e3

private lemma differences {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ} (h : triangle A) (hc : compression A R K)
    (s t : Fin 3) :
    ∃ x : Fin 3 → ℚ, R *ᵥ x = Pi.single (tailIndex s) 1 - Pi.single (tailIndex t) 1 ∧
      x 2 = 0 := by
  obtain ⟨w,hw,w0⟩ := dual_vector h hc
  obtain ⟨rk,br,_,rr,_,plane,onto⟩ := hc
  obtain ⟨_,zero,full⟩ := basics h
  have same (i) : letters A 1 i (tailIndex s) = letters A 1 i (tailIndex t) := by
    fin_cases i
    · exact (zero 1 s).1.trans (zero 1 t).1.symm
    · exact (zero 1 s).2.trans (zero 1 t).2.symm
    · exact (full 0 s).trans (full 0 t).symm
    · exact (full 1 s).trans (full 1 t).symm
    · exact (full 2 s).trans (full 2 t).symm
  obtain ⟨x,hx⟩ := lift_difference _ _ rk rr br _ _ same
  have e (y : Fin 6 → ℚ) : w ⬝ᵥ ((K * letters A y * R) *ᵥ x) = 0 := by
    rw [← mulVec_mulVec, hx, ← mulVec_mulVec, dotProduct_mulVec]
    rw [Matrix.mulVec_transpose] at hw
    rw [hw, sub_dotProduct, single_dotProduct, single_dotProduct]
    simp [Matrix.mulVec, dotProduct_sub, dotProduct_single, zero]
  refine ⟨x,hx,?_⟩
  by_contra nx
  obtain ⟨a,ha,_,_,a12,a22⟩ := onto ![0,0,1,0]
  obtain ⟨b,hb,_,_,b12,b22⟩ := onto ![0,0,0,1]
  obtain ⟨a10,a11,a20,a21⟩ := plane a ha
  obtain ⟨b10,b11,b20,b21⟩ := plane b hb
  have u := e a
  have v := e b
  simp [mulVec,dotProduct,Fin.sum_univ_succ,w0,a10,a11,a20,a21,b10,b11,b20,b21,
    a12,a22,b12,b22,nx] at u v
  have wz : w = 0 := by
    ext i
    fin_cases i
    · exact w0
    · exact u
    · exact v
  have bad := congrFun hw 0
  simp [wz] at bad

end SparseLetters

namespace SparseLetters

open Matrix SparseCompression

private lemma tail_weights {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ} (h : triangle A) (hc : compression A R K)
    (hd : (letters A signs).det ≠ 0) (l : Fin 3) (hl : l = 1 ∨ l = 2) :
    K l 2 = 0 ∧ K l 3 = 0 ∧ K l 4 = 0 := by
  obtain ⟨pr,zero,full⟩ := basics h
  have kb := hc.2.2.1
  have mass : K l 2 + K l 3 + K l 4 = 0 := by
    have e : (K * letters A 1) l 2 = 0 := by rw [kb]; rfl
    have e2 : letters A 1 2 2 = 1 := full 0 0
    have e3 : letters A 1 3 2 = 1 := full 1 0
    have e4 : letters A 1 4 2 = 1 := full 2 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, pr.1, pr.2, e2,e3,e4] at e
    linarith
  apply corner_vanish h hd ![K l 2,K l 3,K l 4] mass
  intro y hy i j
  obtain ⟨x,hx,x2⟩ := differences h hc i j
  obtain ⟨_,_,_,_,_,plane,_⟩ := hc
  obtain ⟨a,b,c,d⟩ := plane y hy
  have e : ((K * letters A y * R) *ᵥ x) l = 0 := by
    rcases hl with rfl|rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,a,b,c,d,x2]
  rw [← mulVec_mulVec, hx, ← mulVec_mulVec] at e
  have val (u : Fin 5) :
      (letters A y *ᵥ (Pi.single (tailIndex i) 1 - Pi.single (tailIndex j) 1)) u =
      letters A y u (tailIndex i) - letters A y u (tailIndex j) := by
    simp [Matrix.mulVec, dotProduct_sub, dotProduct_single]
  change (∑ u, K l u * (letters A y *ᵥ
    (Pi.single (tailIndex i) 1 - Pi.single (tailIndex j) 1)) u) = 0 at e
  simp [val,Fin.sum_univ_succ,zero] at e
  change K l 2 * (letters A y 2 (tailIndex i) - letters A y 2 (tailIndex j)) +
    K l 3 * (letters A y 3 (tailIndex i) - letters A y 3 (tailIndex j)) +
    K l 4 * (letters A y 4 (tailIndex i) - letters A y 4 (tailIndex j)) = 0
  simpa only [add_assoc] using e

private lemma no_triangle {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ} (h : triangle A) (hc : compression A R K)
    (hd : (letters A signs).det ≠ 0) : False := by
  have pr := (basics h).1
  have kb := hc.2.2.1
  let T (y) := letters A y * R
  let q (y) := T y 0 2 - T y 1 2
  have ratio (y l) (hl : l = 1 ∨ l = 2) :
      (K * letters A y * R) l 2 = K l 0 * q y := by
    obtain ⟨a,b,c⟩ := tail_weights h hc hd l hl
    have e : (K * letters A 1) l 0 = 0 := by rw [kb]; rfl
    simp [Matrix.mul_apply, Fin.sum_univ_succ, pr.1, pr.2, a,b,c] at e
    have n : K l 1 = -K l 0 := by linarith
    rw [Matrix.mul_assoc]
    change (K * T y) l 2 = _
    rw [Matrix.mul_apply]
    simp [Fin.sum_univ_succ, q, a,b,c,n]
    ring
  obtain ⟨_,_,_,_,_,_,onto⟩ := hc
  obtain ⟨y,_,_,_,y1,y2⟩ := onto ![0,0,1,0]
  obtain ⟨z,_,_,_,_,z2⟩ := onto ![0,0,0,1]
  have bad : (1 : ℚ) = 0 := coordinate_vanish 1 (K 1 0) (K 2 0) (q y) (q z)
    (y1.symm.trans (ratio y 1 (Or.inl rfl)))
    (mul_eq_zero.mp ((ratio y 2 (Or.inr rfl)).symm.trans y2))
    (z2.symm.trans (ratio z 2 (Or.inr rfl)))
  exact one_ne_zero bad

end SparseLetters

/- A matching transports the support to a matrix with unit diagonal. -/
namespace SmallSupport

open Finset

private lemma missingPair (M : Matrix (Fin 5) (Fin 5) ℚ) (hd : ∀ i, M i i = 1)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (hr : M.rank ≤ 2)
    (hs : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 16) :
    ∃ i j, M i j = 0 ∧ M j i = 0 := by
  let S := univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
  let T := S.image Prod.swap
  have ht : T.card = S.card := card_image_of_injective _ (Equiv.prodComm _ _).injective
  let d : Fin 5 → Fin 5 × Fin 5 := fun i => (i, i)
  have di : Function.Injective d := fun _ _ h => congrArg Prod.fst h
  have ds : univ.image d ⊆ S ∩ T := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    have hi : d i ∈ S := by simp [d, S, hd]
    exact mem_inter.mpr ⟨hi, mem_image.mpr ⟨d i, hi, rfl⟩⟩
  let Both (i j : Fin 5) := M i j ≠ 0 ∧ M j i ≠ 0
  have nn (i j) : 0 ≤ M i j := by rcases hb i j with e|e <;> simp [e]
  have triple (i j k : Fin 5) (ij : i < j) (jk : j < k) :
      ∃ a b, i ≤ a ∧ a < b ∧ b ≤ k ∧ Both a b := by
    by_cases a : Both i j
    · exact ⟨i,j,le_rfl,ij,jk.le,a⟩
    by_cases b : Both j k
    · exact ⟨j,k,ij.le,jk,le_rfl,b⟩
    by_cases c : Both i k
    · exact ⟨i,k,le_rfl,lt_trans ij jk,le_rfl,c⟩
    have z (u v) (h : ¬ Both u v) : M u v * M v u = 0 :=
      mul_eq_zero.mpr (by
        by_cases e : M u v = 0
        · exact Or.inl e
        · exact Or.inr (by by_contra k; exact h ⟨e,k⟩))
    have det : (M.submatrix ![i,j,k] ![i,j,k]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      change M i i * M j j * M k k - M i i * M j k * M k j -
        M i j * M j i * M k k + M i j * M j k * M k i +
        M i k * M j i * M k j - M i k * M j j * M k i ≠ 0
      simp only [hd,one_mul,mul_one,z _ _ a,z _ _ b,z _ _ c,sub_zero]
      linarith [mul_nonneg (mul_nonneg (nn i j) (nn j k)) (nn k i),
        mul_nonneg (mul_nonneg (nn i k) (nn j i)) (nn k j)]
    have small := (Matrix.rank_submatrix_le M ![i,j,k] ![i,j,k]).trans hr
    rw [Matrix.rank_of_det_ne_zero det, Fintype.card_fin] at small
    omega
  obtain ⟨i,j,_,ij,j2,b1⟩ := triple 0 1 2 (by decide) (by decide)
  obtain ⟨k,l,k2,kl,_,b2⟩ := triple 2 3 4 (by decide) (by decide)
  have m (a b) (ab : a ≠ b) (h : Both a b) : (a,b) ∈ (S ∩ T) \ univ.image d := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨by simp [S,h.1], ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨(b,a),by simp [S,h.2],rfl⟩
    · intro e
      obtain ⟨x,_,eq⟩ := mem_image.mp e
      exact ab ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq))
  let V : Finset (Fin 5 × Fin 5) := {(i,j),(j,i),(k,l)}
  have sub : V ⊆ (S ∩ T) \ univ.image d := by
    intro v hv
    simp only [V,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact m _ _ ij.ne b1
    · exact m _ _ ij.ne' ⟨b1.2,b1.1⟩
    · exact m _ _ kl.ne b2
  have vc : V.card = 3 := by
    apply card_eq_three.mpr
    refine ⟨(i,j),(j,i),(k,l),?_,?_,?_,rfl⟩
    · exact fun h => ij.ne (congrArg Prod.fst h)
    · exact fun h => (show i ≠ k by omega) (congrArg Prod.fst h)
    · exact fun h => (show i ≠ l by omega) (congrArg Prod.snd h)
  have dc := card_le_card sub
  rw [vc, card_sdiff_of_subset ds, card_image_of_injective _ di,
    card_univ, Fintype.card_fin] at dc
  have u := card_union_add_card_inter S T
  have size : S.card ≤ 16 := hs
  by_contra! hall
  have full : S ∪ T = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,j⟩
    by_cases h : M i j = 0
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i), by simp [S, hall i j h], rfl⟩)
    · exact mem_union_left _ (by simp [S, h])
  rw [full, card_univ, Fintype.card_prod, Fintype.card_fin] at u
  omega



private lemma splitSupport (M : Matrix (Fin 5) (Fin 5) ℚ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (hd : ∀ i, M i i = 1)
    (hr : M.rank ≤ 2)
    (hs : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 16) :
    ∃ J : Finset (Fin 5), J.card = 2 ∧
      (∀ i ∈ J, ∀ j ∈ J, M i j ≠ 0) ∧ (∀ i ∈ Jᶜ, ∀ j ∈ Jᶜ, M i j ≠ 0) ∧
      ((∀ i ∈ J, ∀ j ∈ Jᶜ, M i j = 0) ∨ (∀ i ∈ Jᶜ, ∀ j ∈ J, M i j = 0)) := by
  obtain ⟨p,q,pq,qp⟩ := missingPair M hd hb hr hs
  have factor (i j) : M i j = M i p * M p j + M i q * M q j := by
    have hz : (M.submatrix ![p,q,i] ![p,q,j]).det = 0 := by
      by_contra hn
      have h := (Matrix.rank_submatrix_le M ![p,q,i] ![p,q,j]).trans hr
      rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at h
      exact (by decide : ¬ (3 : ℕ) ≤ 2) h
    rw [Matrix.det_fin_three] at hz
    change M p p * M q q * M i j - M p p * M q j * M i q -
      M p q * M q p * M i j + M p q * M q j * M i p +
      M p j * M q p * M i q - M p j * M q q * M i p = 0 at hz
    rw [hd, hd, pq, qp] at hz
    linarith
  let J := univ.filter fun i => M i p * M p i = 1
  have across (i) : i ∉ J → M i q * M q i = 1 := by
    intro hi
    have e := factor i i
    rw [hd] at e
    have f : M i p * M p i ≠ 1 := by simpa [J] using hi
    have z : M i p * M p i = 0 := by
      rcases hb i p with a|a
      · rw [a, zero_mul]
      rcases hb p i with b|b
      · rw [b, mul_zero]
      simp [a,b] at f
    linarith
  have solid (r i j : Fin 5) (hi : M i r * M r i = 1) (hj : M j r * M r j = 1) :
      M i r * M r j = 1 := by
    have a : M i r = 1 := (hb i r).resolve_left (by intro h; simp [h] at hi)
    have b : M r j = 1 := (hb r j).resolve_left (by intro h; simp [h] at hj)
    simp [a,b]
  have hn (i j) : 0 ≤ M i j := by rcases hb i j with h|h <;> simp [h]
  let S := univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
  let U := J ×ˢ J ∪ Jᶜ ×ˢ Jᶜ
  have inc : U ⊆ S := by
    rintro ⟨i,j⟩ hu
    change (i,j) ∈ J ×ˢ J ∪ Jᶜ ×ˢ Jᶜ at hu
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change M i j ≠ 0
    rw [factor]
    rcases mem_union.mp hu with h|h
    · obtain ⟨hi,hj⟩ := mem_product.mp h
      rw [solid p i j (mem_filter.mp hi).2 (mem_filter.mp hj).2]
      linarith [mul_nonneg (hn i q) (hn q j)]
    · obtain ⟨hi,hj⟩ := mem_product.mp h
      rw [solid q i j (across i (mem_compl.mp hi)) (across j (mem_compl.mp hj))]
      linarith [mul_nonneg (hn i p) (hn p j)]
  have dis : Disjoint (J ×ˢ J) (Jᶜ ×ˢ Jᶜ) := by
    exact disjoint_left.mpr fun _ h k => (mem_compl.mp (mem_product.mp k).1) (mem_product.mp h).1
  have cnt : U.card = J.card * J.card + (5-J.card) * (5-J.card) := by
    dsimp only [U]
    rw [card_union_of_disjoint dis, card_product, card_product, card_compl, Fintype.card_fin]
  have few : S.card ≤ 16 := hs
  have bound := (card_le_card inc).trans few
  rw [cnt] at bound
  have jc := card_le_univ J
  rw [Fintype.card_fin] at jc
  have k : J.card = 2 ∨ J.card = 3 := by
    have step : ∀ x : Fin 6, x.val * x.val + (5-x.val) * (5-x.val) ≤ 16 →
        x.val = 2 ∨ x.val = 3 := by decide
    exact step ⟨J.card, by omega⟩ bound
  have ucard : U.card = 13 := by rw [cnt]; rcases k with h|h <;> rw [h]
  let cross (V W : Finset (Fin 5)) := S ∩ (V ×ˢ W)
  have empty (V W : Finset (Fin 5)) (cv : 1 < V.card) (cw : 1 < W.card)
      (fv : ∀ i ∈ V, ∀ j ∈ V, M i j ≠ 0) (fw : ∀ i ∈ W, ∀ j ∈ W, M i j ≠ 0)
      (once : (cross V W).card ≤ 1) : ∀ i ∈ V, ∀ j ∈ W, M i j = 0 := by
    intro i vi j wj
    by_contra ij
    obtain ⟨a,va,na⟩ := exists_mem_ne cv i
    obtain ⟨b,wb,nb⟩ := exists_mem_ne cw j
    have ex : (i,j) ∈ cross V W := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ij⟩,mem_product.mpr ⟨vi,wj⟩⟩
    have z (u v : Fin 5) (hu : u ∈ V) (hv : v ∈ W) (ne : (u,v) ≠ (i,j)) :
        M u v = 0 := by
      by_contra nz
      have e : (u,v) ∈ cross V W := mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,nz⟩,mem_product.mpr ⟨hu,hv⟩⟩
      exact ne (card_le_one.mp once _ e _ ex)
    have ib := z i b vi wb (fun e => nb (congrArg Prod.snd e))
    have aj := z a j va wj (fun e => na (congrArg Prod.fst e))
    have ab := z a b va wb (fun e => na (congrArg Prod.fst e))
    have ai := fv a va i vi
    have jb := fw j wj b wb
    have dn : (M.submatrix ![i,a,j] ![i,j,b]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      change M i i * M a j * M j b - M i i * M a b * M j j -
        M i j * M a i * M j b + M i j * M a b * M j i +
        M i b * M a i * M j j - M i b * M a j * M j i ≠ 0
      simp [aj,ab,ib,ij,ai,jb]
    have hsub := (Matrix.rank_submatrix_le M ![i,a,j] ![i,j,b]).trans hr
    rw [Matrix.rank_of_det_ne_zero dn, Fintype.card_fin] at hsub
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hsub
  have fc : ∀ i ∈ J, ∀ j ∈ J, M i j ≠ 0 := fun i u j v =>
    (mem_filter.mp (inc (mem_union_left _ ((mem_product (p := (i,j))).mpr ⟨u,v⟩)))).2
  have fd : ∀ i ∈ Jᶜ, ∀ j ∈ Jᶜ, M i j ≠ 0 := fun i u j v =>
    (mem_filter.mp (inc (mem_union_right _ ((mem_product (p := (i,j))).mpr ⟨u,v⟩)))).2
  have cr : cross J Jᶜ ∪ cross Jᶜ J ⊆ S \ U := by
    rintro ⟨x,y⟩ e
    rcases mem_union.mp e with h|h
    · obtain ⟨s,t⟩ := mem_inter.mp h
      have l : x ∈ J := (mem_product.mp t).1
      have r : y ∉ J := mem_compl.mp (mem_product.mp t).2
      exact mem_sdiff.mpr ⟨s,by simp [U,l,r]⟩
    · obtain ⟨s,t⟩ := mem_inter.mp h
      have l : x ∉ J := mem_compl.mp (mem_product.mp t).1
      have r : y ∈ J := (mem_product.mp t).2
      exact mem_sdiff.mpr ⟨s,by simp [U,l,r]⟩
  have cd : Disjoint (cross J Jᶜ) (cross Jᶜ J) := by
    exact disjoint_left.mpr fun _ h e =>
      (mem_compl.mp (mem_product.mp (mem_inter.mp e).2).1)
        (mem_product.mp (mem_inter.mp h).2).1
  have crossBound := card_le_card cr
  rw [card_union_of_disjoint cd, card_sdiff_of_subset inc, ucard] at crossBound
  have cj : 1 < J.card := by omega
  have cc : 1 < Jᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  have dir : (∀ i ∈ J, ∀ j ∈ Jᶜ, M i j = 0) ∨ (∀ i ∈ Jᶜ, ∀ j ∈ J, M i j = 0) := by
    by_cases h : (cross J Jᶜ).card ≤ 1
    · exact Or.inl (empty _ _ cj cc fc fd h)
    · exact Or.inr (empty _ _ cc cj fd fc (by omega))
  rcases k with h|h
  · exact ⟨J,h,fc,fd,dir⟩
  · refine ⟨Jᶜ,by rw [card_compl,Fintype.card_fin,h],fd,?_⟩
    rw [compl_compl]
    exact ⟨fc,dir.symm⟩

end SmallSupport

namespace SparseLetters

open Matrix

private def regular (A : Pattern) : Prop :=
  ∃ (R : Matrix (Fin 5) (Fin 3) ℚ) (K : Matrix (Fin 3) (Fin 5) ℚ),
    compression A R K ∧ (letters A signs).det ≠ 0

private lemma move {A : Pattern} (h : regular A) (u v : Equiv.Perm (Fin 5)) :
    regular (fun i j => A (u i) (v j)) := by
  obtain ⟨R,K,⟨r,br,kb,rr,kr,plane,onto⟩,hd⟩ := h
  let e := Equiv.refl (Fin 3)
  have lift (y) : letters (fun i j => A (u i) (v j)) y =
      (letters A y).submatrix u v := rfl
  have mult (y) : K.submatrix e u * letters (fun i j => A (u i) (v j)) y *
      R.submatrix v e = K * letters A y * R := by
    rw [lift, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  refine ⟨R.submatrix v e,K.submatrix e u,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [lift,Matrix.rank_submatrix,r]
  · rw [lift,Matrix.submatrix_mul_equiv,br]
    rfl
  · rw [lift,Matrix.submatrix_mul_equiv,kb]
    rfl
  · rw [Matrix.rank_submatrix,rr]
  · rw [Matrix.rank_submatrix,kr]
  · intro y hy
    rw [mult]
    exact plane y hy
  · intro w
    obtain ⟨y,hy,rest⟩ := onto w
    exact ⟨y,hy,by rw [mult]; exact rest⟩
  · have n (p : Equiv.Perm (Fin 5)) : (((Equiv.Perm.sign p : ℤˣ) : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (Equiv.Perm.sign p).ne_zero
    change (((letters A signs).submatrix u id).submatrix id v).det ≠ 0
    rw [det_permute',det_permute]
    exact mul_ne_zero (n v) (mul_ne_zero (n u) hd)

private lemma flip {A : Pattern} (h : regular A) :
    regular (fun i j => A j i) := by
  obtain ⟨R,K,⟨r,br,kb,rr,kr,plane,onto⟩,hd⟩ := h
  let e := Equiv.swap (0 : Fin 3) 2
  let f := Equiv.refl (Fin 5)
  have lift (y) : letters (fun i j => A j i) y = (letters A y)ᵀ := rfl
  have tr (y) : letters (fun i j => A j i) y = (letters A y)ᵀ.submatrix f f := rfl
  have mult (y) : Rᵀ.submatrix e f * letters (fun i j => A j i) y *
      Kᵀ.submatrix f e = (K * letters A y * R)ᵀ.submatrix e e := by
    rw [tr, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, transpose_mul,
      transpose_mul, Matrix.mul_assoc]
  refine ⟨Kᵀ.submatrix f e,Rᵀ.submatrix e f,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [lift,rank_transpose,r]
  · rw [tr,Matrix.submatrix_mul_equiv,← transpose_mul,kb,transpose_zero]
    rfl
  · rw [tr,Matrix.submatrix_mul_equiv,← transpose_mul,br,transpose_zero]
    rfl
  · rw [Matrix.rank_submatrix,rank_transpose,kr]
  · rw [Matrix.rank_submatrix,rank_transpose,rr]
  · intro y hy
    rw [mult]
    obtain ⟨a,b,c,d⟩ := plane y hy
    exact ⟨d,b,c,a⟩
  · intro v
    obtain ⟨y,hy,a,b,c,d⟩ := onto ![v 3,v 2,v 1,v 0]
    refine ⟨y,hy,?_⟩
    rw [mult]
    exact ⟨d,c,b,a⟩
  · rw [lift, det_transpose]
    exact hd

private lemma front (I : Finset (Fin 5)) (c : I.card = 2) :
    ∃ u : Equiv.Perm (Fin 5), ∀ i, u i ∈ I ↔ i = 0 ∨ i = 1 := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp c
  let p := Equiv.swap (0 : Fin 5) a
  let t := p.symm b
  have nt : (0 : Fin 5) ≠ t := by
    intro e
    have h := congrArg p e
    simp [t,p] at h
    exact ab h
  let u := (Equiv.swap 1 t).trans p
  have z : u 0 = a := by simp [u,p, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 5) ≠ 1 by decide) nt]
  have one : u 1 = b := by simp [u,t]
  refine ⟨u, fun i => ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact or_congr (z ▸ u.injective.eq_iff : u i = a ↔ i = 0)
    (one ▸ u.injective.eq_iff : u i = b ↔ i = 1)

end SparseLetters

theorem SparseLetters.signedMatching : ∀ (A : Fin 5 → Fin 5 → Option (Fin 6)), (Matrix.of (fun i j => (A i j).elim (0 : ℚ) (fun l => if l.val < 3 then (1 : ℚ) else -1))).det ≠ 0 → ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, (A (σ i) i).isSome = true := by
  intro A hd
  rw [Matrix.det_apply'] at hd
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ, fun i => ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)
  cases hs : A (σ i) i with
  | none => simp [Matrix.of_apply, hs] at hi
  | some a => rfl

namespace SparseLetters

open Matrix

private lemma hit {A : Pattern} (h : regular A) (frontRows :
    ∀ i : Fin 5, (i = 0 ∨ i = 1) → ∀ j, ((A i j).isSome = true ↔ j = 0 ∨ j = 1))
    (large : ∀ i j, (A (tailIndex i) (tailIndex j)).isSome = true) : False := by
  obtain ⟨R,K,hc,hd⟩ := h
  exact no_triangle
    ⟨fun j => ⟨frontRows 0 (.inl rfl) j, frontRows 1 (.inr rfl) j⟩,large⟩ hc hd

/-- The signed hypothesis rules out all supports of size at most sixteen. -/
theorem seventeen {A : Pattern} {R : Matrix (Fin 5) (Fin 3) ℚ}
    {K : Matrix (Fin 3) (Fin 5) ℚ} (hc : compression A R K)
    (hd : (letters A signs).det ≠ 0) : 17 ≤ cells A := by
  by_contra! h
  have hsize : (Finset.univ.filter fun p : Fin 5 × Fin 5 => (A p.1 p.2).isSome).card ≤ 16 :=
    show cells A ≤ 16 by omega
  have hr := hc.1
  have hmatch := signedMatching A hd
  obtain ⟨σ, hσ⟩ := hmatch
  let B : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => (A i j).elim 0 (1 : Fin 6 → ℚ)
  let M := B.submatrix σ id
  have hb (i j) : M i j = 0 ∨ M i j = 1 := by
    change (A (σ i) j).elim (0 : ℚ) (1 : Fin 6 → ℚ) = 0 ∨
      (A (σ i) j).elim (0 : ℚ) (1 : Fin 6 → ℚ) = 1
    cases A (σ i) j <;> simp
  have hm (i j) : M i j ≠ 0 ↔ (A (σ i) j).isSome = true := by
    change (A (σ i) j).elim (0 : ℚ) (1 : Fin 6 → ℚ) ≠ 0 ↔ _
    cases A (σ i) j <;> simp
  have diag (i) : M i i = 1 := (hb i i).resolve_left ((hm i i).mpr (hσ i))
  have rk : M.rank ≤ 2 := (Matrix.rank_submatrix_le B σ id).trans hr.le
  have size : (Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0).card ≤ 16 := by
    let S := Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 ≠ 0
    let e := Equiv.prodCongr σ (Equiv.refl (Fin 5))
    change S.card ≤ 16
    rw [← Finset.card_image_of_injective S e.injective]
    apply le_trans _ hsize
    apply Finset.card_le_card
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm _ _).mp (Finset.mem_filter.mp hp).2⟩
  obtain ⟨J,cJ,small,large,dir⟩ := SmallSupport.splitSupport M hb diag rk size
  obtain ⟨p,hp⟩ := front J cJ
  let A' := fun i j => A (σ (p i)) (p j)
  have reg : regular A' := move ⟨R,K,hc,hd⟩ (p.trans σ) p
  have inside (i : Fin 3) : p (tailIndex i) ∈ Jᶜ := by
    rw [Finset.mem_compl,hp]
    fin_cases i <;> decide
  have full (i j : Fin 3) : (A' (tailIndex i) (tailIndex j)).isSome = true :=
    (hm _ _).mp (large _ (inside i) _ (inside j))
  rcases dir with f|f
  · apply hit reg _ full
    intro i hi j
    change (A (σ (p i)) (p j)).isSome = true ↔ _
    rw [← hm, ← hp j]
    have pi := (hp i).mpr hi
    exact ⟨fun e => by
      by_contra n
      exact e (f _ pi _ (Finset.mem_compl.mpr n)), fun q => small _ pi _ q⟩
  · apply hit (flip reg) _ (fun i j => full j i)
    intro i hi j
    change (A (σ (p j)) (p i)).isSome = true ↔ _
    rw [← hm, ← hp j]
    have pi := (hp i).mpr hi
    exact ⟨fun e => by
      by_contra n
      exact e (f _ (Finset.mem_compl.mpr n) _ pi), fun q => small _ q _ pi⟩

end SparseLetters

namespace SparseLetters

open Matrix

/-- A singleton and four two-by-two blocks alternating between column and row labels. -/
def signedArray : Pattern :=
  ![![some 0, none, none, none, none],
    ![none, some 0, some 0, some 1, some 3],
    ![none, some 3, some 3, some 1, some 3],
    ![none, some 0, some 5, some 0, some 0],
    ![none, some 0, some 5, some 4, some 4]]

def rightSeventeen : Matrix (Fin 5) (Fin 3) ℚ :=
  !![0,0,0; 1,0,1; -1,0,0; 0,1,-1; 0,-1,0]

def leftSeventeen : Matrix (Fin 3) (Fin 5) ℚ :=
  !![0,-1,0,1,0; 0,1,-1,0,0; 0,0,0,-1,1]

theorem signedSize : cells signedArray = 17 := by decide +kernel

private lemma seventeenValues (y : Fin 6 → ℚ) : letters signedArray y =
    !![y 0,0,0,0,0; 0,y 0,y 0,y 1,y 3; 0,y 3,y 3,y 1,y 3;
      0,y 0,y 5,y 0,y 0; 0,y 0,y 5,y 4,y 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem signedDeterminant : (letters signedArray signs).det ≠ 0 := by
  let D := letters signedArray signs
  have prod : Dᵀ * D = Matrix.diagonal ![(1 : ℚ),4,4,4,4] := by decide +kernel
  have e := congrArg Matrix.det prod
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at e
  change D.det ≠ 0
  intro h
  norm_num [h,Fin.prod_univ_succ] at e

theorem signedCompression : compression signedArray rightSeventeen leftSeventeen := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · let U : Matrix (Fin 5) (Fin 2) ℚ := !![1,0; 0,1; 0,1; 0,1; 0,1]
    let V : Matrix (Fin 2) (Fin 5) ℚ := !![1,0,0,0,0; 0,1,1,1,1]
    have prod : letters signedArray 1 = U * V := by decide +kernel
    have sub : ((letters signedArray 1).submatrix ![0,2] ![0,2]).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      decide +kernel
    have h := Matrix.rank_submatrix_le (letters signedArray 1) ![0,2] ![0,2]
    rw [Matrix.rank_of_det_ne_zero sub, Fintype.card_fin] at h
    refine le_antisymm ?_ h
    rw [prod]
    exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)
  · decide +kernel
  · decide +kernel
  · have sub : (rightSeventeen.submatrix ![2,4,1] id).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      decide +kernel
    have h := Matrix.rank_submatrix_le rightSeventeen ![2,4,1] id
    rw [Matrix.rank_of_det_ne_zero sub, Fintype.card_fin] at h
    exact le_antisymm (by simpa using Matrix.rank_le_card_width rightSeventeen) h
  · have sub : (leftSeventeen.submatrix id ![2,4,1]).det ≠ 0 := by
      rw [Matrix.det_fin_three]
      decide +kernel
    have h := Matrix.rank_submatrix_le leftSeventeen id ![2,4,1]
    rw [Matrix.rank_of_det_ne_zero sub, Fintype.card_fin] at h
    exact le_antisymm (by simpa using Matrix.rank_le_card_height leftSeventeen) h
  · intro y _
    simp [Matrix.mul_apply, Fin.sum_univ_succ, seventeenValues, rightSeventeen, leftSeventeen]
  · intro v
    refine ⟨![0, -v 2-v 1, v 1-v 3-v 0, -v 2, -v 3, -v 0], ?_⟩
    simp [balanced, Matrix.mul_apply, Fin.sum_univ_succ, seventeenValues,
      rightSeventeen, leftSeventeen]
    ring

/-- The exact minimum with a nonzero determinant at the prescribed signs. -/
theorem leastSignedSize : IsLeast {n : ℕ | ∃ (A : Pattern) (R : Matrix (Fin 5) (Fin 3) ℚ)
    (K : Matrix (Fin 3) (Fin 5) ℚ), compression A R K ∧
      (letters A signs).det ≠ 0 ∧ cells A = n} 17 := by
  refine ⟨⟨signedArray,rightSeventeen,leftSeventeen,signedCompression,signedDeterminant,
    signedSize⟩,?_⟩
  rintro n ⟨A,R,K,hc,hd,rfl⟩
  exact seventeen hc hd

end SparseLetters
