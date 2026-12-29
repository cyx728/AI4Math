import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VectorSandwich

open Matrix Finset

private lemma cliqueBound {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) (C : Finset (Fin n))
    (hC : C.Nonempty) (hG : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (X : Matrix (Fin n) (Fin n) ℝ) (hx : X.PosSemidef) (diag : ∀ i, X i i = t - 1)
    (edge : ∀ i j, G.Adj i j → X i j ≤ -1) : (C.card : ℝ) ≤ t := by
  have nonneg := (hx.submatrix (fun i : ↥C => i.val)).dotProduct_mulVec_nonneg
    (fun _ => (1 : ℝ))
  have sumpos : 0 ≤ ∑ i : ↥C, ∑ j : ↥C, X i.val j.val := by
    simpa [Matrix.mulVec,dotProduct] using nonneg
  have row (i : ↥C) : (∑ j : ↥C, X i.val j.val) ≤ t - (C.card : ℝ) := by
    calc
      _ ≤ ∑ j : ↥C, ((if i = j then t else 0) - 1) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i = j
        · subst j
          simp [diag]
        · simpa [h] using edge _ _ (hG _ i.property _ j.property (fun e => h (Subtype.ext e)))
      _ = _ := by simp [Finset.sum_sub_distrib]
  have all := sumpos.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
  have b : 0 ≤ (C.card : ℝ) * (t - (C.card : ℝ)) := by
    rw [mul_sub,sub_nonneg]
    simpa using all
  have p : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hC
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right b p)

private lemma simplex (k : ℕ) :
    (Matrix.of fun i j : Fin k => (if i = j then (k : ℝ) else 0) - 1).PosSemidef := by
  let Y : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (if i = j then (k : ℝ) else 0) - 1
  change Y.PosSemidef
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [Y,eq_comm]
  intro x
  have row (i) : (Y *ᵥ x) i = (k : ℝ) * x i - ∑ j, x j := by
    simp [Matrix.mulVec,dotProduct,Y,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have ss : (∑ j, x j) ^ 2 ≤ (k : ℝ) * ∑ j, x j ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  have e : star x ⬝ᵥ (Y *ᵥ x) = (k : ℝ) * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2 := by
    simp only [star_trivial,dotProduct,row,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← pow_two]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  exact e.symm ▸ sub_nonneg.mpr ss

private lemma ofColoring {n k : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Colorable k) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ (∀ i, X i i = k - 1) ∧ (∀ i j, G.Adj i j → X i j = -1) := by
  obtain ⟨c⟩ := hc
  refine ⟨_, (simplex k).submatrix (fun i => c i), ?_, ?_⟩
  · intro i
    simp
  · intro i j h
    simp [c.valid h]

private lemma ordered {n k : ℕ} {G : SimpleGraph (Fin n)} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j l : Fin n, j < i → l < i → j ≠ l →
      G.Adj (σ j) (σ i) → G.Adj (σ l) (σ i) → G.Adj (σ j) (σ l))
    (cap : ∀ C : Finset (Fin n), C.Nonempty →
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) → C.card ≤ k) : G.Colorable k := by
  classical
  have build (m : ℕ) (hm : m ≤ n) :
      ∃ f : Fin n → Fin k, ∀ i j : Fin n, i.val < m → j.val < m →
        G.Adj (σ i) (σ j) → f i ≠ f j := by
    induction m with
    | zero =>
      exact ⟨fun _ => ⟨0,hk⟩, fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ m ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      let i : Fin n := ⟨m,hm⟩
      let S := Finset.univ.filter fun j => j < i ∧ G.Adj (σ j) (σ i)
      have smaller (j) (h : j ∈ S) := (Finset.mem_filter.mp h).2
      let T := insert i S
      have pair (u) (hu : u ∈ T) (v) (hv : v ∈ T) (ne : u ≠ v) :
          G.Adj (σ u) (σ v) := by
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact (smaller v ((Finset.mem_insert.mp hv).resolve_left ne.symm)).2.symm
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (smaller u hu).2
        exact hσ i u v (smaller u hu).1 (smaller v hv).1 ne (smaller u hu).2 (smaller v hv).2
      have bound : (T.image σ).card ≤ k := by
        apply cap
        · exact ⟨σ i, Finset.mem_image.mpr ⟨i, Finset.mem_insert_self _ _,rfl⟩⟩
        intro u hu v hv ne
        obtain ⟨u',h1,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v',h2,rfl⟩ := Finset.mem_image.mp hv
        exact pair _ h1 _ h2 (fun e => ne (congrArg σ e))
      have ii : i ∉ S := fun h => (lt_irrefl _) (smaller _ h).1
      dsimp only [T] at bound
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_insert_of_notMem ii] at bound
      have few : (S.image f).card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ,Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le bound
      obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card few
      have avoid (u) (hu : u < i) (a : G.Adj (σ u) (σ i)) : f u ≠ c := fun e =>
        hc (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,a⟩,e⟩)
      refine ⟨Function.update f i c, ?_⟩
      intro u v hu hv a
      have diff : u ≠ v := fun e => a.ne (congrArg σ e)
      have im : i.val = m := rfl
      by_cases eu : u = i
      · subst u
        rw [Function.update_self, Function.update_of_ne diff.symm]
        exact (avoid v (by omega) a.symm).symm
      rw [Function.update_of_ne eu]
      by_cases ev : v = i
      · subst v
        rw [Function.update_self]
        exact avoid u (by omega) a
      rw [Function.update_of_ne ev]
      exact hf u v (by omega) (by omega) a
  obtain ⟨f,hf⟩ := build n le_rfl
  refine ⟨SimpleGraph.Coloring.mk (fun i => f (σ.symm i)) ?_⟩
  intro u v a
  exact hf _ _ (Fin.isLt _) (Fin.isLt _) (by simpa using a)

end VectorSandwich

theorem OG.S4556bc95f1b9b2e38cdb1272aabd774b : open Classical in
let Vec : (n : ℕ) → SimpleGraph (Fin n) → ℝ → Prop :=
  fun n G t =>
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ (∀ u, X u u = t - 1) ∧ (∀ u v, G.Adj u v → X u v ≤ -1)
let StrictVec : (n : ℕ) → SimpleGraph (Fin n) → ℝ → Prop :=
  fun n G t =>
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosSemidef ∧ (∀ u, X u u = t - 1) ∧ (∀ u v, G.Adj u v → X u v = -1)
(∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℝ) (C : Finset (Fin n)),
  C.Nonempty → (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) → Vec n G t → (C.card : ℝ) ≤ t) ∧
(∀ (n k : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ k → G.Colorable k → StrictVec n G (k : ℝ)) ∧
(∀ (n1 n2 : ℕ) (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2)) (φ : Fin n1 → Fin n2) (t : ℝ),
  (∀ u v, G1.Adj u v → G2.Adj (φ u) (φ v)) →
  (StrictVec n2 G2 t → StrictVec n1 G1 t) ∧ (Vec n2 G2 t → Vec n1 G1 t)) ∧
(∀ (n k : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ k →
  (∃ σ : Equiv.Perm (Fin n), ∀ i j l : Fin n, j < i → l < i → j ≠ l →
    G.Adj (σ j) (σ i) → G.Adj (σ l) (σ i) → G.Adj (σ j) (σ l)) →
  (Vec n G (k : ℝ) ↔ G.Colorable k) ∧ (StrictVec n G (k : ℝ) ↔ G.Colorable k)) := by
  intro Vec StrictVec
  have upper (n k : ℕ) (G : SimpleGraph (Fin n)) (c : G.Colorable k) :
      StrictVec n G (k : ℝ) := VectorSandwich.ofColoring G c
  have lower (n) (G : SimpleGraph (Fin n)) (t : ℝ) (C : Finset (Fin n))
      (hC : C.Nonempty) (hcl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
      (v : Vec n G t) : (C.card : ℝ) ≤ t := by
    obtain ⟨X,hx,d,e⟩ := v
    exact VectorSandwich.cliqueBound G t C hC hcl X hx d e
  refine ⟨lower,fun n k G _ c => upper n k G c,?_,?_⟩
  · intro n1 n2 G1 G2 φ t hom
    constructor
    · rintro ⟨X,hx,d,e⟩
      exact ⟨X.submatrix φ φ,hx.submatrix φ,fun i => d (φ i),
        fun i j a => e _ _ (hom i j a)⟩
    · rintro ⟨X,hx,d,e⟩
      exact ⟨X.submatrix φ φ,hx.submatrix φ,fun i => d (φ i),
        fun i j a => e _ _ (hom i j a)⟩
  · rintro n k G hk ⟨σ,hσ⟩
    have relax : StrictVec n G (k : ℝ) → Vec n G (k : ℝ) := by
      rintro ⟨X,hx,d,e⟩
      exact ⟨X,hx,d,fun i j h => (e i j h).le⟩
    have back (v : Vec n G (k : ℝ)) : G.Colorable k := by
      apply VectorSandwich.ordered hk σ hσ
      intro C c h
      exact_mod_cast lower n G (k : ℝ) C c h v
    exact ⟨⟨back,fun c => relax (upper n k G c)⟩,
      ⟨fun s => back (relax s),upper n k G⟩⟩
