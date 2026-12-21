import ImageLayers.Optimum
import Mathlib.Algebra.Group.Fin.Basic

/-! Relabeling the input, actual impulse tests, and the two physical pairings. -/
noncomputable section
open Finset
namespace ImageLayers
variable {P A : Type}

def applyImage [Fintype P] (f : Kernel P) (x : P → ℝ) (i : P) := ∑ j, f (i,j) * x j

def test [Fintype P] (t f : Kernel P) := ∑ z, (t z - f z)^2

theorem impulse_test [DecidableEq P] [Fintype P] (t f : Kernel P) :
    (∑ j, ∑ i, (applyImage t (fun k => if k = j then 1 else 0) i -
      applyImage f (fun k => if k = j then 1 else 0) i)^2) = test t f := by
  simp [applyImage,mul_ite,test,Fintype.sum_prod_type]
  rw [sum_comm]

def reindex (e : Equiv.Perm P) (f : Kernel P) : Kernel P :=
  fun z => f (z.1,e z.2)

def pullback (e : Equiv.Perm P) (g : Kernel P) : Kernel P := reindex e.symm g

theorem cancel_reindex (e : Equiv.Perm P) (g : Kernel P) :
    reindex e (pullback e g) = g := by
  funext z
  simp [reindex,pullback]

theorem test_reindex [Fintype P] (e : Equiv.Perm P) (t f : Kernel P) :
    test (reindex e t) (reindex e f) = test t f :=
  Equiv.sum_comp ((Equiv.refl P).prodCongr e) (fun z => (t z - f z)^2)

theorem energy_reindex [Fintype P] (e : Equiv.Perm P) (f : Kernel P) :
    energy (reindex e f) = energy f :=
  Equiv.sum_comp ((Equiv.refl P).prodCongr e) (fun z => f z ^ 2)

def move [DecidableEq P] (e : Equiv.Perm P) : Kernel P :=
  fun z => if e z.1 = z.2 then 1 else 0

theorem apply_move [DecidableEq P] [Fintype P] (e : Equiv.Perm P) (x : P → ℝ) (i : P) :
    applyImage (move e) x i = x (e i) := by
  simp [applyImage,move,ite_mul]

theorem move_loss [DecidableEq P] [Fintype P] (e : Equiv.Perm P) (f : Kernel P) :
    test (move e) f = loss (fun _ => 1) (reindex e f) := by
  have h : reindex e (move e) = diag (fun _ => 1) := by
    funext z
    simp [reindex,move,diag]
  rw [← test_reindex e, h]
  rfl

theorem move_energy [DecidableEq P] [Fintype P] (e : Equiv.Perm P) :
    energy (move e) = (Fintype.card P : ℝ) := by
  have h : reindex e (move e) = diag (fun _ => 1) := by
    funext z
    simp [reindex,move,diag]
  rw [← energy_reindex e, h, diag_energy]
  simp

def cross (A : Type) : Layout (A × A) where
  perm := {
    toFun := fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2))
    invFun := fun z => ((z.1.1,z.2.2),(z.2.1,z.1.2))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  fix := fun _ => rfl

def ordinary (f : Kernel (A × A)) : Prop :=
  ∃ a b : A × A → ℝ, ∀ i j k l, f ((i,j),(k,l)) = a (i,j) * b (k,l)

def crossed (f : Kernel (A × A)) : Prop :=
  ∃ a b : A × A → ℝ, ∀ i j k l, f ((i,j),(k,l)) = a (i,l) * b (k,j)

theorem ordinary_iff (p q : Equiv.Perm A) (f : Kernel (A × A)) :
    Factor (straight _) (reindex (p.prodCongr q) f) ↔ ordinary f := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a, fun y => b (p.symm y.1,q.symm y.2), ?_⟩
    intro i j k l
    simpa [straight,reindex] using h (i,j) (p.symm k,q.symm l)
  · rintro ⟨a,b,h⟩
    exact ⟨a,fun y => b (p y.1,q y.2), fun x y => h x.1 x.2 (p y.1) (q y.2)⟩

theorem crossed_iff (p q : Equiv.Perm A) (f : Kernel (A × A)) :
    Factor (cross A) (reindex (p.prodCongr q) f) ↔ crossed f := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨fun x => a (x.1,q.symm x.2), fun y => b (p.symm y.1,y.2), ?_⟩
    intro i j k l
    simpa [cross,reindex] using h (i,q.symm l) (p.symm k,j)
  · rintro ⟨a,b,h⟩
    exact ⟨fun x => a (x.1,q x.2),fun y => b (p y.1,y.2),
      fun x y => h x.1 y.2 (p y.1) (q x.2)⟩

def exchange (p q : Equiv.Perm A) : Equiv.Perm (A × A) :=
  (Equiv.prodComm A A).trans (p.prodCongr q)

theorem exchange_one [DecidableEq A] (p q : Equiv.Perm A) :
    crossed (move (exchange p q)) ∧ 0 ≤ move (exchange p q) := by
  constructor
  · refine ⟨fun x => if q x.1 = x.2 then 1 else 0,
      fun y => if p y.2 = y.1 then 1 else 0, ?_⟩
    intro i j k l
    by_cases h : p j = k <;> by_cases h' : q i = l <;> simp [move,exchange,h,h']
  · intro z
    simp only [Pi.zero_apply,move]
    split <;> simp

theorem shift_one [DecidableEq A] (p q : Equiv.Perm A) :
    ∃ a b : A × A → ℝ, ∀ i j k l,
      move (p.prodCongr q) ((i,j),(k,l)) = a (i,k) * b (j,l) := by
  refine ⟨fun x => if p x.1 = x.2 then 1 else 0,fun y => if q y.1 = y.2 then 1 else 0,?_⟩
  intro i j k l
  by_cases h : p i = k <;> by_cases h' : q j = l <;> simp [move,h,h']

theorem permuted_optimum [Fintype P] [DecidableEq P] (e : Equiv.Perm P) (ls : List (Layout P)) :
    ∃ f, Fits (ls.map full) (reindex e f) ∧
      test (move e) f = ((Fintype.card P - ls.length : ℕ) : ℝ) ∧
      ∀ g, Fits (ls.map full) (reindex e g) → test (move e) f ≤ test (move e) g := by
  obtain ⟨f,hf,he,hm⟩ := unit_optimum ls
  refine ⟨pullback e f,?_,?_,?_⟩
  · rwa [cancel_reindex]
  · rwa [move_loss,cancel_reindex]
  · intro g hg
    rw [move_loss,move_loss,cancel_reindex]
    exact hm _ hg

def banks (A : Type) (m v : ℕ) : List (Layout (A × A)) :=
  List.replicate m (straight _) ++ List.replicate v (cross A)

def shift {d : ℕ} [NeZero d] (a b : Fin d) :=
  (Equiv.addRight a).prodCongr (Equiv.addRight b)

def quarter (d : ℕ) : Equiv.Perm (Fin d × Fin d) :=
  exchange Fin.revPerm (Equiv.refl _)

theorem quarter_exact (d : ℕ) :
    crossed (move (quarter d)) ∧ 0 ≤ move (quarter d) ∧
    test (move (quarter d)) (move (quarter d)) = 0 := by
  exact ⟨(exchange_one _ _).1,(exchange_one _ _).2, by simp [test]⟩

theorem shift_optimum {d : ℕ} [NeZero d] (a b : Fin d) (m v : ℕ) :
    ∃ f, Fits ((banks (Fin d) m v).map full) (reindex (shift a b) f) ∧
      test (move (shift a b)) f = ((d*d - (m+v) : ℕ) : ℝ) ∧
      ∀ g, Fits ((banks (Fin d) m v).map full) (reindex (shift a b) g) →
        test (move (shift a b)) f ≤ test (move (shift a b)) g := by
  have h := permuted_optimum (shift a b) (banks (Fin d) m v)
  have bLen : (banks (Fin d) m v).length = m+v := by simp [banks]
  rw [bLen,Fintype.card_prod,Fintype.card_fin] at h
  exact h

theorem relative_shift {d : ℕ} [NeZero d] (a b : Fin d) (m v : ℕ) :
    ∃ f, Fits ((banks (Fin d) m v).map full) (reindex (shift a b) f) ∧
      test (move (shift a b)) f / energy (move (shift a b)) =
        ((d*d - (m+v) : ℕ) : ℝ) / (d : ℝ)^2 ∧
      ∀ g, Fits ((banks (Fin d) m v).map full) (reindex (shift a b) g) →
        test (move (shift a b)) f / energy (move (shift a b)) ≤
          test (move (shift a b)) g / energy (move (shift a b)) := by
  obtain ⟨f,hf,he,hm⟩ := shift_optimum a b m v
  refine ⟨f,hf,?_,fun g hg => div_le_div_of_nonneg_right (hm g hg) ?_⟩
  · rw [he,move_energy,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two]
  · rw [move_energy]
    positivity

theorem example32 :
    ((32*32 - (32+32) : ℕ) : ℝ) / (32 : ℝ)^2 = 15/16 := by norm_num

end ImageLayers
