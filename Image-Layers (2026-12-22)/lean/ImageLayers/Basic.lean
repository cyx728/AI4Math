import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Squared impulse loss on a common diagonal.  All kernels are real.
A layout is an explicit bijection of entries which fixes that diagonal. -/
noncomputable section
open Finset
namespace ImageLayers
variable {P : Type} [DecidableEq P]

abbrev Kernel (P : Type) := P × P → ℝ

structure Layout (P : Type) where
  perm : Equiv.Perm (P × P)
  fix : ∀ i, perm (i,i) = (i,i)

def straight (P : Type) : Layout P := ⟨Equiv.refl _, fun _ => rfl⟩

def Factor (L : Layout P) (g : Kernel P) : Prop :=
  ∃ a b : P → ℝ, ∀ i j, g (L.perm (i,j)) = a i * b j

def diag (w : P → ℝ) : Kernel P := fun z => if z.1 = z.2 then w z.1 else 0

def dot [Fintype P] (g h : Kernel P) : ℝ := ∑ z, g z * h z
def energy [Fintype P] (g : Kernel P) : ℝ := ∑ z, (g z)^2
def tr [Fintype P] (g : Kernel P) : ℝ := ∑ i, g (i,i)
def loss [Fintype P] (w : P → ℝ) (g : Kernel P) : ℝ :=
  ∑ z, (diag w z - g z)^2

def spike (i : P) (v : ℝ) : Kernel P := fun z => if z = (i,i) then v else 0

theorem spike_nonneg {v : ℝ} (hv : 0 ≤ v) (i : P) : 0 ≤ spike i v := by
  intro z
  simp only [Pi.zero_apply, spike]
  split <;> simp [hv]

omit [DecidableEq P] in
theorem factor_zero (L : Layout P) : Factor L 0 := by
  exact ⟨0, 0, by simp⟩

theorem factor_spike (L : Layout P) (i : P) (v : ℝ) : Factor L (spike i v) := by
  refine ⟨fun x => if x = i then v else 0, fun y => if y = i then 1 else 0, ?_⟩
  intro x y
  have h : L.perm (x,y) = (i,i) ↔ (x,y) = (i,i) :=
    (congrArg (fun z => L.perm (x,y) = z) (L.fix i)).symm.to_iff.trans L.perm.injective.eq_iff
  simp only [spike, h, Prod.mk.injEq]
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy]

variable [Fintype P]

theorem diag_dot (w : P → ℝ) (g : Kernel P) :
    dot (diag w) g = ∑ i, w i * g (i,i) := by
  simp [dot, Fintype.sum_prod_type, diag, ite_mul]

theorem diag_energy (w : P → ℝ) : energy (diag w) = ∑ i, (w i)^2 := by
  simp [energy, Fintype.sum_prod_type, diag, ite_pow]

theorem dot_spike (g : Kernel P) (i : P) (v : ℝ) :
    dot g (spike i v) = g (i,i) * v := by
  simp [dot, spike, mul_ite]

theorem energy_spike (i : P) (v : ℝ) : energy (spike i v) = v^2 := by
  simp [energy, spike, ite_pow]

theorem loss_expand (w : P → ℝ) (h g : Kernel P) :
    loss w (h + g) = loss w h + energy g - 2 * dot (diag w - h) g := by
  simp only [loss, energy, dot, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem loss_one (g : Kernel P) :
    loss (fun _ => 1) g = (Fintype.card P : ℝ) + energy g - 2 * tr g := by
  have h := loss_expand (fun _ => 1) 0 g
  have e : loss (fun _ : P => 1) 0 = (Fintype.card P : ℝ) := by
    simpa [loss, energy] using diag_energy (fun _ : P => 1)
  simpa [e, diag_dot, tr] using h

omit [DecidableEq P] in
theorem factor_trace_sq {L : Layout P} {g : Kernel P} (h : Factor L g) :
    tr g ^ 2 ≤ energy g := by
  obtain ⟨a,b,h⟩ := h
  have t : tr g = ∑ i, a i * b i :=
    sum_congr rfl fun i _ => by rw [← h, L.fix]
  have e : energy g = (∑ i, a i ^ 2) * ∑ j, b j ^ 2 := by
    unfold energy
    rw [← Equiv.sum_comp L.perm (fun z => g z ^ 2), Fintype.sum_prod_type]
    rw [sum_mul]
    simp only [h, mul_pow, mul_sum]
  rw [t, e]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- A signed layer can beat the nonnegative width law only through cancellation. -/
theorem signed_bound {B : Type} [Fintype B] (g : B → Kernel P)
    (h : ∀ b, ∃ L, Factor L (g b)) {c : ℝ} (hc : 0 < c)
    (hs : (∑ b, energy (g b)) ≤ c * energy (∑ b, g b)) :
    (Fintype.card P : ℝ) - c * Fintype.card B ≤ loss (fun _ => 1) (∑ b, g b) := by
  have ht : tr (∑ b, g b) = ∑ b, tr (g b) := by
    simp only [tr, Finset.sum_apply]
    rw [sum_comm]
  have bound : ∑ b, 2 * c * tr (g b) ≤ ∑ b, (c^2 + energy (g b)) := by
    refine sum_le_sum fun b _ => ?_
    obtain ⟨L,hL⟩ := h b
    nlinarith [factor_trace_sq hL, sq_nonneg (c - tr (g b))]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at bound
  rw [loss_one, ht]
  apply le_of_mul_le_mul_left _ hc
  linarith

end ImageLayers
