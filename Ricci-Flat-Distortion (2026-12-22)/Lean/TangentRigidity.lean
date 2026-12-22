module

public import Volume
public import Infinitesimal

public section

open MeasureTheory
open scoped BigOperators

namespace CYDistortion

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- On a connected space of full measure support, equality in a nonzero
closed-event volume bound forces the event everywhere and the cost constant. -/
theorem closed_event_budget_equality {E : Set X} {F : X → ℝ} {a : ℝ}
    (hE : IsClosed E) (hF : Integrable F μ) (hcont : Continuous F)
    (h0 : ∀ x, 0 ≤ F x) (ha : 0 < a) (hEF : ∀ x ∈ E, a ≤ F x)
    (hpos : 0 < ∫ x, F x ∂μ) (heq : a * μ.real E = ∫ x, F x ∂μ) :
    E = Set.univ ∧ ∀ x, F x = a := by
  have hEin : μ E ≠ 0 := by
    intro hz
    have hreal : μ.real E = 0 := (measureReal_eq_zero_iff (measure_ne_top μ E)).mpr hz
    rw [hreal, mul_zero] at heq
    exact hpos.ne' heq.symm
  have hEout : μ Eᶜ = 0 := by
    by_contra hout
    exact (strict_event_volume_budget hE.measurableSet hEin hout hF hcont h0 ha hEF).ne heq
  have hAll : E = Set.univ := Set.compl_empty_iff.mp ((hE.isOpen_compl.measure_eq_zero_iff μ).mp hEout)
  refine ⟨hAll, ?_⟩
  rw [hAll] at heq hEF
  have hle : (fun _ : X => a) ≤ᵐ[μ] F := Filter.Eventually.of_forall (fun x => hEF x (Set.mem_univ x))
  have hint : (∫ _ : X, a ∂μ) = ∫ x, F x ∂μ := by
    simpa only [integral_const, smul_eq_mul, mul_comm a] using heq
  have hevery := Measure.eq_of_ae_eq
    ((integral_eq_iff_of_ae_le (integrable_const a) hF hle).mp hint) continuous_const hcont
  exact fun x => (congrFun hevery x).symm

/-- Squared Hermitian norm in any split eigenbasis of a tangent metric variation. -/
noncomputable def tangentEnergy {k l : ℕ} (a : X → Fin k → ℝ) (b : X → Fin l → ℝ)
    (x : X) : ℝ := (∑ i, (a x i)^2) + (∑ j, (b x j)^2)

/-- Global equality for the closed threshold event forces the pointwise
two-level extremizer at every point. The selected block is allowed either sign. -/
theorem tangent_budget_equality_forces_splitting_spectrum {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) {t : ℝ} (ht : 0 < t)
    (a : X → Fin k → ℝ) (b : X → Fin l → ℝ) (v : X → ℝ)
    (hv : Continuous (fun x => |v x|)) (hF : Integrable (tangentEnergy a b) μ)
    (hcont : Continuous (tangentEnergy a b))
    (balance : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hmean : ∀ x, (∑ i, a x i) = (k : ℝ) * v x)
    (hpos : 0 < ∫ x, tangentEnergy a b x ∂μ)
    (heq : (((k : ℝ) + (k : ℝ)^2/l)*t^2) * μ.real {x | t ≤ |v x|} =
      ∫ x, tangentEnergy a b x ∂μ) :
    ∀ x, (v x = t ∨ v x = -t) ∧ (∀ i, a x i = v x) ∧
      (∀ j, b x j = -((k : ℝ)*v x/l)) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have costpos : 0 < ((k : ℝ) + (k : ℝ)^2/l)*t^2 :=
    mul_pos (add_pos_of_pos_of_nonneg hk' (div_nonneg (sq_nonneg _) (Nat.cast_nonneg l)))
      (sq_pos_of_pos ht)
  have nonneg : ∀ x, 0 ≤ tangentEnergy a b x := fun x =>
    add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg (a x i)))
      (Finset.sum_nonneg (fun j _ => sq_nonneg (b x j)))
  have hEF : ∀ x ∈ {x | t ≤ |v x|}, ((k : ℝ) + (k : ℝ)^2/l)*t^2 ≤ tangentEnergy a b x := by
    intro x hx
    apply tracefree_energy_threshold hk hl (a x) (b x) ht.le (balance x)
    rw [hmean x, abs_mul, abs_of_pos hk']
    exact mul_le_mul_of_nonneg_left hx hk'.le
  obtain ⟨hAll, hcost⟩ := closed_event_budget_equality
    (isClosed_le continuous_const hv) hF hcont nonneg costpos hEF hpos heq
  intro x
  have hx : x ∈ {x | t ≤ |v x|} := hAll ▸ Set.mem_univ x
  exact (tracefree_energy_equality_iff hk hl (a x) (b x) ht.le hx (balance x) (hmean x)).mp (hcost x)

end CYDistortion
