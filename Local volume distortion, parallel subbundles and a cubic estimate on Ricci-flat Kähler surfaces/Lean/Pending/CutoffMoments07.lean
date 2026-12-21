module
public import Pending.CutoffLimit06
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Pass to the regular locus at each fixed cutoff before shrinking the cutoff.
The bound on the moving metrics may depend arbitrarily on the cutoff. -/
public section
open MeasureTheory Filter
open scoped Topology
namespace CYDistortion
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem first_second_moments {f : ℕ → X → ℝ} {g : X → ℝ} {C : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (f j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) ∧
    Tendsto (fun j => ∫ x, (f j x)^2 ∂μ) atTop (𝓝 (∫ x, (g x)^2 ∂μ)) := by
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const _) hb hl,?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => C^2)
    (fun j => (hm j).pow 2) (integrable_const _) ?_ ?_
  · intro j
    filter_upwards [hb j] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · filter_upwards [hl] with x hx
    exact hx.pow 2

/-- The limiting cutoff length equals one eventually away from a null set.
Only pointwise convergence is used for the first limit. -/
theorem cutoff_from_regular_locus (A : ℕ → Set (X → ℝ)) (f : ℕ → X → ℝ)
    (z w : ℕ → ℕ → X → ℝ) (flat : ℕ → X → ℝ)
    (hf : ∀ j, f j ∈ A j)
    (hA : ∀ j, ∀ g ∈ A j, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1)
    (hmix : ∀ m j, ∀ᵐ x ∂μ, w m j x ≤ f j x * z m j x)
    (hw : ∀ m j, 1 ≤ ∫ x, w m j x ∂μ)
    (hz : ∀ m j, AEStronglyMeasurable (z m j) μ)
    (hb : ∀ m, ∃ C : ℝ, ∀ j, ∀ᵐ x ∂μ, ‖z m j x‖ ≤ C)
    (hl : ∀ m, ∀ᵐ x ∂μ, Tendsto (fun j => z m j x) atTop (𝓝 (flat m x)))
    (hm : ∀ m, AEStronglyMeasurable (flat m) μ)
    (hu : ∃ C : ℝ, ∀ m, ∀ᵐ x ∂μ, ‖flat m x‖ ≤ C)
    (he : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, flat m x = 1) :
    Tendsto (fun j => ∫ x, (f j x-1)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun j => cutoffFamilyScore μ (A j)) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := hu
  have hp : ∀ᵐ x ∂μ, Tendsto (fun m => flat m x) atTop (𝓝 (1:ℝ)) := by
    filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm)
  have hflat := first_second_moments (g := fun _ => 1) hm hC hp
  have hreg (m : ℕ) := first_second_moments (g := flat m)
    (hz m) (Classical.choose_spec (hb m)) (hl m)
  exact cutoff_family_limit A f z w (fun m => ∫ x, flat m x ∂μ)
    (fun m => ∫ x, (flat m x)^2 ∂μ) hf hA hmix hw
    (fun m => (hreg m).1) (fun m => (hreg m).2)
    (by simpa using hflat.1) (by simpa using hflat.2)

end CYDistortion
