module
public import Pending.LinePairing07
public import Pending.CompactProfile07
public import Pending.CutoffMoments07
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compute the mixed cutoff inequality by polarization. The primitive
part of the comparison is enough, even when its trace is nonzero. -/
public section
open Filter MeasureTheory
open scoped Topology
namespace CYDistortion.Secant
set_option maxHeartbeats 1100000
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {V : X → Type*}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

/-- The class of the cutoff representative in a unit primitive direction.
Its trace component need not be small for the estimate below. -/
@[expose] noncomputable def resolvedClass (H : LineForm V) (c : ℝ) : LineForm V :=
  { H with t := ContinuousMap.const _ c, z := Real.sqrt (1+c^2) • H.z }

theorem polar_cutoff (H Z : LineForm V) (c : ℝ)
    (ht : ∀ x, H.t x = 0) (hh : ∀ x, 0 ≤ H.z x) (hz : ∀ x, 0 ≤ Z.z x)
    (hu : (∫ x, (H.z x)^2 ∂μ) = 1)
    (he : (∫ x, polar H Z x ∂μ) = ∫ x, polar H (resolvedClass H c) x ∂μ) :
    (∀ x, -polar H Z x ≤ H.z x * Z.z x) ∧
    (∫ x, -polar H Z x ∂μ) = Real.sqrt (1+c^2) := by
  constructor
  · intro x
    have hs := lineCos_sq (H.P x) (Z.P x)
    have hc : lineCos (H.P x) (Z.P x) ≤ 1 := by nlinarith
    rw [polar,ht,zero_mul,zero_sub,neg_neg]
    exact mul_le_of_le_one_right (mul_nonneg (hh x) (hz x)) hc
  · have hpt (x : X) :
        polar H (resolvedClass H c) x = -(Real.sqrt (1+c^2)*(H.z x)^2) := by
      simp only [polar,resolvedClass,ht,zero_mul,zero_sub,ContinuousMap.smul_apply,
        smul_eq_mul,lineCos_self _ (H.rank x)]
      ring
    rw [integral_neg,he]
    simp_rw [hpt]
    rw [integral_neg,integral_const_mul,hu,mul_one,neg_neg]

/-- Concentration of the whole variational supremum from normalized
primitive fields and cutoff representatives with matching periods. -/
theorem boundary_by_cutoff_periods [CompactSpace X] (A : ℕ → Set C(X,ℝ)) (H : ℕ → LineForm V)
    (Z : ℕ → ℕ → LineForm V) (c : ℕ → ℝ) (flat : ℕ → X → ℝ)
    (hu : ∀ j, unitProfiles μ (A j)) (hh : ∀ j, (H j).z ∈ A j)
    (ht : ∀ j x, (H j).t x = 0) (hz : ∀ m j x, 0 ≤ (Z m j).z x)
    (he : ∀ m j, (∫ x, polar (H j) (Z m j) x ∂μ) =
      ∫ x, polar (H j) (resolvedClass (H j) (c j)) x ∂μ)
    (hb : ∀ m, ∃ C : ℝ, ∀ j, ∀ᵐ x ∂μ, ‖(Z m j).z x‖ ≤ C)
    (hl : ∀ m, ∀ᵐ x ∂μ, Tendsto (fun j => (Z m j).z x) atTop (𝓝 (flat m x)))
    (hm : ∀ m, AEStronglyMeasurable (flat m) μ)
    (hf : ∃ C : ℝ, ∀ m, ∀ᵐ x ∂μ, ‖flat m x‖ ≤ C)
    (hend : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, flat m x = 1) :
    Tendsto (fun j => ∫ x, ((H j).z x-1)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun j => cutoffFamilyScore μ (profileFunctions (A j))) atTop (𝓝 1) := by
  have hpair (m j : ℕ) := polar_cutoff (H j) (Z m j) (c j) (ht j)
    (hu j _ (hh j)).1 (hz m j) (hu j _ (hh j)).2 (he m j)
  refine cutoff_from_regular_locus (fun j => profileFunctions (A j)) (fun j => (H j).z)
    (fun m j => (Z m j).z) (fun m j x => -polar (H j) (Z m j) x) flat
    (fun j => ⟨_,hh j,rfl⟩) (fun j => (hu j).to_family)
    (fun m j => Eventually.of_forall (hpair m j).1) ?_
    (fun m j => (Z m j).z.continuous.aestronglyMeasurable) hb hl hm hf hend
  intro m j
  rw [(hpair m j).2]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (c j)])

end CYDistortion.Secant
