module

public import SplitPencil
public import NonlinearRigidity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section
open MeasureTheory
namespace CYDistortion

private theorem strict_profile {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {r : ℝ} (hr : 0 < r) :
    2 ^ (k + l) < mixedProfile k l 1 r := by
  let a := fun _ : Fin k => r
  let b := fun _ : Fin l => -(k : ℝ)*r/l
  obtain ⟨h₀, hsum, hprof⟩ := two_level_mixed_attainment k l hl 1 r
  have hm := mixedDensity_baseline (by norm_num : (0 : ℝ) ≤ 1) a b h₀
  rw [show (1 + 1 : ℝ) = 2 by norm_num, hprof] at hm
  apply lt_of_le_of_ne hm
  intro heq
  have hcross : (k : ℝ) * 0 ≤ ∑ i, a i := by
    rw [hsum, mul_zero]
    positivity
  have hh := (mixedDensity_eq_profile_iff hl (by norm_num : (0 : ℝ) < 1)
    (le_refl (0 : ℝ)) a b h₀ hcross).mp
  have hbase : mixedProfile k l 1 0 = 2 ^ (k+l) := by
    simp [mixedProfile, pow_add]
    norm_num
  exact hr.ne' ((hh (hprof.trans (heq.symm.trans hbase.symm))).1 ⟨0,hk⟩)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, FiniteDimensional ℂ (V x)]

/-- For finite-dimensional Hermitian fibres the event is defined by an actual
compression to an actual complex plane; both signs of volume distortion count. -/
def planeDistortionEvent (A : (x : X) → Module.End ℂ (V x)) (k : ℕ) (r : ℝ) : Set X :=
  {x | ∃ W : Submodule ℂ (V x), Module.finrank ℂ W = k ∧
    (Real.exp ((k : ℝ)*r) ≤ planeVolumeFactor (A x) W ∨
      planeVolumeFactor (A x) W ≤ Real.exp (-(k : ℝ)*r))}

/-- Exact attainment for the constructed family on arbitrary Hermitian fibres.
Neither the event, its volume, the determinant, nor the integrated deficit
is supplied as a hypothesis. The geometric input here is just the planes. -/
theorem split_curve_attains_midpoint {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (P : (x : X) → Submodule ℂ (V x))
    (hP : ∀ x, Module.finrank ℂ (P x) = k) (hQ : ∀ x, Module.finrank ℂ (P x)ᗮ = l)
    {r : ℝ} (hr : 0 < r) :
    let A := fun x => orthogonalRescale (P x) (Real.exp r) (Real.exp (-(k : ℝ)*r/l))
    let E := planeDistortionEvent A k r
    let B := (∫ x, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A x)).re ∂μ)
      - 2 ^ (k+l)
    let C := mixedProfile k l 1 r - 2 ^ (k+l)
    (∀ x, (A x).det = 1) ∧ E = Set.univ ∧ 0 < B ∧ C * μ.real E / B = 1 := by
  dsimp only
  let A := fun x => orthogonalRescale (P x) (Real.exp r) (Real.exp (-(k : ℝ)*r/l))
  have hdet (x : X) : (A x).det = 1 := by
    have h := orthogonalRescale_unit_det (P x) r (by simpa [hQ x] using hl)
    simpa only [hP x, hQ x] using h
  have he : planeDistortionEvent A k r = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine ⟨P x, hP x, Or.inl ?_⟩
    change _ ≤ planeVolumeFactor (orthogonalRescale (P x) _ _) (P x)
    rw [planeVolumeFactor_orthogonalRescale, hP x, Real.exp_nat_mul]
  have hf (x : X) :
      (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A x)).re = mixedProfile k l 1 r := by
    rw [orthogonalRescale_pencil_det]
    simp only [hP x, hQ x, mixedProfile, one_mul]
    norm_cast
  have hint : (∫ x, (LinearMap.det ((1 : ℂ) • LinearMap.id + (1 : ℂ) • A x)).re ∂μ)
      = mixedProfile k l 1 r := by simp_rw [hf]; simp
  have hp := sub_pos.mpr (strict_profile hk hl hr)
  refine ⟨hdet, he, ?_, ?_⟩
  · rw [hint]; exact hp
  · rw [he, hint]
    simp [hp.ne']

end CYDistortion
