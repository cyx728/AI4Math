import SharedEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The variational step of the Li--Yau argument and its application.
Fourier data enter as explicit hypotheses. No spectral theorem or
domain-dependent Fourier identity is assumed as an axiom. -/
noncomputable section
open MeasureTheory Finset
namespace SharedEnergy
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The comparison density fills the sublevel set up to capacity. -/
def fill (ρ : X → ℝ) (t M : ℝ) (x : X) : ℝ := if ρ x ≤ t then M else 0

theorem moment_order {ρ F : X → ℝ} {t M : ℝ}
    (hcap : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hF : Integrable F μ) (hρF : Integrable (fun x => ρ x * F x) μ)
    (hU : Integrable (fill ρ t M) μ)
    (hρU : Integrable (fun x => ρ x * fill ρ t M x) μ)
    (hm : (∫ x, F x ∂μ) = ∫ x, fill ρ t M x ∂μ) :
    (∫ x, ρ x * fill ρ t M x ∂μ) ≤ ∫ x, ρ x * F x ∂μ := by
  have h (x : X) : ρ x * fill ρ t M x - t * fill ρ t M x ≤ ρ x * F x - t * F x := by
    rw [← sub_mul, ← sub_mul, fill]
    split
    · exact mul_le_mul_of_nonpos_left (hcap x).2 (sub_nonpos.mpr ‹_›)
    · exact mul_le_mul_of_nonneg_left (hcap x).1 (sub_nonneg.mpr (le_of_not_ge ‹_›))
  have he := integral_mono (hρU.sub (hU.const_mul t)) (hρF.sub (hF.const_mul t)) h
  simp only [Pi.sub_apply, integral_sub hρU (hU.const_mul t),
    integral_sub hρF (hF.const_mul t), integral_const_mul, hm] at he
  exact (sub_le_sub_iff_right _).mp he

/-- Take ρ(ξ) = |ξ|², t = R², M = |Ω|/(2π)^d and F the sum of the
first k squared Fourier transforms. The hypotheses record the two
Plancherel identities, Bessel bound, integrability and ball integrals. -/
theorem li_yau_transfer {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {w : I → ℝ} {L : Finset I} (hw : ∀ i, 0 ≤ w i) (hl : Light w L)
    {A : I → (K → I) → ℤ} {b q : ℕ} (hq : 1 ≤ q) (ha : admissible b q L A)
    {ρ F : X → ℝ} {t M : ℝ} {d : ℕ}
    (hcap : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hF : Integrable F μ) (hρF : Integrable (fun x => ρ x * F x) μ)
    (hU : Integrable (fill ρ t M) μ)
    (hρU : Integrable (fun x => ρ x * fill ρ t M x) μ)
    (hmF : (∫ x, F x ∂μ) = (L.card:ℝ))
    (heF : (∫ x, ρ x * F x ∂μ) = ∑ i ∈ L, w i)
    (hmU : (∫ x, fill ρ t M x ∂μ) = (L.card:ℝ))
    (heU : (∫ x, ρ x * fill ρ t M x ∂μ) = (d:ℝ)/(d+2)*t*L.card) :
    (factor (Fintype.card K) b : ℝ) / (4:ℝ)^b * ((d:ℝ)/(d+2)*t*L.card) ≤
      energy w b A := by
  apply spectral_transfer hw hl hq ha
  rw [← heU, ← heF]
  exact moment_order hcap hF hρF hU hρU (hmF.trans hmU.symm)

end SharedEnergy
#print axioms SharedEnergy.moment_order
#print axioms SharedEnergy.li_yau_transfer
