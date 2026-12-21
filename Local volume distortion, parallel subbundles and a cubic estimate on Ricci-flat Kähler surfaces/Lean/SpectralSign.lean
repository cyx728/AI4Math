module

public import FlipRigidity
public import Hermitian
public import TangentRigidity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

section GlobalSpectrum

open MeasureTheory
namespace CYDistortion

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

private theorem one_sign_of_continuous {c : ℝ} {f : X → ℝ} (hc : c ≠ 0)
    (hf : Continuous f) (ht : ∀ x, f x = c ∨ f x = -c) :
    (∀ x, f x = c) ∨ (∀ x, f x = -c) := by
  by_contra! h
  obtain ⟨⟨p, hp⟩, q, hq⟩ := h
  have hp' := (ht p).resolve_left hp
  have hq' := (ht q).resolve_right hq
  have hz : ∃ x, f x = 0 := by
    rcases le_total 0 c with h₀ | h₀
    · exact intermediate_value_univ₂ (a := p) (b := q) (g := fun _ => (0 : ℝ)) hf
        continuous_const (by rw [hp']; exact neg_nonpos.mpr h₀) (by rwa [hq'])
    · exact intermediate_value_univ₂ (a := q) (b := p) (g := fun _ => (0 : ℝ)) hf
        continuous_const (by rwa [hq']) (by rw [hp']; exact neg_nonneg.mpr h₀)
  obtain ⟨x,hx⟩ := hz
  rcases ht x with h | h
  · exact hc (h.symm.trans hx)
  · exact (neg_ne_zero.mpr hc) (h.symm.trans hx)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Global consistency of the unordered two-point spectrum, including equal ranks.
Only symmetric spectral statistics must be continuous. Neither a continuous
choice of the extremal plane nor a global sign is required. -/
theorem global_two_value_spectrum {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {t : ℝ} (ht : 0 < t) (a : X → Fin k → ℝ) (b : X → Fin l → ℝ) (v : X → ℝ)
    (hv : Continuous (fun x => |v x|)) (hF : Integrable (tangentEnergy a b) μ)
    (hcont : Continuous (tangentEnergy a b))
    (h₃ : Continuous (fun x => (∑ i, (a x i)^3) + (∑ j, (b x j)^3)))
    (balance : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hmean : ∀ x, (∑ i, a x i) = (k : ℝ) * v x)
    (hpos : 0 < ∫ x, tangentEnergy a b x ∂μ)
    (heq : (((k : ℝ) + (k : ℝ)^2/l)*t^2) * μ.real {x | t ≤ |v x|} =
      ∫ x, tangentEnergy a b x ∂μ) :
    ∃ r s : ℝ, r ≠ s ∧ (r = t ∨ r = -t) ∧ s = -((k : ℝ)*r/l) ∧
      ∀ x, ((∀ i, a x i = r) ∧ (∀ j, b x j = s)) ∨
        (k = l ∧ (∀ i, a x i = s) ∧ (∀ j, b x j = r)) := by
  have hs := tangent_budget_equality_forces_splitting_spectrum hk hl ht a b v hv hF hcont
    balance hmean hpos heq
  let w := (k : ℝ)*t/l
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hw : 0 < w := div_pos (mul_pos hk' ht) hl'
  have hvb (x : X) :
      ((∀ i, a x i = t) ∧ (∀ j, b x j = -w)) ∨ ((∀ i, a x i = -t) ∧ (∀ j, b x j = w)) := by
    obtain ⟨hvx,ha,hb⟩ := hs x
    rcases hvx with h | h
    · exact Or.inl ⟨fun i => (ha i).trans h, fun j => by rw [hb, h]⟩
    · exact Or.inr ⟨fun i => (ha i).trans h, fun j => by rw [hb, h, mul_neg, neg_div, neg_neg]⟩
  by_cases he : k = l
  · have hw' : w = t := by unfold w; rw [he]; field_simp
    refine ⟨t, -w, by linarith, Or.inl rfl, rfl, fun x => ?_⟩
    rcases hvb x with h | h
    · exact Or.inl h
    · exact Or.inr ⟨he, by simpa only [hw'] using h⟩
  let c := (k : ℝ)*t^3 - (l : ℝ)*w^3
  have hw₁ : (l : ℝ)*w = k*t := by unfold w; field_simp
  have hw₂ : t ≠ w := by
    intro heq'
    rw [← heq'] at hw₁
    exact he (by exact_mod_cast (mul_right_cancel₀ ht.ne' hw₁).symm)
  have hc : c ≠ 0 := by
    rw [show c = (k : ℝ)*t*(t+w)*(t-w) by
      unfold c
      linear_combination -w^2 * hw₁]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk'.ne' ht.ne') (add_pos ht hw).ne')
      (sub_ne_zero.mpr hw₂)
  let f := fun x => (∑ i, (a x i)^3) + (∑ j, (b x j)^3)
  have hp (x : X) (ha : ∀ i, a x i = t) (hb : ∀ j, b x j = -w) : f x = c := by
    simp [f, c, ha, hb, sub_eq_add_neg]
    ring
  have hn (x : X) (ha : ∀ i, a x i = -t) (hb : ∀ j, b x j = w) : f x = -c := by
    simp [f, c, ha, hb]; ring
  have hsign : ∀ x, f x = c ∨ f x = -c := by
    intro x
    exact (hvb x).imp (fun h => hp x h.1 h.2) (fun h => hn x h.1 h.2)
  have hne : c ≠ -c := fun h => hc (by linarith)
  rcases one_sign_of_continuous hc h₃ hsign with h | h
  · refine ⟨t, -w, by linarith, Or.inl rfl, rfl, fun x => Or.inl ?_⟩
    exact (hvb x).resolve_right fun hh => hne ((h x).symm.trans (hn x hh.1 hh.2))
  · refine ⟨-t, w, by linarith, Or.inr rfl, ?_, fun x => Or.inl ?_⟩
    · rw [mul_neg, neg_div, neg_neg]
    · exact (hvb x).resolve_left fun hh => hne ((hp x hh.1 hh.2).symm.trans (h x))

end CYDistortion

end GlobalSpectrum

section FlipHermitian

open Matrix

namespace CYDistortion

/-- Smooth coefficient fields give a smooth flipped complex structure. The
formula on continuous linear maps is the affine spectral sign followed by J. -/
theorem smooth_flipped_endomorphism {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} (a b : ℝ) (J T : E → E →L[ℝ] E)
    (hJ : ContDiff ℝ r J) (hT : ContDiff ℝ r T) :
    ContDiff ℝ r (fun x => (J x).comp ((2 / (a-b)) • T x +
      (-(a+b) / (a-b)) • ContinuousLinearMap.id ℝ E)) :=
  hJ.clm_comp ((hT.const_smul (2 / (a-b))).add contDiff_const)

/-- The Hermitian spectral theorem turns a two-value eigenvalue list into
the annihilating polynomial used by the spectral sign construction. -/
theorem hermitian_two_value_polynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (a b : ℝ) (hlabels : ∀ i, hA.eigenvalues i = a ∨ hA.eigenvalues i = b) :
    (A - (a : ℂ) • 1) * (A - (b : ℂ) • 1) = 0 := by
  let D := diagonal (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℂ)
  let U := hA.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hdiag : f D = A := hA.spectral_theorem.symm
  have hshift (z : ℝ) :
      D - (z : ℂ) • 1 = diagonal (fun i => (hA.eigenvalues i : ℂ) - (z : ℂ)) := by
    unfold D
    rw [← diagonal_one (n := Fin n) (α := ℂ), ← diagonal_smul, diagonal_sub]
    simp
  have hzero : (D - (a : ℂ) • 1) * (D - (b : ℂ) • 1) = 0 := by
    rw [hshift, hshift, diagonal_mul_diagonal]
    have hz : (fun i => ((hA.eigenvalues i : ℂ) - (a : ℂ)) *
        ((hA.eigenvalues i : ℂ) - (b : ℂ))) = (0 : Fin n → ℂ) := by
      funext i
      rcases hlabels i with h | h <;> simp [h]
    rw [hz]
    change diagonal (fun _ : Fin n => (0 : ℂ)) = 0
    rw [diagonal_zero]
  have h := congrArg f hzero
  simpa only [map_mul, map_sub, map_smul, map_one, map_zero, hdiag] using h

/-- Applying the characteristic identity to a vector gives *the same real
endomorphism hypothesis* as in `split_of_two_roots` and `orthogonal_flipped_complex_structure`. -/
theorem hermitian_two_value_real_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (a b : ℝ) (hlabels : ∀ i, hA.eigenvalues i = a ∨ hA.eigenvalues i = b)
    (v : Fin n → ℂ) :
    let T := A.mulVecLin.restrictScalars ℝ
    T (T v - b • v) - a • (T v - b • v) = 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M *ᵥ v)
    (hermitian_two_value_polynomial A hA a b hlabels)
  have hscalar (z : ℝ) (w : Fin n → ℂ) : (z : ℂ) • w = z • w :=
    algebraMap_smul ℂ z w
  change A *ᵥ (A *ᵥ v - b • v) - a • (A *ᵥ v - b • v) = 0
  simpa only [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    zero_mulVec, hscalar] using h

theorem hermitian_two_value_splitting {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {a b : ℝ} (hab : a ≠ b)
    (hlabels : ∀ i, hA.eigenvalues i = a ∨ hA.eigenvalues i = b) (v : Fin n → ℂ) :
    ∃ p q, v = p + q ∧ A *ᵥ p = a • p ∧ A *ᵥ q = b • q :=
  split_of_two_roots hab (A.mulVecLin.restrictScalars ℝ)
    (hermitian_two_value_real_identity A hA a b hlabels) v

end CYDistortion

end FlipHermitian
