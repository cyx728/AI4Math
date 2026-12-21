module

public import CalabiYauDistortion
public import Hermitian
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

public section

open Real MeasureTheory
open scoped BigOperators ComplexOrder

namespace CYDistortion

noncomputable section

/-- Any labeling of a determinant-one Hermitian spectrum gives the same local
mixed volume, so no global continuous eigenframe is needed. -/
theorem hermitian_blocks {k l : ℕ}
    {A : Matrix (Fin (k+l)) (Fin (k+l)) ℂ} (hA : A.PosDef) (hd : A.det = 1)
    (s : ℝ) (e : (Fin k ⊕ Fin l) ≃ Fin (k+l)) :
    let u := fun i => log (hA.isHermitian.eigenvalues i)
    let a := fun i => u (e (.inl i))
    let b := fun j => u (e (.inr j))
    ((∑ i, a i) + (∑ j, b j) = 0) ∧
      mixedDensity s a b = (1 + (s : ℂ) • A).det.re := by
  let u := fun i => log (hA.isHermitian.eigenvalues i)
  obtain ⟨hzero, hprod⟩ := posDef_log_spectrum hA hd s
  constructor
  · exact (Fintype.sum_sum_type (fun i => u (e i))).symm.trans ((e.sum_comp u).trans hzero)
  · let f := fun i => 1 + s * exp (u i)
    exact (Fintype.prod_sum_type (fun i => f (e i))).symm.trans ((e.prod_comp f).trans hprod.symm)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Coordinate-level version for actual positive definite Hermitian matrices.
The pointwise witness can independently select any k eigendirections. -/
theorem hermitian_field_tail {k l : ℕ} (hl : 0 < l) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (A : X → Matrix (Fin (k+l)) (Fin (k+l)) ℂ)
    (hp : ∀ x, (A x).PosDef) (hd : ∀ x, (A x).det = 1)
    (hint : Integrable (fun x => (1 + (s : ℂ) • A x).det.re) μ)
    {E : Set X} (hE : MeasurableSet E)
    (hcross : ∀ x ∈ E, ∃ e : (Fin k ⊕ Fin l) ≃ Fin (k+l),
      (k : ℝ)*t ≤ ∑ i, log ((hp x).isHermitian.eigenvalues (e (.inl i)))) :
    (mixedProfile k l s t - (1+s)^(k+l)) * μ.real E ≤
      (∫ x, (1 + (s : ℂ) • A x).det.re ∂μ) - (1+s)^(k+l) := by
  classical
  let e (x : X) : (Fin k ⊕ Fin l) ≃ Fin (k+l) :=
    if hx : x ∈ E then (hcross x hx).choose else finSumFinEquiv
  let a := fun (x : X) (i : Fin k) => log ((hp x).isHermitian.eigenvalues (e x (.inl i)))
  let b := fun (x : X) (j : Fin l) => log ((hp x).isHermitian.eigenvalues (e x (.inr j)))
  have hz (x : X) : (∑ i, a x i) + (∑ j, b x j) = 0 :=
    (hermitian_blocks (hp x) (hd x) s (e x)).1
  have hf : (fun x => mixedDensity s (a x) (b x)) =
      (fun x => (1 + (s : ℂ) • A x).det.re) :=
    funext fun x => (hermitian_blocks (hp x) (hd x) s (e x)).2
  have hsel (x : X) (hx : x ∈ E) : (k : ℝ)*t ≤ ∑ i, a x i := by
    simpa only [a, e, dif_pos hx] using (hcross x hx).choose_spec
  have h := mixed_volume_distortion_tail (μ := μ) hl hs ht a b hz (hf.symm ▸ hint) hE hsel
  simpa only [hf] using h

end

end CYDistortion
