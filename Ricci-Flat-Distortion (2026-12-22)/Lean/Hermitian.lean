module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Complex.BigOperators

public section

open BigOperators Matrix
open scoped ComplexOrder

namespace CYDistortion

/-- Diagonalizing a Hermitian matrix computes its whole determinant pencil. -/
theorem det_one_add_smul_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (s : ℂ) :
    (1 + s • A).det = ∏ i, (1 + s * (hA.eigenvalues i : ℂ)) := by
  let D := diagonal (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℂ)
  let U := hA.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hdiag : f D = A := hA.spectral_theorem.symm
  have hconj : f (1 + s • D) = 1 + s • A := by
    rw [map_add, map_one, map_smul, hdiag]
  rw [← hconj]
  change (Unitary.conjStarAlgAut ℂ _ U (1 + s • D)).det = _
  rw [Unitary.conjStarAlgAut_apply, det_mul_comm, ← mul_assoc]
  simp only [Unitary.coe_star_mul_self, one_mul]
  unfold D
  simp only [← diagonal_smul, ← diagonal_one (n := Fin n) (α := ℂ), diagonal_add,
    det_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rfl

/-- Metric tensors of determinant one yield zero-sum logarithmic spectra, and
the real part of the mixed determinant is the product of the real factors. -/
theorem posDef_log_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hdet : A.det = 1) (s : ℝ) :
    (∑ i, Real.log (hA.isHermitian.eigenvalues i)) = 0 ∧
    (1 + (s : ℂ) • A).det.re =
      ∏ i, (1 + s * Real.exp (Real.log (hA.isHermitian.eigenvalues i))) := by
  have hp : (∏ i, hA.isHermitian.eigenvalues i) = 1 := by
    have hc := hA.isHermitian.det_eq_prod_eigenvalues.symm.trans hdet
    rw [← RCLike.ofReal_prod] at hc
    simpa only [RCLike.ofReal_re, RCLike.one_re] using congrArg RCLike.re hc
  constructor
  · rw [← Real.log_prod (fun i _ ↦ (hA.eigenvalues_pos i).ne'), hp, Real.log_one]
  · simp_rw [Real.exp_log (hA.eigenvalues_pos _)]
    rw [det_one_add_smul_eigenvalues hA.isHermitian]
    have hc : (∏ i, (1 + (s : ℂ) * (hA.isHermitian.eigenvalues i : ℂ))) =
        ((∏ i, (1 + s * hA.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    rw [hc, Complex.ofReal_re]

end CYDistortion
