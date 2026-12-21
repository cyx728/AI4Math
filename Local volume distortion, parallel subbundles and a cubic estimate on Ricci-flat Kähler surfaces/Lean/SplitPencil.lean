module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

public section
open scoped ComplexConjugate
namespace CYDistortion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- The relative metric endomorphism which scales a complex plane and its
orthogonal complement independently. No choice of a frame on the base is used. -/
noncomputable def orthogonalRescale (P : Submodule ℂ V) (a b : ℂ) : Module.End ℂ V :=
  let e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
  e.toLinearMap ∘ₗ (LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)) ∘ₗ e.symm.toLinearMap

theorem orthogonalRescale_on_plane (P : Submodule ℂ V) (a b : ℂ) (v : P) :
    orthogonalRescale P a b v = a • (v : V) := by
  simp [orthogonalRescale]

theorem orthogonalRescale_on_complement (P : Submodule ℂ V) (a b : ℂ) (v : Pᗮ) :
    orthogonalRescale P a b v = b • (v : V) := by
  simp [orthogonalRescale]

/-- Compression determinant defining the relative complex-plane volume. -/
noncomputable def planeVolumeFactor (A : Module.End ℂ V) (W : Submodule ℂ V) : ℝ :=
  ((W.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ W.subtype).det).re

/-- The complex plane used in the construction is an actual witness in the
distortion event, via the determinant of the compressed relative metric. -/
theorem planeVolumeFactor_orthogonalRescale (P : Submodule ℂ V) (a b : ℝ) :
    planeVolumeFactor (orthogonalRescale P a b) P = a ^ Module.finrank ℂ P := by
  have h : P.orthogonalProjectionOnto.toLinearMap ∘ₗ orthogonalRescale P a b ∘ₗ P.subtype =
      (a : ℂ) • LinearMap.id := by
    ext1 v
    change P.orthogonalProjectionOnto (orthogonalRescale P a b v) = (a : ℂ) • v
    rw [orthogonalRescale_on_plane, map_smul]
    simp
  simp [planeVolumeFactor, h, ← Complex.ofReal_pow]

/-- The determinant of the whole pencil, including the mixed-volume midpoint. -/
theorem orthogonalRescale_pencil_det (P : Submodule ℂ V) (a b u s : ℂ) :
    LinearMap.det (u • LinearMap.id + s • orthogonalRescale P a b) =
      (u + s * a) ^ Module.finrank ℂ P * (u + s * b) ^ Module.finrank ℂ Pᗮ := by
  let e := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
  let B : Module.End ℂ (P × Pᗮ) :=
    LinearMap.prodMap ((u + s * a) • LinearMap.id) ((u + s * b) • LinearMap.id)
  have h : u • LinearMap.id + s • orthogonalRescale P a b =
      e.toLinearMap ∘ₗ (B ∘ₗ e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    change u • e (p,q) + s • e ((LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id))
      (e.symm (e (p,q)))) = e (B (e.symm (e (p,q))))
    simp only [LinearEquiv.symm_apply_apply, ← map_smul, ← map_add]
    apply congrArg e
    ext <;> simp [B, add_smul, mul_smul]
  rw [h, LinearMap.det_conj]
  simp [B, LinearMap.det_prodMap]

/-- Volume preservation for the exponential curve of relative Hermitian metrics. -/
theorem orthogonalRescale_unit_det (P : Submodule ℂ V) (r : ℝ)
    (hcodim : 0 < Module.finrank ℂ Pᗮ) :
    let k := Module.finrank ℂ P
    let l := Module.finrank ℂ Pᗮ
    (orthogonalRescale P (Real.exp r) (Real.exp (-(k : ℝ) * r / l))).det = 1 := by
  dsimp only
  have h := orthogonalRescale_pencil_det P (Real.exp r)
    (Real.exp (-(Module.finrank ℂ P : ℝ) * r / Module.finrank ℂ Pᗮ)) 0 1
  simp only [zero_smul, zero_add, one_smul, one_mul] at h
  rw [h, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  have hl : (Module.finrank ℂ Pᗮ : ℝ) ≠ 0 := by exact_mod_cast hcodim.ne'
  rw [show (Module.finrank ℂ P : ℝ) * r + (Module.finrank ℂ Pᗮ : ℝ) *
    (-(Module.finrank ℂ P : ℝ) * r / Module.finrank ℂ Pᗮ) = 0 by field_simp; ring]
  simp

end CYDistortion
