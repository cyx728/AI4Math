module

public import PotentialObstruction
public import SplitPencil
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section
namespace CYDistortion

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Gram operator in a frame e for the metric represented by A in the
Hermitian fibre: the operator is e* A e. -/
noncomputable def frameGram (e : F ≃ₗ[ℂ] W) (A : Module.End ℂ W) : Module.End ℂ F :=
  e.toLinearMap.adjoint ∘ₗ A ∘ₗ e.toLinearMap

/-- Changing from the background metric to A multiplies its coordinate Gram
determinant by det A in every frame. Frames may vary from point to point. -/
theorem frameGram_det (e : F ≃ₗ[ℂ] W) (A : Module.End ℂ W) :
    (frameGram e A).det = (frameGram e LinearMap.id).det * A.det := by
  have h : frameGram e A = frameGram e LinearMap.id ∘ₗ
      (e.symm.toLinearMap ∘ₗ A ∘ₗ e.toLinearMap) := by
    ext1 x
    simp [frameGram]
  rw [h, LinearMap.det_comp]
  congr 1
  exact LinearMap.det_conj A e.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

/-- In any common frame the split deformation preserves the Gram determinant.
Consequently its coordinate log-determinant has the same mixed second
derivatives. In a holomorphic coordinate frame these give the Chern–Ricci
form by the local log-determinant formula. -/
theorem split_chart_logdet_levi (P : (p : M) → Submodule ℂ (V p))
    (hQ : ∀ p, 0 < Module.finrank ℂ (P p)ᗮ)
    (e : (p : M) → F ≃ₗ[ℂ] V p) (r : ℝ) :
    let A := fun p => orthogonalRescale (P p) (Real.exp r)
      (Real.exp (-(Module.finrank ℂ (P p) : ℝ)*r/Module.finrank ℂ (P p)ᗮ))
    (∀ p, (frameGram (e p) (A p)).det = (frameGram (e p) LinearMap.id).det) ∧
      ∀ (p : M) (v : F), chartLeviDiagonal (fun q => Real.log ((frameGram (e q) (A q)).det.re)) p v =
        chartLeviDiagonal (fun q => Real.log ((frameGram (e q) LinearMap.id).det.re)) p v := by
  dsimp only
  have h (p : M) := orthogonalRescale_unit_det (P p) r (hQ p)
  have eqD (p : M) : (frameGram (e p) (orthogonalRescale (P p) (Real.exp r)
      (Real.exp (-(Module.finrank ℂ (P p) : ℝ)*r/Module.finrank ℂ (P p)ᗮ)))).det =
      (frameGram (e p) LinearMap.id).det := by
    rw [frameGram_det, h p, mul_one]
  refine ⟨eqD, ?_⟩
  intro p v
  simp_rw [eqD]

end CYDistortion
