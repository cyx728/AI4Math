module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Draft. Holomorphicity of the transverse derivative of a C² family
of holomorphic curves follows from symmetry of the real Hessian. -/

public section
open Filter
open scoped Topology
namespace CYDistortion
set_option maxHeartbeats 1000000
local notation "C2" => (ℂ × ℂ)

@[expose] def LeafCR (f : C2 → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 (0:C2), fderiv ℝ f y (Complex.I,0) = Complex.I * fderiv ℝ f y (1,0)

/-- The direction v is arbitrary. It may point across a leaf. -/
theorem analytic_plaque_variation {f : C2 → ℂ}
    (h : ContDiffAt ℝ 2 f 0) (hcr : LeafCR f) (v : C2) :
    AnalyticAt ℂ (fun z : ℂ => fderiv ℝ f (z,0) v) 0 := by
  let incl := ContinuousLinearMap.inl ℝ ℂ ℂ
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 (0:C2)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  unfold LeafCR at hcr
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ht.eventually (h.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr hcr)] with z hz hloc
  let y := (z,(0:ℂ))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hz.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  let D := fderiv ℝ (fderiv ℝ f) y
  have heval (b : C2) : HasFDerivAt (fun t => fderiv ℝ f t b)
      ((ContinuousLinearMap.apply ℝ ℂ b).comp D) y :=
    (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp y hd.hasFDerivAt
  have hu := (heval (Complex.I,0)).unique
    (((heval (1,0)).const_mul Complex.I).congr_of_eventuallyEq hloc)
  have hv : D v (Complex.I,0) = Complex.I * D v (1,0) := by
    simpa using DFunLike.congr_fun hu v
  have sym := hz.isSymmSndFDerivAt (by simp)
  have hres := (heval v).comp (f := ⇑incl) z incl.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨hres.differentiableAt,?_⟩
  change fderiv ℝ ((fun t => fderiv ℝ f t v) ∘ ⇑incl) z Complex.I =
    Complex.I • fderiv ℝ ((fun t => fderiv ℝ f t v) ∘ ⇑incl) z 1
  rw [hres.fderiv]
  change D (Complex.I,0) v = Complex.I * D (1,0) v
  exact (sym _ _).trans (hv.trans (congrArg (fun r : ℂ => Complex.I * r) (sym v (1,0))))

/-- Local coordinates f,g in which the holomorphic volume has coefficient one. -/
theorem analytic_volume_minor {f g : C2 → ℂ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hcf : LeafCR f) (hcg : LeafCR g) (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ =>
      fderiv ℝ f (z,0) (1,0) * fderiv ℝ g (z,0) (0,x) -
      fderiv ℝ g (z,0) (1,0) * fderiv ℝ f (z,0) (0,x)) 0 :=
  ((analytic_plaque_variation hf hcf (1,0)).mul
    (analytic_plaque_variation hg hcg (0,x))).sub
    ((analytic_plaque_variation hg hcg (1,0)).mul (analytic_plaque_variation hf hcf (0,x)))

end CYDistortion
