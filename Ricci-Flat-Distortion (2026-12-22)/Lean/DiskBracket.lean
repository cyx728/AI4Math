module
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public section
open Filter VectorField
open scoped Manifold Topology ComplexConjugate
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "C2" => (ℂ × ℂ)

/-- Differentiate the graph relation ONLY on the central plaque.
In particular, no extension of W off this plaque is needed. -/
theorem disk_normal_derivative {U Z : ℂ → ℂ} {W : ℂ → ℂ}
    (hu : DifferentiableAt ℝ U 0) (hz : DifferentiableAt ℝ Z 0)
    (hw : DifferentiableAt ℂ W 0) (hw₀ : W 0 = 0) (hd : deriv W 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), U t - Complex.I * Z t =
      W t * (conj (U t) - Complex.I * conj (Z t))) (v : ℂ) :
    fderiv ℝ U 0 v = Complex.I * fderiv ℝ Z 0 v := by
  have h₁ := hu.hasFDerivAt.sub (hz.hasFDerivAt.const_mul Complex.I)
  have h₂ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (0:ℂ) hu.hasFDerivAt
  have h₃ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (0:ℂ) hz.hasFDerivAt
  have h₄ := (hw.hasFDerivAt.restrictScalars ℝ).mul (h₂.sub (h₃.const_mul Complex.I))
  have heq := h₁.unique (h₄.congr_of_eventuallyEq he)
  have hf := DFunLike.congr_fun heq v
  simp [hw₀, fderiv_eq_smul_deriv, hd] at hf
  exact sub_eq_zero.mp hf

/-- A horizontal field X and two variable fields U, Z whose normal
components satisfy the negative-line graph relation on the central leaf.
Their transverse Lie brackets then differ by multiplication by i. -/
theorem disk_coordinate_bracket {X Z U : C2 → C2} {W : ℂ → ℂ}
    (hX : DifferentiableAt ℝ X 0) (hZ : DifferentiableAt ℝ Z 0)
    (hU : DifferentiableAt ℝ U 0)
    (hhor : ∀ᶠ y in 𝓝 (0:C2), (X y).2 = 0)
    (hw : DifferentiableAt ℂ W 0) (hw₀ : W 0 = 0) (hd : deriv W 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℂ), (U (t,0)).2 - Complex.I * (Z (t,0)).2 =
      W t * (conj (U (t,0)).2 - Complex.I * conj (Z (t,0)).2)) :
    (lieBracket ℝ X U 0).2 = Complex.I * (lieBracket ℝ X Z 0).2 := by
  have hzero (v : C2) : (fderiv ℝ X 0 v).2 = 0 := by
    have h : (fun y => (X y).2) =ᶠ[𝓝 0] fun _ => (0:ℂ) := hhor
    have h' := hX.hasFDerivAt.snd.fderiv.symm.trans (h.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_const_apply] at h'
    exact DFunLike.congr_fun h' v
  let ι := ContinuousLinearMap.inl ℝ ℂ ℂ
  have ha := hU.hasFDerivAt.snd.comp (f := ⇑ι) (0:ℂ) ι.hasFDerivAt
  have hb := hZ.hasFDerivAt.snd.comp (f := ⇑ι) (0:ℂ) ι.hasFDerivAt
  have h := disk_normal_derivative ha.differentiableAt hb.differentiableAt hw hw₀ hd he (X 0).1
  rw [ha.fderiv,hb.fderiv] at h
  change (fderiv ℝ U 0 ((X 0).1,0)).2 = Complex.I * (fderiv ℝ Z 0 ((X 0).1,0)).2 at h
  have hx : ((X 0).1,(0:ℂ)) = X 0 := Prod.ext rfl hhor.self_of_nhds.symm
  rw [hx] at h
  simp only [lieBracket,Prod.snd_sub,hzero,sub_zero,h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
local notation "Ic" => 𝓘(ℝ, C2)
local notation "TM" => TangentSpace I (M := M)

/-- Taking components of a pulled back tangent field on a real product chart. -/
theorem differentiable_chart_field {φ : C2 → M} {X : (p : M) → TM p}
    (hφ : ContMDiffAt Ic I 2 φ 0) (hi : (mfderiv Ic I φ 0).IsInvertible)
    (hX : MDiffAt (T% X) (φ 0)) :
    DifferentiableAt ℝ (mpullback Ic I φ X : C2 → C2) 0 := by
  have hx := hX.mpullback_vectorField hφ hi le_rfl
  exact MDifferentiableAt.differentiableAt
    (((contMDiff_snd_tangentBundle_modelSpace (n := 1) C2 Ic).contMDiffAt.mdifferentiableAt
      one_ne_zero).comp _ hx)

/-- Naturality transfers the coordinate calculation to mathlib's manifold
Lie bracket at the centre of an arbitrary C² local parametrization. -/
theorem chart_bracket_pullback {φ : C2 → M} {X Z : (p : M) → TM p}
    (hφ : ContMDiffAt Ic I 2 φ 0)
    (hX : MDiffAt (T% X) (φ 0)) (hZ : MDiffAt (T% Z) (φ 0)) :
    (mfderiv Ic I φ 0).inverse (mlieBracket I X Z (φ 0)) =
      lieBracket ℝ (mpullback Ic I φ X) (mpullback Ic I φ Z) 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have he := mpullback_mlieBracket hX hZ hφ (by simp)
  rw [← mlieBracketWithin_univ (I := Ic),mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin_univ] at he
  exact he

end CYDistortion

