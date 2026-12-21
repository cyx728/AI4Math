module
public import DiskBracket
public import NormalQuotient

public section
open Filter VectorField
open scoped Topology Manifold ComplexConjugate
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
local notation "C2" => (ℂ × ℂ)
local notation "Ic" => 𝓘(ℝ, C2)
local notation "TM" => TangentSpace I (M := M)

/-- The second component of the inverse differential, in a real product chart. -/
@[expose] noncomputable def plaqueProjection (I : ModelWithCorners ℝ E H)
    (φ : C2 → M) (y : C2) : TangentSpace I (φ y) →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv Ic I φ y).inverse

/-- The graph is computed directly from the first normal coordinate vector. -/
@[expose] noncomputable def plaqueGraph
    (J : (p : M) → TM p →L[ℝ] TM p) (φ : C2 → M) (t : ℂ) : ℂ :=
  negativeLine (plaqueProjection I φ (t,0)) (J (φ (t,0))) (mfderiv Ic I φ (t,0) (0,1))

/-- Zero-order adapted product coordinates. These conditions involve
neither Lie brackets nor derivatives of J or the negative-line graph. -/
structure PlaqueChart (L : (p : M) → Submodule ℝ (TM p))
    (J : (p : M) → TM p →L[ℝ] TM p) (φ : C2 → M) : Prop where
  smooth : ContMDiffAt Ic I 2 φ 0
  invertible : ∀ᶠ y in 𝓝 (0:C2), (mfderiv Ic I φ y).IsInvertible
  horizontal : ∀ᶠ y in 𝓝 (0:C2), ∀ v, v ∈ L (φ y) ↔ plaqueProjection I φ y v = 0
  normalized : plaqueProjection I φ 0 (J (φ 0) (mfderiv Ic I φ 0 (0,1))) = Complex.I
  positive : ∀ᶠ t in 𝓝 (0:ℂ), 0 < (plaqueProjection I φ (t,0)
    (J (φ (t,0)) (mfderiv Ic I φ (t,0) (0,1)))).im

variable {L : (p : M) → Submodule ℝ (TangentSpace I p)}
  {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p} {φ : (ℂ × ℂ) → M}

omit [IsManifold I 2 M] in
theorem plaque_axis {y : C2} (hi : (mfderiv Ic I φ y).IsInvertible) :
    plaqueProjection I φ y (mfderiv Ic I φ y (0,1)) = 1 := by
  have h := (hi.inverse_apply_eq (x := ((0,1):C2))).mpr rfl
  exact congrArg Prod.snd h

theorem plaqueGraph_center (h : PlaqueChart (I := I) L J φ) :
    plaqueGraph (I := I) J φ 0 = 0 := by
  change negativeLine (plaqueProjection I φ 0) (J (φ 0)) (mfderiv Ic I φ 0 (0,1)) = 0
  unfold negativeLine
  rw [h.normalized,plaque_axis h.invertible.self_of_nhds,mul_one,sub_self,zero_div]

/-- This is an identity for the actual manifold Lie bracket. It is
proved for arbitrary Z, without any requirement that Z be vertical. -/
theorem plaque_bracket (h : PlaqueChart (I := I) L J φ)
    (hsq : ∀ p v, J p (J p v) = -v)
    (hL : ∀ p v, v ∈ L p → J p v ∈ L p)
    (hw : DifferentiableAt ℂ (plaqueGraph J φ) 0)
    (hd : deriv (plaqueGraph J φ) 0 = 0)
    (X Z : (p : M) → TM p) (hX : MDiffAt (T% X) (φ 0))
    (hZ : MDiffAt (T% Z) (φ 0)) (hU : MDiffAt (T% (fun p => J p (Z p))) (φ 0))
    (hx : ∀ p, X p ∈ L p) :
    mlieBracket I X (fun p => J p (Z p)) (φ 0) -
      J (φ 0) (mlieBracket I X Z (φ 0)) ∈ L (φ 0) := by
  let U : (p : M) → TM p := fun p => J p (Z p)
  let pull := fun (Y : (p : M) → TM p) => (mpullback Ic I φ Y : C2 → C2)
  have hi := h.invertible.self_of_nhds
  have hh : ∀ᶠ y in 𝓝 (0:C2), (pull X y).2 = 0 := by
    filter_upwards [h.horizontal] with y hy
    exact (hy _).mp (hx (φ y))
  have hin : Tendsto (fun t : ℂ => (t,(0:ℂ))) (𝓝 0) (𝓝 (0:C2)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∀ v, plaqueProjection I φ (t,0) (J (φ (t,0)) v) -
      Complex.I * plaqueProjection I φ (t,0) v =
      plaqueGraph J φ t * (conj (plaqueProjection I φ (t,0) (J (φ (t,0)) v)) -
        Complex.I * conj (plaqueProjection I φ (t,0) v)) := by
    filter_upwards [hin.eventually h.horizontal,hin.eventually h.invertible,h.positive]
      with t ht hit hp
    intro v
    exact negative_line_equation _ _ _ (plaque_axis hit) hp (hsq _ _)
      (fun u hu => (ht _).mp (hL _ _ ((ht _).mpr hu))) v
  have he' := he.mono (fun t ht => ht (Z (φ (t,0))))
  have hb := disk_coordinate_bracket
    (differentiable_chart_field h.smooth hi hX)
    (differentiable_chart_field h.smooth hi hZ)
    (differentiable_chart_field h.smooth hi hU) hh hw (plaqueGraph_center h) hd he'
  have hc := he.self_of_nhds (mlieBracket I X Z (φ 0))
  rw [plaqueGraph_center h,zero_mul,sub_eq_zero] at hc
  apply (h.horizontal.self_of_nhds _).mpr
  rw [map_sub,sub_eq_zero]
  change plaqueProjection I φ 0 (J (φ 0) (mlieBracket I X Z (φ 0))) =
    Complex.I * plaqueProjection I φ 0 (mlieBracket I X Z (φ 0)) at hc
  rw [hc]
  change ((mfderiv Ic I φ 0).inverse (mlieBracket I X U (φ 0))).2 =
    Complex.I * ((mfderiv Ic I φ 0).inverse (mlieBracket I X Z (φ 0))).2
  rw [chart_bracket_pullback h.smooth hX hU,chart_bracket_pullback h.smooth hX hZ]
  exact hb

end CYDistortion

