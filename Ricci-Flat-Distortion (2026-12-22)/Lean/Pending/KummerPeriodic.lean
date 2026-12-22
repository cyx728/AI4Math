module
public import Pending.TorusSlices
public import KummerBoundary
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Draft. The mean of each diagonal entry is derived from the actual
coordinate-circle derivative formula on the punctured four-torus. -/

public section
open Filter MeasureTheory Matrix
open scoped ComplexOrder Topology ENNReal
namespace CYDistortion.Kummer
set_option maxHeartbeats 1200000

/-- A diagonal coefficient agrees almost everywhere with a constant
plus a sum of two coordinate derivatives. The primitives may be singular.
No mean value, integral of the trace, or convergence is prescribed. -/
def PeriodicEntry (g : SquareTorus → ℝ) (c : ℝ) (j k : Fin 4) : Prop :=
  ∃ F G h l : SquareTorus → ℝ, AxisDerivative j F h ∧ AxisDerivative k G l ∧
    g =ᵐ[squareMass] (fun x => c + (h x + l x)/4)

theorem periodic_diagonal_mean {g : SquareTorus → ℝ} {c : ℝ} {j k : Fin 4}
    (hg : PeriodicEntry g c j k) :
    Integrable g squareMass ∧ (∫ x, g x ∂squareMass) = c := by
  obtain ⟨F,G,h,l,hh,hl,he⟩ := hg
  have hi : Integrable (fun x => (h x + l x)/4) squareMass :=
    (hh.2.1.add hl.2.1).div_const 4
  refine ⟨((integrable_const c).add hi).congr he.symm,?_⟩
  erw [integral_congr_ae he,integral_add (integrable_const c) hi,integral_const,
    probReal_univ,one_smul,integral_div,integral_add hh.2.1 hl.2.1,
    axis_derivative_mean hh,axis_derivative_mean hl,zero_add,zero_div,add_zero]

def PeriodicDiagonal (A : SquareTorus → SurfaceMatrix) (r s : ℝ) : Prop :=
  PeriodicEntry (fun x => (A x 0 0).re) r 0 1 ∧
  PeriodicEntry (fun x => (A x 1 1).re) s 2 3

@[expose] noncomputable def axisFirst (f : SquareTorus → ℝ) (j : Fin 4)
    (x : SquareTorus) : ℝ := deriv (fun t => f (x + axisStep j t)) 0

@[expose] noncomputable def axisSecond (f : SquareTorus → ℝ) (j : Fin 4)
    (x : SquareTorus) : ℝ := axisFirst (axisFirst f j) j x

theorem axisStep_add (j : Fin 4) (s t : ℝ) :
    axisStep j (s+t) = axisStep j s + axisStep j t := by
  funext k
  by_cases h : k = j <;> simp [axisStep,h]

/-- Both diagonal coefficients come from the same potential. The coefficients
are required to agree with its complex Hessian only on the free locus. -/
@[expose] def TorusPotential (A : SquareTorus → SurfaceMatrix) (r s : ℝ) : Prop :=
  ∃ f : SquareTorus → ℝ,
    (∀ j, Measurable (axisSecond f j) ∧ Integrable (axisSecond f j) squareMass ∧
      ∀ x, -x ≠ x → DifferentiableAt ℝ (fun t => axisFirst f j (x + axisStep j t)) 0) ∧
    ∀ x, -x ≠ x →
      (A x 0 0).re = r + (axisSecond f 0 x + axisSecond f 1 x)/4 ∧
      (A x 1 1).re = s + (axisSecond f 2 x + axisSecond f 3 x)/4

theorem diagonal_of_torus_potential {A : SquareTorus → SurfaceMatrix} {r s : ℝ}
    (h : TorusPotential A r s) : PeriodicDiagonal A r s := by
  obtain ⟨f,hf,hxy⟩ := h
  have haxis (j) : AxisDerivative j (axisFirst f j) (axisSecond f j) := by
    refine ⟨(hf j).1,(hf j).2.1,?_⟩
    intro x t ht
    have hd : HasDerivAt (fun u => axisFirst f j ((x + axisStep j t) + axisStep j u))
        (axisSecond f j (x + axisStep j t)) 0 :=
      ((hf j).2.2 _ ht).hasDerivAt
    have hd' : HasDerivAt (fun u => axisFirst f j ((x + axisStep j t) + axisStep j u))
        (axisSecond f j (x + axisStep j t)) (-t + t) := by
      rwa [neg_add_cancel]
    have he (u : ℝ) : (x + axisStep j t) + axisStep j (-t + u) =
        x + axisStep j u := by
      rw [add_assoc,← axisStep_add,← add_assoc t,add_neg_cancel,zero_add]
    simpa only [he] using hd'.comp_const_add (-t) t
  have hfree : ∀ᵐ x ∂squareMass, -x ≠ x := by
    filter_upwards [almost_every_regular_circle 0] with x hx
    simpa only [(periodic_axisStep 0).2,add_zero] using hx 0
  exact ⟨⟨_,_,_,_,haxis 0,haxis 1,hfree.mono fun x hx => (hxy x hx).1⟩,
    ⟨_,_,_,_,haxis 2,haxis 3,hfree.mono fun x hx => (hxy x hx).2⟩⟩

theorem periodic_product_trace {A B : SquareTorus → SurfaceMatrix} {a R : ℝ}
    (ha : 0 < a) (hA : PeriodicDiagonal A R R)
    (hB : PeriodicDiagonal B (R*a) (R/a)) :
    Integrable (fun x => productTraceLoss a (A x) (B x)) squareMass ∧
    (∫ x, productTraceLoss a (A x) (B x) ∂squareMass) = 4*(R-1) := by
  have hx := periodic_diagonal_mean hA.1
  have hy := periodic_diagonal_mean hA.2
  have hz := periodic_diagonal_mean hB.1
  have hw := periodic_diagonal_mean hB.2
  have h₁ : Integrable (fun x => (A x 0 0).re + (A x 1 1).re) squareMass :=
    hx.1.add hy.1
  have h₂ := hz.1.div_const a
  have h₃ := hw.1.const_mul a
  have h₁₂ : Integrable (fun x => (A x 0 0).re + (A x 1 1).re + (B x 0 0).re/a)
      squareMass := h₁.add h₂
  have h₄ : Integrable (fun x =>
      (A x 0 0).re + (A x 1 1).re + (B x 0 0).re/a + a*(B x 1 1).re)
      squareMass := h₁₂.add h₃
  refine ⟨h₄.sub (integrable_const 4),?_⟩
  unfold productTraceLoss
  erw [integral_sub h₄ (integrable_const 4),integral_add h₁₂ h₃,
    integral_add h₁ h₂,integral_add hx.1 hy.1,integral_div,integral_const_mul,
    hx.2,hy.2,
    hz.2,hw.2,
    integral_const,probReal_univ,one_smul]
  field_simp <;> ring

/-- A single scale t simultaneously fixes the displacement t³ and the
comparison parameter v(1+t²)². No trace error remains. The theorem
quantifies over fields with the indicated periodic derivative representation.
It does not assert existence of Ricci-flat metrics on a resolution. -/
theorem periodic_boundary_strict
    {v q : ℝ} (hv : 1 < v) (hq : q < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let a := v*(1+t^2)^2
    let R := Real.sqrt (1+(t^3)^2)
    ∀ A B : SquareTorus → SurfaceMatrix,
      (∀ x, (A x).PosDef) → (∀ x, (B x).PosDef) →
      (∀ x, (A x).det = 1) → (∀ x, (B x).det = 1) →
      PeriodicDiagonal A R R → PeriodicDiagonal B (R*a) (R/a) →
      MeasurableSet {x | (B x 0 0).re < v*(A x 0 0).re} →
      q*((intersectionSlice (exceptionalPath 1 (t^3)) (exceptionalPath a (t^3))-1)/2)
        < kummerMidpointDeficit v * squareMass.real (surfaceEvent v A B) := by
  have hv₀ : 0 < v := lt_trans zero_lt_one hv
  have hk : 0 < kummerMidpointDeficit v := by
    rw [kummer_deficit_formula hv₀]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hv)) (by positivity)
  filter_upwards [(boundary_scalar_strict hv hq).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hs ht
  change 0 < t at ht
  dsimp only
  intro A B hA hB hdA hdB hpA hpB hm
  have ha : 0 < v*(1+t^2)^2 := by positivity
  obtain ⟨hi,he⟩ := periodic_product_trace ha hpA hpB
  have h := surface_event_with_trace_error hv₀ ht A B hA hB hdA hdB hi hm
  dsimp only at h
  rw [he,(exceptional_path_intersections ha (t^3)).2.2.2,
    sub_self,zero_mul,zero_div,sub_zero] at h
  exact hs.trans_le (mul_le_mul_of_nonneg_left h hk.le)

theorem exceptional_budget_ge {v : ℝ} (hv : 1 < v) (t : ℝ) :
    0 < kummerMidpointDeficit v ∧
    kummerMidpointDeficit v ≤ (intersectionSlice (exceptionalPath 1 (t^3))
      (exceptionalPath (v*(1+t^2)^2) (t^3)) - 1)/2 := by
  let a := v*(1+t^2)^2
  have hv₀ : 0 < v := lt_trans zero_lt_one hv
  have hva : v ≤ a := le_mul_of_one_le_right hv₀.le (one_le_pow₀ (by nlinarith : 1 ≤ 1+t^2))
  have ha := hv₀.trans_le hva
  have hp : 0 < kummerMidpointDeficit v := by
    rw [kummer_deficit_formula hv₀]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hv)) (by positivity)
  have he : kummerMidpointDeficit a - kummerMidpointDeficit v =
      (a-v)*(a*v-1)/(4*a*v) := by
    rw [kummer_deficit_formula ha,kummer_deficit_formula hv₀]
    field_simp
    ring
  have hmon : kummerMidpointDeficit v ≤ kummerMidpointDeficit a := by
    apply sub_nonneg.mp
    rw [he]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hva)
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (hv.le.trans hva) hv.le))) (by positivity)
  refine ⟨hp,?_⟩
  rw [(exceptional_path_intersections ha (t^3)).2.2.1]
  exact hmon.trans (le_mul_of_one_le_left (hp.le.trans hmon) (le_add_of_nonneg_right (sq_nonneg _)))

/-- A conditional boundary limit on the torus. All quantities in the
ratio are defined independently of this limit. No common rate of approach
of the potentials, derivative bounds in t, or event convergence is needed. -/
theorem periodic_boundary_limit {v : ℝ} (hv : 1 < v)
    (A B : ℝ → SquareTorus → SurfaceMatrix)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      let a := v*(1+t^2)^2
      let R := Real.sqrt (1+(t^3)^2)
      (∀ x, (A t x).PosDef) ∧ (∀ x, (B t x).PosDef) ∧
      (∀ x, (A t x).det = 1) ∧ (∀ x, (B t x).det = 1) ∧
      TorusPotential (A t) R R ∧ TorusPotential (B t) (R*a) (R/a) ∧
      MeasurableSet {x | (B t x 0 0).re < v*(A t x 0 0).re}) :
    Tendsto (fun t : ℝ =>
      kummerMidpointDeficit v * squareMass.real (surfaceEvent v (A t) (B t)) /
        ((intersectionSlice (exceptionalPath 1 (t^3))
          (exceptionalPath (v*(1+t^2)^2) (t^3))-1)/2)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    filter_upwards [h,periodic_boundary_strict hv hq] with t ht hstrict
    obtain ⟨ha,hb,hda,hdb,hpa,hpb,hm⟩ := ht
    obtain ⟨hp,hle⟩ := exceptional_budget_ge hv t
    apply (lt_div_iff₀ (hp.trans_le hle)).mpr
    exact hstrict (A t) (B t) ha hb hda hdb (diagonal_of_torus_potential hpa)
      (diagonal_of_torus_potential hpb) hm
  · intro c hc
    apply Eventually.of_forall
    intro t
    obtain ⟨hp,hle⟩ := exceptional_budget_ge hv t
    apply lt_of_le_of_lt _ hc
    apply (div_le_iff₀ (hp.trans_le hle)).mpr
    rw [one_mul]
    have hm : squareMass.real (surfaceEvent v (A t) (B t)) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact (mul_le_of_le_one_right hp.le hm).trans hle

end CYDistortion.Kummer
