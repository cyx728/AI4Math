module
public import Pending.SecantTransfer06
public import Pending.L2Geometric06
public import Mathlib.Topology.Sequences
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Surface specialization. Compactness is imposed on the family of
harmonic directions, never on the normalized moving Ricci-flat secants.
The normalized secant converges in mean square by the three periods. -/
public section
open MeasureTheory Filter
open scoped Topology
namespace CYDistortion.Secant
set_option maxHeartbeats 1400000
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- a = half the trace of the complex Hermitian matrix minus one.
b and v are the two traceless coordinate triples in any local unitary basis.
Only the scalar invariants must be continuous. -/
structure SurfacePeriods (μ : Measure X) (d : ℝ) (a q : C(X,ℝ)) where
  pos : 0 < d
  trace_pos : ∀ x, 0 < 1+a x
  q_nonneg : ∀ x, 0 ≤ q x
  b : X → FlatTriple
  v : X → FlatTriple
  det : ∀ x, (1+a x)^2 - tripleSq (b x) = 1
  primitive : ∀ x, (q x)^2 = tripleSq (v x)
  continuous_pair : Continuous (fun x => tripleDot (b x) (v x))
  mixed_area : (∫ x, a x ∂μ) = d
  primitive_square : (∫ x, (q x)^2 ∂μ) = 1
  mixed_primitive : (∫ x, tripleDot (b x) (v x) ∂μ) = Real.sqrt (d*(2+d))

private theorem ci {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A single finite-distance estimate against an arbitrary continuous
target. Neither differentiability of the Yau map nor positivity of a
limiting energy is required for this estimate. -/
theorem SurfacePeriods.distance {d : ℝ} {a q : C(X,ℝ)}
    (h : SurfacePeriods μ d a q) (g : C(X,ℝ)) :
    (∫ x, (Real.sqrt (a x / d) - g x)^2 ∂μ) ≤
      (4*d)*‖q‖^2 + 2*‖q-g‖^2 := by
  have hd := h.pos
  let p := fun x => Real.sqrt (a x / d)
  let N := Real.sqrt (d*(2+d))
  let c := fun x => tripleDot (h.b x) (h.v x) / N
  have hn : 0 < N := Real.sqrt_pos.2 (by positivity)
  have ha (x : X) : 0 ≤ a x := by
    have hb : 0 ≤ tripleSq (h.b x) := by unfold tripleSq; positivity
    by_contra! hn'
    have hk : (1+a x)^2 < (1:ℝ)^2 :=
      pow_lt_pow_left₀ (by linarith) (h.trace_pos x).le (by decide)
    linarith only [hk,hb,h.det x]
  have hp (x : X) : (p x)^2 = a x/d := Real.sq_sqrt (div_nonneg (ha x) hd.le)
  have cp : Continuous p := (a.continuous.div_const d).sqrt
  have cc : Continuous c := h.continuous_pair.div_const _
  have mp : (∫ x, (p x)^2 ∂μ) = 1 := by
    simp_rw [hp]
    rw [integral_div,h.mixed_area,div_self hd.ne']
  have mc : (∫ x, c x ∂μ) = 1 := by
    unfold c
    rw [integral_div,h.mixed_primitive]
    exact div_self hn.ne'
  have gram (x : X) :
      (2+d)*(c x)^2 ≤ (p x)^2*((2+d*(p x)^2)*(q x)^2) := by
    apply gram_of_coordinates (N := N) hd (h.b x) (h.v x)
    · rw [hp,mul_div_cancel₀ _ hd.ne']
      exact h.det x
    · exact h.primitive x
    · exact mul_div_cancel₀ _ hn.ne'
    · exact Real.sq_sqrt (by positivity)
  have i₁ : Integrable (fun x => (p x-q x)^2) μ := ci ((cp.sub q.continuous).pow 2)
  have i₂ : Integrable (fun x => (p x)^2*(q x)^2) μ :=
    ci ((cp.pow 2).mul (q.continuous.pow 2))
  have hs := comparison_integral (μ := μ) (p := p) (q := q) (C := c) hd
    (fun x => Real.sqrt_nonneg _) h.q_nonneg gram (ci (cp.pow 2))
    (ci (q.continuous.pow 2)) (ci cc) i₂ i₁ mp h.primitive_square mc
  have hb : (∫ x, (p x)^2*(q x)^2 ∂μ) ≤ ‖q‖^2 := by
    have hi : Integrable (fun x => (p x)^2) μ := ci (cp.pow 2)
    have hm : (∫ x, (p x)^2*‖q‖^2 ∂μ) = ‖q‖^2 := by
      rw [integral_mul_const,mp,one_mul]
    refine le_trans (integral_mono i₂ (hi.mul_const _) ?_) hm.le
    intro x
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (p x))
    have hx := q.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_of_nonneg (h.q_nonneg x)] at hx
    exact pow_le_pow_left₀ (h.q_nonneg x) hx 2
  have htriangle : (∫ x, (p x-g x)^2 ∂μ) ≤
      ∫ x, 2*(p x-q x)^2 + 2*‖q-g‖^2 ∂μ := by
    apply integral_mono (ci ((cp.sub g.continuous).pow 2))
      ((i₁.const_mul 2).add (integrable_const (2*‖q-g‖^2)))
    intro x
    have hk := pow_le_pow_left₀ (norm_nonneg _) ((q-g).norm_coe_le_norm x) 2
    change ‖q x-g x‖^2 ≤ ‖q-g‖^2 at hk
    rw [Real.norm_eq_abs,sq_abs] at hk
    change (p x-g x)^2 ≤ 2*(p x-q x)^2 + 2*‖q-g‖^2
    linarith only [hk,sq_nonneg (p x-2*q x+g x)]
  rw [integral_add (i₁.const_mul 2) (integrable_const (2*‖q-g‖^2)),
    integral_const_mul,integral_const,probReal_univ,one_smul] at htriangle
  change (∫ x, (p x-g x)^2 ∂μ) ≤ _
  linarith only [htriangle,hs,mul_le_mul_of_nonneg_left hb hd.le]

/-- Compact direction extraction for two moving endpoints. The background
parameter y can move at any rate compared to d. -/
theorem surface_subsequence {Y Θ : Type*} [TopologicalSpace Y] [TopologicalSpace Θ]
    [FirstCountableTopology Θ] {K : Set Θ} (hK : IsCompact K)
    (f : Y × Θ → C(X,ℝ)) (hf : Continuous f)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {θ : ℕ → Θ} (hθ : ∀ j, θ j ∈ K)
    {a : ℕ → C(X,ℝ)} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ j, SurfacePeriods μ (d j) (a j) (f (y j,θ j))) :
    ∃ z ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (θ ∘ φ) atTop (𝓝 z) ∧
      Tendsto (fun j => ∫ x, (Real.sqrt (a (φ j) x/d (φ j)) - f (y₀,z) x)^2 ∂μ)
        atTop (𝓝 0) := by
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hK.tendsto_subseq hθ
  have hφ' := hφ.tendsto_atTop
  let q := fun j => f (y (φ j),θ (φ j))
  let g := f (y₀,z)
  have hq : Tendsto q atTop (𝓝 g) :=
    (hf.tendsto _).comp ((hy.comp hφ').prodMk_nhds hlim)
  have hnorm : Tendsto (fun j => ‖q j-g‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hq.sub (tendsto_const_nhds (x := g))).norm
  have hup : Tendsto (fun j => (4*d (φ j))*‖q j‖^2 + 2*‖q j-g‖^2) atTop (𝓝 0) := by
    simpa using (((hd.comp hφ').const_mul 4).mul (hq.norm.pow 2)).add
      ((hnorm.pow 2).const_mul 2)
  refine ⟨z,hz,φ,hφ,hlim,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun j => (h (φ j)).distance g)

end CYDistortion.Secant
