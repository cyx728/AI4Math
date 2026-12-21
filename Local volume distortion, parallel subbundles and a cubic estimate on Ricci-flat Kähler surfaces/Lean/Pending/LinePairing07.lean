module
public import Pending.Intersection07
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Invariant coordinates for the polarized determinant of Hermitian
two by two forms. Ordered lines need not vary continuously at repeated roots. -/
public section
open MeasureTheory
namespace CYDistortion.Secant
set_option maxHeartbeats 1300000

section Lines
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

@[expose] noncomputable def lineCos (P Q : Submodule ℂ E) : ℝ :=
  ‖P.starProjection.comp Q.starProjection‖^2 +
    ‖Q.starProjection.comp P.starProjection‖^2 - 1

theorem lineCos_comm (P Q : Submodule ℂ E) : lineCos P Q = lineCos Q P := by
  unfold lineCos
  rw [add_comm]

private theorem comp_le (P Q : Submodule ℂ E) : ‖P.starProjection.comp Q.starProjection‖ ≤ 1 :=
  (P.starProjection.opNorm_comp_le Q.starProjection).trans
    (mul_le_one₀ P.starProjection_norm_le (norm_nonneg _) Q.starProjection_norm_le)

theorem lineCos_sq (P Q : Submodule ℂ E) : (lineCos P Q)^2 ≤ 1 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (comp_le P Q) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (comp_le Q P) 2
  have hl : -1 ≤ lineCos P Q := by
    unfold lineCos
    linarith only [sq_nonneg ‖P.starProjection.comp Q.starProjection‖,
      sq_nonneg ‖Q.starProjection.comp P.starProjection‖]
  have hu : lineCos P Q ≤ 1 := by unfold lineCos; linarith only [h₁,h₂]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem lineCos_self (P : Submodule ℂ E) (hP : Module.finrank ℂ P = 1) : lineCos P P = 1 := by
  have hn : P ≠ ⊥ := by intro he; rw [he] at hP; simp at hP
  unfold lineCos
  rw [Submodule.starProjection_comp_starProjection_of_le (le_refl P),P.norm_starProjection hn]
  ring
end Lines

variable {X : Type*} [TopologicalSpace X]
  {V : X → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]

structure LineForm {X : Type*} [TopologicalSpace X] (V : X → Type*)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)] where
  P : ∀ p, Submodule ℂ (V p)
  rank : ∀ p, Module.finrank ℂ (P p) = 1
  corank : ∀ p, Module.finrank ℂ (P p)ᗮ = 1
  t : C(X,ℝ)
  z : C(X,ℝ)

@[expose] noncomputable def polar (A B : LineForm V) (x : X) : ℝ :=
  A.t x * B.t x - A.z x * B.z x * lineCos (A.P x) (B.P x)

theorem polar_comm (A B : LineForm V) (x : X) : polar A B x = polar B A x := by
  unfold polar
  rw [lineCos_comm]
  ring

theorem polar_self (A : LineForm V) (x : X) : polar A A x = (A.t x)^2-(A.z x)^2 := by
  unfold polar
  rw [lineCos_self _ (A.rank x)]
  ring

@[expose] noncomputable def aligned (H : LineForm V) : Components X :=
  ⟨H.t,fun p => ⟨H.z p,0,0⟩⟩

@[expose] noncomputable def inclined (A H : LineForm V) : Components X :=
  ⟨A.t,fun p =>
    let c := lineCos (A.P p) (H.P p)
    ⟨A.z p*c,A.z p*Real.sqrt (1-c^2),0⟩⟩

theorem aligned_norm (H : LineForm V) (p : X) :
    tripleSq ((aligned H).part p) = (H.z p)^2 := by simp [aligned,tripleSq]

theorem inclined_norm (A H : LineForm V) (p : X) :
    tripleSq ((inclined A H).part p) = (A.z p)^2 := by
  have hc := sub_nonneg.mpr (lineCos_sq (A.P p) (H.P p))
  simp only [inclined,tripleSq,mul_pow,Real.sq_sqrt hc]
  ring

theorem paired_dot (A H : LineForm V) (p : X) :
    tripleDot ((inclined A H).part p) ((aligned H).part p) =
      A.t p * H.t p - polar A H p := by
  simp only [inclined,aligned,tripleDot,polar]
  ring

variable [MeasurableSpace X] {μ : Measure X}

theorem component_polarization (A H : LineForm V) :
    mixedArea μ (inclined A H) (aligned H) = ∫ p, polar A H p ∂μ := by
  unfold mixedArea
  simp_rw [paired_dot]
  change (∫ p, A.t p * H.t p - (A.t p * H.t p - polar A H p) ∂μ) = _
  simp only [sub_sub_cancel]

theorem polarized_self {A : LineForm V} {B : Components X}
    (ht : B.halfTrace = A.t) (hz : ∀ p, tripleSq (B.part p) = (A.z p)^2) :
    mixedArea μ B B = ∫ p, polar A A p ∂μ := by
  have hdot (v : FlatTriple) : tripleDot v v = tripleSq v := by
    unfold tripleDot tripleSq
    ring
  unfold mixedArea
  simp_rw [hdot,hz,ht,polar_self,sq]

/-- Equality against the base, the metric and the constant-trace field is
enough. The conversion uses no frame continuity. -/
theorem component_periods (A H : LineForm V)
    (hbase : (∫ p, A.t p ∂μ) = ∫ p, H.t p ∂μ)
    (hself : (∫ p, polar A A p ∂μ) = ∫ p, polar H A p ∂μ)
    (hmix : (∫ p, polar A H p ∂μ) = ∫ p, polar H H p ∂μ) :
    samePeriods μ {baseComponents X,inclined A H,aligned H} (inclined A H) (aligned H) := by
  intro W hW
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hW
  rcases hW with rfl | rfl | rfl
  · simpa [mixedArea,baseComponents,tripleDot,inclined,aligned] using hbase
  · rw [polarized_self (A := A) (B := inclined A H) rfl (inclined_norm A H),hself]
    unfold mixedArea
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    change polar H A p = H.t p * A.t p - tripleDot ((aligned H).part p) ((inclined A H).part p)
    simp only [aligned,inclined,tripleDot,polar,lineCos_comm (H.P p) (A.P p)]
    ring
  · rw [component_polarization,polarized_self (A := H) (B := aligned H) rfl (aligned_norm H)]
    exact hmix

end CYDistortion.Secant
