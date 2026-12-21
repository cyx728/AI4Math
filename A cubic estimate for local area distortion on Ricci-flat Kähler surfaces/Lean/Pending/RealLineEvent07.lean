module
public import Pending.ClosedPair07
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The trace cutoff is the actual two-sided line event, without an
assumed eigenvalue-to-event identity. Area on a complex line is the
squared length in any of its nonzero generating directions. -/
public section
open Filter MeasureTheory Bundle
open scoped Topology Manifold Bundle
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 3500000

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [IsManifold 𝓘(ℝ,F) 2 M] [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))
attribute [local instance] real_plane_projectable


open Secant

@[expose] noncomputable def stretchRoot (c : ℝ) : ℝ :=
  1+c+Real.sqrt ((1+c)^2-1)

theorem stretchRoot_gt {c : ℝ} (hc : 0 < c) : 1 < stretchRoot c := by
  unfold stretchRoot
  linarith [Real.sqrt_nonneg ((1+c)^2-1)]

theorem stretchRoot_le {t z c : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (hd : t^2-z^2=1) (hc : 0 < c) :
    stretchRoot c ≤ t+z ↔ c ≤ t-1 := by
  have he : z = Real.sqrt (t^2-1) := by
    rw [show t^2-1=z^2 by linarith,Real.sqrt_sq hz]
  unfold stretchRoot
  rw [he]
  constructor
  · intro h
    by_contra! hlt
    have hs : t^2-1 ≤ (1+c)^2-1 :=
      sub_le_sub (pow_le_pow_left₀ ht.le (show t ≤ 1+c by linarith) 2) le_rfl
    linarith only [h,hlt,Real.sqrt_le_sqrt hs]
  · intro h
    have hs : (1+c)^2-1 ≤ t^2-1 :=
      sub_le_sub (pow_le_pow_left₀ (by positivity) (show 1+c ≤ t by linarith) 2) le_rfl
    linarith only [h,Real.sqrt_le_sqrt hs]

@[expose] noncomputable def lineAreaAt (e : ∀ p, TR p ≃ₗ[ℝ] V p) (A : LineForm V)
    (p : M) (v : TR p) : ℝ :=
  blockMetric (fun x => realPlane (e x) (A.P x)) (A.t p+A.z p) (A.t p-A.z p) p v v

@[expose] def lineEventAt (e : ∀ p, TR p ≃ₗ[ℝ] V p) (A : LineForm V) (r : ℝ) : Set M :=
  {p | ∃ v : TR p, v ≠ 0 ∧
    (r * inner ℝ v v ≤ lineAreaAt e A p v ∨ r * lineAreaAt e A p v ≤ inner ℝ v v)}

theorem line_bounds (e : ∀ p, TR p ≃ₗ[ℝ] V p) (A : LineForm V)
    (p : M) (hz : 0 ≤ A.z p) (v : TR p) :
    (A.t p-A.z p)*inner ℝ v v ≤ lineAreaAt e A p v ∧
    lineAreaAt e A p v ≤ (A.t p+A.z p)*inner ℝ v v := by
  let K := fun x => realPlane (e x) (A.P x)
  let R := (K p).starProjection
  have hs : inner ℝ v v = inner ℝ (R v) (R v) + inner ℝ (v-R v) (v-R v) := by
    have hu := blockMetric_orthogonal_sum K 1 1 p v v
    simp only [blockMetric,blockScale,one_smul,add_sub_cancel,mul_one,one_mul] at hu
    simpa [R] using hu
  unfold lineAreaAt
  rw [blockMetric_orthogonal_sum,hs]
  change (A.t p - A.z p) * (inner ℝ (R v) (R v) + inner ℝ (v-R v) (v-R v)) ≤
      (A.t p+A.z p)*inner ℝ (R v) (R v) + (A.t p-A.z p)*inner ℝ (v-R v) (v-R v) ∧
    (A.t p+A.z p)*inner ℝ (R v) (R v) + (A.t p-A.z p)*inner ℝ (v-R v) (v-R v) ≤
      (A.t p+A.z p)*(inner ℝ (R v) (R v) + inner ℝ (v-R v) (v-R v))
  have ha : 0 ≤ inner ℝ (R v) (R v) := real_inner_self_nonneg
  have hb : 0 ≤ inner ℝ (v-R v) (v-R v) := real_inner_self_nonneg
  constructor <;> linarith only [mul_nonneg hz ha,mul_nonneg hz hb]

theorem ClosedComparison.event {e : ∀ p, TR p ≃ₗ[ℝ] V p}
    {J : (p : M) → TR p →L[ℝ] TR p} {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}
    (h : ClosedComparison μ e J d A H q) {c : ℝ} (hc : 0 < c) :
    lineEventAt e A (stretchRoot c) = {p | c ≤ A.t p-1} := by
  ext p
  simp only [lineEventAt,Set.mem_setOf_eq]
  rw [← stretchRoot_le (h.positive p) (h.ordered p) (h.det p) hc]
  constructor
  · rintro ⟨v,hv,he⟩
    have hv' := real_inner_self_pos.mpr hv
    obtain ⟨hl,hu⟩ := line_bounds e A p (h.ordered p) v
    rcases he with hf | hb
    · exact le_of_mul_le_mul_right (hf.trans hu) hv'
    · have hr : 0 < stretchRoot c := zero_lt_one.trans (stretchRoot_gt hc)
      have hk := (mul_le_mul_of_nonneg_left hl hr.le).trans hb
      obtain ⟨hp,_,hprod⟩ := ClosedComparison.positive_roots μ h p
      apply le_of_mul_le_mul_right _ hp
      rw [hprod]
      apply le_of_mul_le_mul_right _ hv'
      rw [one_mul,mul_assoc]
      exact hk
  · intro he
    let K := fun x => realPlane (e x) (A.P x)
    have hr : Module.finrank ℝ (K p) = 2 := by
      dsimp only [K]
      rw [real_plane_finrank,A.rank,mul_one]
    have hn : K p ≠ ⊥ := by intro hz; rw [hz] at hr; simp at hr
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    refine ⟨v,hv',Or.inl ?_⟩
    have hval : lineAreaAt e A p v = (A.t p + A.z p)*inner ℝ v v := by
      change blockMetric K _ _ p v v = _
      rw [blockMetric_orthogonal_sum,(K p).starProjection_eq_self_iff.mpr hv]
      simp
    rw [hval]
    exact mul_le_mul_of_nonneg_right he real_inner_self_nonneg

end CYDistortion
