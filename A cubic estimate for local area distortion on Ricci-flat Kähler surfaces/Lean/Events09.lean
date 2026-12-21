module
public import Pencil09
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]


variable {e : ∀ p, TangentSpace 𝓘(ℝ,F) (M := M) p ≃ₗ[ℝ] V p} {J : (p : M) → TangentSpace 𝓘(ℝ,F) (M := M) p →L[ℝ] TangentSpace 𝓘(ℝ,F) (M := M) p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}

/-- All uniform upper bounds on sufficiently small two-sided line events,
with the first metric fixed. -/
@[expose] def eventCaps09 (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : Set ℝ :=
  {L | 0 ≤ L ∧ ∃ r : ℝ, 0 < r ∧ ∀ (b : ℝ) (B W : LineForm V) (g : C(M,ℝ)),
    ClosedComparison μ e J b B W g → b < r → ∀ c : ℝ, 0 < c →
      c*μ.real (lineEventAt e B (stretchRoot c))/b ≤ L}

@[expose] noncomputable def fixedQ09 (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : ℝ := sInf (eventCaps09 μ e J)

theorem one_eventCap09 : 1 ∈ eventCaps09 μ e J := by
  refine ⟨zero_le_one,1,zero_lt_one,?_⟩
  intro b B W g h _ c hc
  obtain ⟨⟨p⟩,_⟩ := ClosedComparison.periods μ h
  rw [ClosedComparison.event μ h hc,div_le_iff₀ p.pos,one_mul]
  let a : C(M,ℝ) := B.t-1
  have hi : Integrable a μ :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (x : M) : 0 ≤ a x := by
    change 0 ≤ B.t x - 1
    nlinarith [h.det x,h.positive x,sq_nonneg (B.z x)]
  have hb : c*μ.real {x | c ≤ a x} ≤ ∫ x, a x ∂μ :=
    event_volume_budget (measurableSet_le measurable_const a.continuous.measurable)
      hi hn (fun _ hx => hx)
  exact hb.trans_eq p.mixed_area

/-- If a given level exceeds the actual fixed-end score, the explicit
positive unit pencil has an insoluble member at every small scale. -/
theorem level_obstruction09 (h : ClosedComparison μ e J d A H q)
    (h₀ : closedOnSections (fun p v w => inner ℝ (J p v) w))
    {s : ℝ} (hs : 0 < s) (hf : fixedQ09 μ e J < levelCharge μ q s)
    {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ b < η ∧ positiveUnit09 μ e J (pencil09 H q b) ∧
      ¬ ∃ B : LineForm V, volumeSolution09 μ e J (pencil09 H q b) B := by
  by_contra! hall
  apply hf.not_ge
  apply le_csInf ⟨1,one_eventCap09 μ⟩
  rintro L ⟨_,r,hr,hu⟩
  obtain ⟨b,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hz : Tendsto (fun j => Real.sqrt ((1+b j)^2-1)*‖q‖) atTop (𝓝 0) := by
    simpa using ((((ht.const_add 1).pow 2).sub_const 1).sqrt.mul_const ‖q‖)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually (gt_mem_nhds hη)).and
    (hz.eventually (gt_mem_nhds zero_lt_one)))
  let u := fun j => b (j+N)
  have ht' : Tendsto u atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  have hh (j : ℕ) : ∃ B : LineForm V, ClosedComparison μ e J (u j) B (pencil09 H q (u j)) q := by
    obtain ⟨hl,hz'⟩ := hN (j+N) (Nat.le_add_left _ _)
    have hw := pencil_admissible09 μ h h₀ (hp (j+N)) hz'
    obtain ⟨B,hs'⟩ := hall (u j) (hp _) hl hw
    exact ⟨B,pencil_solution09 μ h (hp _) hw hs'⟩
  choose B hB using hh
  have per (j : ℕ) := Classical.choice (ClosedComparison.periods μ (hB j)).1
  refine level_of_small_comparisons ht' per ?_ hs
  filter_upwards [ht'.eventually (gt_mem_nhds hr)] with j hj
  intro c hc
  have hL := hu _ _ _ _ (hB j) hj c hc
  rw [ClosedComparison.event μ (hB j) hc] at hL
  exact hL

theorem moment_obstruction09 (h : RawComparison μ e J d A H)
    (hf : (24/5)*weightedMoment μ d A (normalizedLineProfile d H) < (1-fixedQ09 μ e J)^3)
    {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ b < η ∧
      positiveUnit09 μ e J (pencil09 H (normalizedLineProfile d H) b) ∧
      ¬ ∃ B : LineForm V, volumeSolution09 μ e J (pencil09 H (normalizedLineProfile d H) b) B := by
  have hc := RawComparison.normalize μ h
  obtain ⟨⟨p⟩,_⟩ := ClosedComparison.periods μ hc
  have hl : 0 ≤ fixedQ09 μ e J := le_csInf ⟨1,one_eventCap09 μ⟩ (fun _ hx => hx.1)
  have hu : fixedQ09 μ e J ≤ 1 := csInf_le ⟨0,fun _ hx => hx.1⟩ (one_eventCap09 μ)
  by_contra hn
  have hlevel (s : ℝ) (hs : 0 < s) :
      levelCharge μ (normalizedLineProfile d H) s ≤ 1-(1-fixedQ09 μ e J) := by
    rw [sub_sub_cancel]
    exact le_of_not_gt (fun he => hn (level_obstruction09 μ hc h.background hs he hη))
  have hb := integrated_lowLoss (sub_nonneg.mpr hu) (sub_le_self _ hl) p.q_nonneg hlevel
  apply hf.not_ge
  unfold weightedMoment
  have hp := p.low_floor
  simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply] at hp
  linarith only [hp,hb]

end CYDistortion
