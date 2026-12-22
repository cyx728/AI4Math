module
public import EventFormula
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


theorem fixed_score_iff_sequence : fixedQ09 μ e J = 1 ↔ nearAtSurface μ e J := by
  have hbd : BddBelow (eventCaps09 μ e J) := ⟨0,fun _ hx => hx.1⟩
  have hup := one_eventCap09 μ (e := e) (J := J)
  obtain ⟨_,R,hR,hu⟩ := hup
  constructor
  · intro h
    obtain ⟨u,_,hpos,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    let r := fun j => min (u j) (min R 1)
    have hr (j : ℕ) : 0 < r j := lt_min (hpos j) (lt_min hR zero_lt_one)
    have hz (j : ℕ) : 0 ≤ 1-r j :=
      sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
    have ex (j : ℕ) : ∃ (d c : ℝ) (A H : LineForm V) (q : C(M,ℝ)),
        ClosedComparison μ e J d A H q ∧ d < r j ∧ 0 < c ∧
        1-r j < c*μ.real (lineEventAt e A (stretchRoot c))/d := by
      by_contra! hn
      have hm : 1-r j ∈ eventCaps09 μ e J :=
        ⟨hz j,r j,hr j,fun d A H q hd hl c hc => hn d c A H q hd hl hc⟩
      have hk : fixedQ09 μ e J ≤ 1-r j := csInf_le hbd hm
      linarith only [h,hk,hr j]
    choose d c A H q hq using ex
    have hscale (j : ℕ) := (Classical.choice (ClosedComparison.periods μ (hq j).1).1).pos
    refine ⟨d,c,A,H,q,fun j => (hq j).1,?_,fun j => (hq j).2.2.1,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun j => (hscale j).le) (fun j => (hq j).2.1.le.trans (min_le_left _ _))
    · have ht' : Tendsto (fun j => 1-u j) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
        (fun j => (sub_le_sub_left (min_le_left _ _) _).trans (hq j).2.2.2.le)
        (fun j => hu _ _ _ _ (hq j).1
          ((hq j).2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) _ (hq j).2.2.1)
  · rintro ⟨d,c,A,H,q,hq,ht,hc,hl⟩
    refine le_antisymm (csInf_le hbd (one_eventCap09 μ))
      (le_csInf ⟨1,one_eventCap09 μ⟩ ?_)
    rintro L ⟨_,r,hr,hL⟩
    apply le_of_tendsto hl
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with j hj
    exact hL _ _ _ _ (hq j) hj _ (hc j)

theorem event_rigidity
    (D : CovariantDerivative 𝓘(ℝ,F) F TR) (hD : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ,F)) (F := F) (V := TR) (by exact D))
    (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (he : ∀ p v w, inner ℝ v w = (inner ℂ (e p v) (e p w)).re)
    (J : (p : M) → TR p →L[ℝ] TR p) (heJ : ∀ p v, e p (J p v) = Complex.I • e p v)
    (hJ : TangentEndDifferentiable J)
    (hDJ : ∀ (U : (y : M) → TR y) (p : M), VecDiff (T% U) p →
      ∀ v, D (fun y => J y (U y)) p v = J p (D U p v))
    (ω : CartanForm 𝓘(ℝ,F) M) (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (charts : closedLineCharts e J) (hK : IsCompact (primitiveProfiles μ e J)) :
    (fixedQ09 μ e J = 1 ↔ ∃ P, ParallelComplexDistribution 1 1 D e J P) ∧
    (fixedQ09 μ e J = 1 ↔ smallWeightedMoment μ e J) ∧
    (fixedQ09 μ e J = 1 → ∀ d : ℝ, 0 < d → ∃ A : LineForm V,
      ClosedComparison μ e J d A A 1 ∧ weightedMoment μ d A 1 = 0) := by
  obtain ⟨hp,hm,heq⟩ := surface_equivalences μ D hD hg e he J heJ hJ hDJ ω homega charts hK
  have h := (fixed_score_iff_sequence μ).trans hp
  exact ⟨h,h.trans hm.symm,fun hf => heq (hm.mpr (h.mp hf))⟩

end CYDistortion
