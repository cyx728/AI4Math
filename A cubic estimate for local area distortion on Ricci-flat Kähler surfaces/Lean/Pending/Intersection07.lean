module
public import Pending.SurfaceSecant06
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed intersection pairing in a unitary frame. A change of frame
may rotate the primitive coordinates, but all tested pairings are scalar.
The class relation is equality of pairings against all closed tests.
A constant-trace representative is an input. Its primitive norm, scale and
mixed moment are computed here, not part of that input. -/
public section
open MeasureTheory Filter
namespace CYDistortion.Secant
set_option maxHeartbeats 1300000

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

structure Components (X : Type*) [TopologicalSpace X] where
  halfTrace : C(X,ℝ)
  part : X → FlatTriple

@[expose] noncomputable def baseComponents (X : Type*) [TopologicalSpace X] : Components X :=
  ⟨1,fun _ => ⟨0,0,0⟩⟩

@[expose] noncomputable def mixedArea (μ : Measure X) (A B : Components X) : ℝ :=
  ∫ p, A.halfTrace p * B.halfTrace p - tripleDot (A.part p) (B.part p) ∂μ

@[expose] def samePeriods (μ : Measure X) (Z : Set (Components X))
    (A B : Components X) : Prop :=
  ∀ W ∈ Z, mixedArea μ A W = mixedArea μ B W

theorem mixed_base (A : Components X) :
    mixedArea μ A (baseComponents X) = ∫ x, A.halfTrace x ∂μ := by
  simp [mixedArea,baseComponents,tripleDot]

theorem mixed_comm (A B : Components X) : mixedArea μ A B = mixedArea μ B A := by
  unfold mixedArea
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change A.halfTrace x * B.halfTrace x - tripleDot _ _ =
      B.halfTrace x * A.halfTrace x - tripleDot _ _
    unfold tripleDot
    ring

private theorem self_pair (v : FlatTriple) : tripleDot v v = tripleSq v := by
  unfold tripleDot tripleSq
  ring

private theorem integrable_c {f : X → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[expose] noncomputable def divided (v : FlatTriple) (s : ℝ) : FlatTriple :=
  ⟨v.x/s,v.y/s,v.z/s⟩

theorem divided_sq (v : FlatTriple) (s : ℝ) :
    tripleSq (divided v s) = tripleSq v / s^2 := by
  simp only [divided,tripleSq,div_pow,add_div]

theorem divided_pair (u v : FlatTriple) (s : ℝ) :
    tripleDot u (divided v s) = tripleDot u v / s := by
  simp only [divided,tripleDot,add_div,mul_div_assoc]

/-- The first and third polarized moments follow just by testing on the
base, the original field, and its representative. -/
theorem from_intersection {Z : Set (Components X)} {A H : Components X} {m : ℝ}
    (hI : baseComponents X ∈ Z) (hA : A ∈ Z) (hH : H ∈ Z)
    (hc : samePeriods μ Z A H) (htr : ∀ x, H.halfTrace x = m)
    (hdet : ∀ x, (A.halfTrace x)^2 - tripleSq (A.part x) = 1)
    (hAH : Continuous (fun x => tripleDot (A.part x) (H.part x)))
    (hHH : Continuous (fun x => tripleSq (H.part x))) :
    (∫ x, A.halfTrace x ∂μ) = m ∧
    (∫ x, tripleSq (H.part x) ∂μ) = m^2-1 ∧
    (∫ x, tripleDot (A.part x) (H.part x) ∂μ) = m^2-1 := by
  have hm := hc _ hI
  rw [mixed_base,mixed_base] at hm
  simp_rw [htr] at hm
  rw [integral_const,probReal_univ,one_smul] at hm
  have ha : mixedArea μ A A = 1 := by
    unfold mixedArea
    simp_rw [self_pair,← sq,hdet]
    rw [integral_const,probReal_univ,one_smul]
  have hmixed := (mixed_comm (μ := μ) A H).trans ((hc _ hA).symm.trans ha)
  have hh := (hc _ hH).symm.trans hmixed
  unfold mixedArea at hmixed hh
  simp_rw [htr] at hmixed
  simp_rw [htr,self_pair] at hh
  rw [integral_sub (integrable_const (m*m)) (integrable_c hHH),
    integral_const,probReal_univ,one_smul] at hh
  rw [integral_sub ((integrable_c A.halfTrace.continuous).mul_const m)
    (integrable_c hAH),integral_mul_const,hm] at hmixed
  exact ⟨hm,by linarith only [hh],by linarith only [hmixed]⟩

variable [μ.IsOpenPosMeasure]

theorem mean_trace_gt_one (A : Components X)
    (hpos : ∀ x, 0 < A.halfTrace x)
    (hdet : ∀ x, (A.halfTrace x)^2 - tripleSq (A.part x) = 1)
    (hne : ∃ p, A.halfTrace p ≠ 1) :
    1 < ∫ x, A.halfTrace x ∂μ := by
  have hp (x : X) : 1 ≤ A.halfTrace x := by
    have hs : 0 ≤ tripleSq (A.part x) := by unfold tripleSq; positivity
    nlinarith [hdet x,hpos x]
  have hi : Integrable (fun x => A.halfTrace x) μ := integrable_c A.halfTrace.continuous
  have hu : (∫ _ : X, (1:ℝ) ∂μ) = 1 := by rw [integral_const,probReal_univ,one_smul]
  refine lt_of_le_of_ne (hu.symm.le.trans (integral_mono (integrable_const _) hi hp)) ?_
  intro he
  have hae := (integral_eq_iff_of_ae_le (integrable_const (1:ℝ)) hi
    (Eventually.of_forall hp)).mp (hu.trans he)
  have hall := Measure.eq_of_ae_eq hae continuous_const A.halfTrace.continuous
  obtain ⟨x,hx⟩ := hne
  exact hx (congrFun hall x).symm

/-- A determinant-one positive metric and a constant-trace representative of
the same class supply all three normalized inputs to the surface estimate. -/
theorem periods_of_representative {Z : Set (Components X)} {A H : Components X} {m : ℝ}
    (hI : baseComponents X ∈ Z) (hA : A ∈ Z) (hH : H ∈ Z)
    (hc : samePeriods μ Z A H) (htr : ∀ x, H.halfTrace x = m)
    (hpos : ∀ x, 0 < A.halfTrace x)
    (hdet : ∀ x, (A.halfTrace x)^2 - tripleSq (A.part x) = 1)
    (hne : ∃ p, A.halfTrace p ≠ 1)
    (hAH : Continuous (fun x => tripleDot (A.part x) (H.part x)))
    (hHH : Continuous (fun x => tripleSq (H.part x))) :
    1 < m ∧ ∃ q : C(X,ℝ),
      (∀ p, q p = Real.sqrt (tripleSq (H.part p) / (m^2-1))) ∧
      Nonempty (SurfacePeriods μ (m-1) (A.halfTrace-1) q) := by
  obtain ⟨hm,hh,hmix⟩ := from_intersection hI hA hH hc htr hdet hAH hHH
  have ht := (mean_trace_gt_one (μ := μ) A hpos hdet hne).trans_eq hm
  have hd : 0 < m-1 := sub_pos.mpr ht
  have he : (m-1)*(2+(m-1)) = m^2-1 := by ring
  have hpos' : 0 < m^2-1 := by rw [← he]; exact mul_pos hd (by linarith)
  let N := Real.sqrt (m^2-1)
  have hN : 0 < N := Real.sqrt_pos.mpr hpos'
  have hn : N^2 = m^2-1 := Real.sq_sqrt hpos'.le
  let q : C(X,ℝ) := ⟨fun p => Real.sqrt (tripleSq (H.part p)/(m^2-1)),
    (hHH.div_const _).sqrt⟩
  have hq (p : X) : (q p)^2 = tripleSq (H.part p)/(m^2-1) := by
    apply Real.sq_sqrt
    exact div_nonneg (by unfold tripleSq; positivity) hpos'.le
  refine ⟨ht,q,fun _ => rfl,⟨⟨hd,?_,fun _ => Real.sqrt_nonneg _,A.part,
    (fun p => divided (H.part p) N),?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro p
    change 0 < 1 + (A.halfTrace p - 1)
    linarith [hpos p]
  · intro p
    change (1 + (A.halfTrace p-1))^2 - tripleSq (A.part p) = 1
    rw [show 1 + (A.halfTrace p-1) = A.halfTrace p by ring,hdet]
  · intro p
    rw [hq,divided_sq,hn]
  · simp_rw [divided_pair]
    exact hAH.div_const _
  · change (∫ x, A.halfTrace x-1 ∂μ) = m-1
    rw [integral_sub (integrable_c A.halfTrace.continuous) (integrable_const 1),
      hm,integral_const,probReal_univ,one_smul]
  · simp_rw [hq]
    rw [integral_div,hh,div_self hpos'.ne']
  · simp_rw [divided_pair]
    rw [integral_div,hmix,he]
    change (m^2-1)/N = N
    rw [div_eq_iff hN.ne',← sq,hn]

end CYDistortion.Secant
