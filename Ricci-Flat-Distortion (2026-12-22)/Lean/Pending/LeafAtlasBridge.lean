module
public import Pending.VolumePlaque
public import Pending.VolumeMaximum
public import Pending.PlaqueAnalytic
import Mathlib.Tactic.Ring

/-! Draft. Charts are indexed by a compact family of frames. A
holomorphic volume form is used globally, as on a K3 surface. -/

public section
open Filter VectorField
open scoped Topology Manifold ComplexConjugate
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
local notation "C2" => (ℂ × ℂ)
local notation "Ic" => 𝓘(ℝ,C2)
local notation "TM" => TangentSpace I (M := M)

@[expose] noncomputable def plaqueD (I : ModelWithCorners ℝ E H)
    (φ : C2 → M) (z : ℂ) : C2 →L[ℝ] TangentSpace I (φ (z,0)) :=
  mfderiv Ic I φ (z,0)

@[expose] noncomputable def volumeColumn
    (Ω : (p : M) → TM p →L[ℝ] TM p →L[ℝ] ℂ)
    (φ : C2 → M) (x z : ℂ) : ℂ :=
  normalContraction (Ω (φ (z,0))) (plaqueD I φ z) x

/-- The differential of an ordinary change of product coordinates.
The two HEq statements compare actual vectors in fibres over equal points.
The first component of the second vector can have an arbitrary shear. -/
def plaqueTransition (I : ModelWithCorners ℝ E H) (φ ψ : C2 → M)
    (z : ℂ) (τ : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, φ (w,0) = ψ (τ w,0) ∧
    HEq (plaqueD I φ w (1,0)) (plaqueD I ψ (τ w) (deriv τ w,0)) ∧
    ∀ x : ℂ, ∃ r : ℂ, HEq (plaqueD I φ w (0,x))
      (plaqueD I ψ (τ w) (r,a*x+b*conj x))

/-- Input at the level of first derivatives of charts and volume columns.
No graph derivative, density, graph overlap, or bracket is among the fields. -/
structure VolumeBoxes (L : (p : M) → Submodule ℝ (TM p))
    (J : (p : M) → TM p →L[ℝ] TM p) (B : Type u) [TopologicalSpace B] where
  chart : B → C2 → M
  cover : ∀ p : M, ∃ i, chart i 0 = p
  adapted : ∀ i, PlaqueChart L J (chart i)
  Ω : (p : M) → TM p →L[ℝ] TM p →L[ℝ] ℂ
  alt : ∀ p x, Ω p x x = 0
  complexLeft : ∀ p x y, Ω p (J p x) y = Complex.I * Ω p x y
  complexRight : ∀ p x y, Ω p x (J p y) = Complex.I * Ω p x y
  nondegenerate : ∀ p v w, (∀ x, Ω p v x = Ω p w x) → v = w
  nonzero : ∀ i, volumeColumn Ω (chart i) 1 0 ≠ 0
  volumeCoordinates : ∀ i, ∃ f g : C2 → ℂ,
    ContDiffAt ℝ 2 f 0 ∧ ContDiffAt ℝ 2 g 0 ∧ LeafCR f ∧ LeafCR g ∧
    ∀ᶠ y in 𝓝 (0:C2), ∀ v w : C2,
      Ω (chart i y) (mfderiv Ic I (chart i) y v) (mfderiv Ic I (chart i) y w) =
        fderiv ℝ f y v * fderiv ℝ g y w - fderiv ℝ g y v * fderiv ℝ f y w
  continuousColumn : ∀ x, Continuous (fun i => volumeColumn Ω (chart i) x 0)
  continuousJet : ∀ x, Continuous (fun i => deriv (volumeColumn Ω (chart i) x) 0)
  transition : ∀ i, ∀ᶠ z in 𝓝 (0:ℂ), ∃ (j : B) (τ : ℂ → ℂ) (a b : ℂ),
    DifferentiableAt ℂ τ z ∧ τ z = 0 ∧ ‖a‖^2 - ‖b‖^2 = 1 ∧
      plaqueTransition I (chart i) (chart j) z τ a b

def LeafDiskAtlas (L : (p : M) → Submodule ℝ (TM p))
    (J : (p : M) → TM p →L[ℝ] TM p) : Prop :=
  ∃ (B : Type u) (top : TopologicalSpace B),
    letI := top
    CompactSpace B ∧ Nonempty (VolumeBoxes L J B)

variable {L : (p : M) → Submodule ℝ (TangentSpace I p)}
  {J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
  {B : Type u} [TopologicalSpace B]

theorem VolumeBoxes.complexLeaf (A : VolumeBoxes L J B) (i : B) :
    ∀ᶠ w in 𝓝 (0:ℂ), plaqueD I (A.chart i) w (Complex.I,0) =
      J (A.chart i (w,0)) (plaqueD I (A.chart i) w (1,0)) := by
  obtain ⟨f,g,_,_,hcf,hcg,hform⟩ := A.volumeCoordinates i
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 (0:C2)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  unfold LeafCR at hcf hcg
  filter_upwards [ht.eventually hform,ht.eventually hcf,ht.eventually hcg,
      ht.eventually (A.adapted i).invertible] with z hz hf hg hi
  apply A.nondegenerate
  intro v
  let D := plaqueD I (A.chart i) z
  have hv : v = D (D.inverse v) :=
    (show D.IsInvertible from hi).inverse_apply_eq.mp rfl
  generalize hq : D.inverse v = q at hv
  rw [hv,A.complexLeft]
  change A.Ω _ (mfderiv Ic I (A.chart i) (z,0) (Complex.I,0))
      (mfderiv Ic I (A.chart i) (z,0) q) =
    Complex.I * A.Ω _ (mfderiv Ic I (A.chart i) (z,0) (1,0))
      (mfderiv Ic I (A.chart i) (z,0) q)
  rw [hz,hz,hf,hg]
  ring

theorem volume_column_analytic (A : VolumeBoxes L J B) (i : B) (x : ℂ) :
    AnalyticAt ℂ (volumeColumn A.Ω (A.chart i) x) 0 := by
  obtain ⟨f,g,hf,hg,hcf,hcg,hform⟩ := A.volumeCoordinates i
  have ht : Tendsto (fun z : ℂ => (z,(0:ℂ))) (𝓝 0) (𝓝 (0:C2)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply (analytic_volume_minor hf hg hcf hcg x).congr
  filter_upwards [ht.eventually hform] with z hz
  exact (hz (1,0) (0,x)).symm

theorem volume_same_point (Ω : (p : M) → TM p →L[ℝ] TM p →L[ℝ] ℂ)
    {p q : M} (hp : p = q) {v w : TM p} {v' w' : TM q}
    (hv : HEq v v') (hw : HEq w w') : Ω p v w = Ω q v' w' := by
  subst q
  rw [eq_of_heq hv,eq_of_heq hw]

/-- At a normalized centre the columns are R and iR. -/
theorem volume_center_columns (A : VolumeBoxes L J B) (i : B) :
    volumeColumn A.Ω (A.chart i) Complex.I 0 =
      Complex.I * volumeColumn A.Ω (A.chart i) 1 0 := by
  let D := plaqueD I (A.chart i) 0
  let q := A.chart i ((0:ℂ),0)
  let v := J q (D (0,1))
  have hi : D.IsInvertible := (A.adapted i).invertible.self_of_nhds
  have h₂ : (D.inverse v).2 = Complex.I := (A.adapted i).normalized
  have hv : D ((D.inverse v).1,Complex.I) = v := by
    rw [← h₂]
    exact (hi.inverse_apply_eq.mp (show D.inverse v = D.inverse v from rfl)).symm
  have h := volume_horizontal (A.Ω q) (J q) D (A.alt q) (A.complexLeft q)
    (A.complexRight q) (A.complexLeaf i).self_of_nhds 1 (D.inverse v).1 Complex.I
  rw [hv,one_mul] at h
  exact h.symm.trans (A.complexRight q _ _)

theorem compact_plaque_stationary [CompactSpace B] (A : VolumeBoxes L J B) (i : B) :
    AnalyticAt ℂ (plaqueGraph J (A.chart i)) 0 ∧
    deriv (plaqueGraph J (A.chart i)) 0 = 0 := by
  let R := fun j x => volumeColumn A.Ω (A.chart j) x
  let U := fun j z => volPlus (R j 1 z) (R j Complex.I z)
  let S := fun j z => volMinus (R j 1 z) (R j Complex.I z)
  let W := fun j => plaqueGraph J (A.chart j)
  have ha (j x) : AnalyticAt ℂ (R j x) 0 := volume_column_analytic A j x
  have hc : AnalyticAt ℂ (fun _ : ℂ => Complex.I) 0 := analyticAt_const
  have hU (j) : AnalyticAt ℂ (U j) 0 :=
    ((ha j 1).sub (hc.mul (ha j Complex.I))).div_const
  have hS (j) : AnalyticAt ℂ (S j) 0 :=
    ((ha j 1).add (hc.mul (ha j Complex.I))).neg.div_const
  have hu₀ (j) : U j 0 = R j 1 0 := by
    change volPlus (R j 1 0) (R j Complex.I 0) = _
    have hj : R j Complex.I 0 = Complex.I * R j 1 0 := volume_center_columns A j
    rw [hj,volPlus,← mul_assoc,Complex.I_mul_I,neg_one_mul]
    ring
  have hn (j) : U j 0 ≠ 0 := by rw [hu₀]; exact A.nonzero j
  have he (j) : W j =ᶠ[𝓝 0] fun z => S j z / U j z := by
    have ht : Tendsto (fun t : ℂ => (t,(0:ℂ))) (𝓝 0) (𝓝 (0:C2)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [A.complexLeaf j,ht.eventually (A.adapted j).invertible,
      (A.adapted j).positive,(hU j).continuousAt.eventually_ne (hn j)] with z hz hi hp hnz
    exact volume_graph_eq (A.Ω _) (J _) (plaqueD I (A.chart j) z)
      (A.alt _) (A.complexLeft _) (A.complexRight _) hz hi hp hnz
  have hcu : Continuous (fun j => U j 0) := by
    rw [show (fun j => U j 0) = (fun j => R j 1 0) from funext hu₀]
    exact A.continuousColumn 1
  have hcs : Continuous (fun j => deriv (S j) 0) := by
    have hd (j) : deriv (S j) 0 = volMinus (deriv (R j 1) 0) (deriv (R j Complex.I) 0) :=
      (((ha j 1).differentiableAt.hasDerivAt.add
        ((ha j Complex.I).differentiableAt.hasDerivAt.const_mul Complex.I)).neg.div_const 2).deriv
    rw [show (fun j => deriv (S j) 0) = _ from funext hd]
    have constI : Continuous (fun _ : B => Complex.I) := continuous_const
    exact ((A.continuousJet 1).add (constI.mul (A.continuousJet Complex.I))).neg.div_const 2
  refine volume_family_stationary W U S hU hS hn
    (fun j => plaqueGraph_center (A.adapted j)) he hcu hcs ?_ i
  intro j
  filter_upwards [A.transition j] with z hz
  obtain ⟨k,τ,a,b,hτ,hτ₀,harea,hch⟩ := hz
  refine ⟨k,τ,a,b,hτ,hτ₀,harea,?_⟩
  have ht : Tendsto τ (𝓝 z) (𝓝 0) := by
    simpa only [hτ₀] using hτ.continuousAt.tendsto
  filter_upwards [hch,ht.eventually (A.complexLeaf k)] with w hw hcplx
  intro x
  obtain ⟨r,hr⟩ := hw.2.2 x
  have hvol := volume_same_point A.Ω hw.1 hw.2.1 hr
  have hnew := volume_horizontal (A.Ω _) (J _) (plaqueD I (A.chart k) (τ w))
    (A.alt _) (A.complexLeft _) (A.complexRight _) hcplx (deriv τ w) r (a*x+b*conj x)
  let g := fun l t => normalContraction (A.Ω (A.chart l (t,0))) (plaqueD I (A.chart l) t)
  have hsplit (l t y) : g l t y = U l t*y - S l t*conj y :=
    split_normal_covector (g l t) y
  rw [← hsplit,← hsplit]
  exact hvol.trans hnew

/-- The distribution is tested on arbitrary differentiable sections of TM. -/
theorem compact_plaque_bracket (A : LeafDiskAtlas L J)
    (hsq : ∀ p v, J p (J p v) = -v)
    (hL : ∀ p v, v ∈ L p → J p v ∈ L p)
    (X Z : (p : M) → TM p) (x : M) (hX : MDiffAt (T% X) x)
    (hZ : MDiffAt (T% Z) x) (hU : MDiffAt (T% (fun p => J p (Z p))) x)
    (hx : ∀ p, X p ∈ L p) :
    mlieBracket I X (fun p => J p (Z p)) x -
      J x (mlieBracket I X Z x) ∈ L x := by
  obtain ⟨B',top,cert⟩ := A
  letI : TopologicalSpace B' := top
  obtain ⟨compact,⟨boxes⟩⟩ : CompactSpace B' ∧ Nonempty (VolumeBoxes L J B') := cert
  letI : CompactSpace B' := compact
  obtain ⟨i,hi⟩ := boxes.cover x
  obtain ⟨ha,hd⟩ := compact_plaque_stationary boxes i
  have h := plaque_bracket (boxes.adapted i) hsq hL ha.differentiableAt hd X Z
  rw [hi] at h
  exact h hX hZ hU hx

end CYDistortion
