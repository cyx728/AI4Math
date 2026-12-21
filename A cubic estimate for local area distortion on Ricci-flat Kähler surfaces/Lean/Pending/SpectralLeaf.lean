module
public import Pending.LeafConnection
import all ParallelForms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public section
open Bundle Filter
open scoped Manifold Bundle Topology
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 130000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [FiniteDimensional ℝ E] [CompleteSpace E]
local notation "TM" => TangentSpace I (M := M)

/-- Closed real two-form, evaluated on differentiable vector fields. -/
structure CartanForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] where
  value : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  skew : ∀ x v w, value x v w = -value x w v
  smooth : ∀ (Y Z : (q : M) → TangentSpace I q) (x : M),
    MDiffAt (T% Y) x → MDiffAt (T% Z) x → MDiffAt (fun p => value p (Y p) (Z p)) x
  closed : ∀ (X Y Z : (q : M) → TangentSpace I q) (x : M),
    MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    cartanThree (I := I) (fun p v w => value p v w) X Y Z x = 0

theorem cartan_form_mix (A B : CartanForm I M) (a b : ℝ)
    (X Y Z : (q : M) → TM q) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    cartanThree (I := I) (fun p v w => a * A.value p v w + b * B.value p v w) X Y Z x = 0 := by
  have mix (f g : M → ℝ) (hf : MDiffAt f x) (hg : MDiffAt g x) (v : TM x) :
      (d% (fun p => a*f p+b*g p) x) v = a*(d% f x) v + b*(d% g x) v := by
    have ha : MDiffAt (fun _ : M => a) x := mdifferentiableAt_const
    have hb : MDiffAt (fun _ : M => b) x := mdifferentiableAt_const
    have haf : MDiffAt (fun p => a * f p) x := ha.mul hf
    have hbg : MDiffAt (fun p => b * g p) x := hb.mul hg
    rw [mvfderiv_fun_add haf hbg, mvfderiv_fun_mul ha hf, mvfderiv_fun_mul hb hg]
    simp [mvfderiv_const]
  have ha := A.closed X Y Z x hX hY hZ
  have hb := B.closed X Y Z x hX hY hZ
  unfold cartanThree at ha hb ⊢
  rw [mix _ _ (A.smooth Y Z x hY hZ) (B.smooth Y Z x hY hZ),
    mix _ _ (A.smooth Z X x hZ hX) (B.smooth Z X x hZ hX),
    mix _ _ (A.smooth X Y x hX hY) (B.smooth X Y x hX hY)]
  linear_combination a * ha + b * hb

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
  {K L : (p : M) → Submodule ℝ (TangentSpace I p)}
  {J T : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}

@[expose] noncomputable def spectralBlock (ω η : CartanForm I M) (r u : ℝ) (p : M)
    (v w : TM p) : ℝ := (r-u)⁻¹ * η.value p v w + (-(r-u)⁻¹ * u) * ω.value p v w

/-- Extract the closed form of one eigenspace from the two input forms.
In particular there is no assumption that either projected form is closed. -/
theorem spectral_block_data (ω η : CartanForm I M) {r u : ℝ} (hru : r ≠ u)
    (hsq : ∀ p v, J p (J p v) = -v)
    (hreg : ∀ (X : (q : M) → TM q) (x : M), MDiffAt (T% X) x →
      MDiffAt (T% (fun p => J p (X p))) x)
    (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (heta : ∀ p v w, η.value p v (J p w) = inner ℝ (T p v) w)
    (hsym : ∀ p v w, inner ℝ (T p v) w = inner ℝ v (T p w))
    (hk : ∀ p v, v ∈ K p → T p v = r • v)
    (hl : ∀ p v, v ∈ L p → T p v = u • v) :
    LeafData (I := I) K L J (spectralBlock ω η r u) := by
  have hs (x : ℝ) : (r-u)⁻¹ * (r*x) + (-(r-u)⁻¹ * u) * x = x := by
    have h : (r-u)⁻¹ * (r-u) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hru)
    linear_combination x*h
  constructor
  · intro p v w
    unfold spectralBlock
    rw [ω.skew p v w,η.skew p v w]
    ring
  · intro p v w z
    simp only [spectralBlock,map_add,ContinuousLinearMap.add_apply]
    ring
  · intro p v w
    simp only [spectralBlock,map_neg,ContinuousLinearMap.neg_apply]
    ring
  · intro p v hv w
    have h (q : TM p) : spectralBlock ω η r u p v (J p q) = 0 := by
      unfold spectralBlock
      rw [homega,heta,hl p v hv,real_inner_smul_left]
      ring
    simpa only [map_neg,hsq,neg_neg] using h (-(J p w))
  · intro p v hv w
    unfold spectralBlock
    rw [homega,heta,hk p v hv,real_inner_smul_left]
    exact hs _
  · intro p w hw v
    unfold spectralBlock
    rw [homega,heta,hsym,hk p w hw,real_inner_smul_right]
    exact hs _
  · exact hreg
  · exact cartan_form_mix η ω _ _

/-- Parallelism from a closed self-adjoint two-eigenvalue deformation
in complex dimension two with the indicated adapted analytic atlases. -/
theorem parallel_of_spectral_forms [CompactSpace M]
    (D : CovariantDerivative I E (TangentSpace I (M := M))) (hT : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := I) (F := E) (V := (TangentSpace I (M := M))) (by exact D))
    [∀ p, (K p).HasOrthogonalProjection]
    (hK : DifferentiableProjector (I := I) (F := E) K)
    (ω η : CartanForm I M) {r u : ℝ} (hru : r ≠ u)
    (hsq : ∀ p v, J p (J p v) = -v)
    (hreg : ∀ (X : (q : M) → TM q) (x : M), MDiffAt (T% X) x →
      MDiffAt (T% (fun p => J p (X p))) x)
    (homega : ∀ p v w, ω.value p v (J p w) = inner ℝ v w)
    (heta : ∀ p v w, η.value p v (J p w) = inner ℝ (T p v) w)
    (hsym : ∀ p v w, inner ℝ (T p v) w = inner ℝ v (T p w))
    (hk : ∀ p v, v ∈ K p → T p v = r • v)
    (hl : ∀ p v, v ∈ (K p)ᗮ → T p v = u • v)
    (atlasL : LeafDiskAtlas (I := I) (fun p => (K p)ᗮ) J)
    (atlasK : LeafDiskAtlas (I := I) K J) : PreservesSubbundle D K :=
  parallel_of_leaf_atlases D hT hg hK
    (spectral_block_data ω η hru hsq hreg homega heta hsym hk hl)
    (spectral_block_data ω η hru.symm hsq hreg homega heta hsym hl hk)
    hsq atlasL atlasK

end CYDistortion
