module
public import LeafRigidity
public import Pending.LeafAtlasBridge
public import TangentDeformation
import all TangentDeformation
import all ParallelForms
import Mathlib.Tactic.Linarith

public section
open Bundle NormedSpace Filter
open scoped Manifold Bundle Topology
namespace CYDistortion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [FiniteDimensional ℝ E] [CompleteSpace E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]




/-- Algebraic compatibility, regularity and Cartan closedness only.
No transverse bracket or derivative condition occurs here. -/
structure LeafData (K L : (p : M) → Submodule ℝ ((TangentSpace I (M := M)) p))
    (J : (p : M) → (TangentSpace I (M := M)) p →L[ℝ] (TangentSpace I (M := M)) p)
    (form : (p : M) → (TangentSpace I (M := M)) p → (TangentSpace I (M := M)) p → ℝ) : Prop where
  skew : ∀ p v w, form p v w = -form p w v
  add : ∀ p v w z, form p (v+w) z = form p v z + form p w z
  neg : ∀ p v z, form p (-v) z = -form p v z
  null : ∀ p v, v ∈ L p → ∀ w, form p v w = 0
  pairL : ∀ p v, v ∈ K p → ∀ w, form p v (J p w) = inner ℝ v w
  pairR : ∀ p w, w ∈ K p → ∀ v, form p v (J p w) = inner ℝ v w
  regular : ∀ (X : ((p : M) → (TangentSpace I (M := M)) p)) (x : M), MDiffAt (T% X) x →
    MDiffAt (T% (fun y => J y (X y))) x
  closed : ∀ (X Y Z : ((p : M) → (TangentSpace I (M := M)) p)) (x : M), MDiffAt (T% X) x → MDiffAt (T% Y) x →
    MDiffAt (T% Z) x → cartanThree (I := I) form X Y Z x = 0

variable [CompactSpace M]
variable (D : CovariantDerivative I E (TangentSpace I (M := M))) (hT : D.torsion = 0)
    (hg : CovariantDerivative.IsMetricCompatible (I := I) (F := E) (V := (TangentSpace I (M := M))) (by exact D))
    {K L : (p : M) → Submodule ℝ ((TangentSpace I (M := M)) p)}
    {J : (p : M) → (TangentSpace I (M := M)) p →L[ℝ] (TangentSpace I (M := M)) p}
    {α β : (p : M) → (TangentSpace I (M := M)) p → (TangentSpace I (M := M)) p → ℝ}

include hT hg in
/-- A direct connection calculation. Involutivity comes from the other
closed form. The Cartan identity and the derived bracket identity
kill the symmetric part of the second fundamental form. -/
theorem leaf_geodesic_pairing
    (a : LeafData (I := I) K L J α) (b : LeafData (I := I) L K J β)
    (atlas : LeafDiskAtlas (I := I) L J)
    (hsq : ∀ p v, J p (J p v) = -v)
    (hl : ∀ p v, v ∈ L p → J p v ∈ L p)
    (ho : ∀ p v, v ∈ K p → ∀ w, w ∈ L p → inner ℝ v w = 0)
    (X Y Z : ((p : M) → (TangentSpace I (M := M)) p)) (x : M) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) (hx : ∀ p, X p ∈ L p)
    (hy : ∀ p, Y p ∈ K p) (hz : ∀ p, Z p ∈ K p) :
    inner ℝ (D Y x (Z x)) (X x) = 0 := by
  have hi := kernel_bracket_test (I := I) β b.skew Y Z (fun p => J p (X p)) x
    (b.closed _ _ _ _ hY hZ (b.regular X x hX))
    (Eventually.of_forall fun p => b.null p _ (hy p))
    (Eventually.of_forall fun p => b.null p _ (hz p))
  rw [b.pairR x _ (hx x), ← D.torsion_eq_zero_iff.mp hT hY hZ, inner_sub_left] at hi
  let U : ((p : M) → (TangentSpace I (M := M)) p) := fun p => J p (Z p)
  have he := a.closed X Y U x hX hY (a.regular Z x hZ)
  have h₁ : (fun p => α p (Y p) (U p)) = fun p => inner ℝ (Y p) (Z p) :=
    funext fun p => a.pairL p _ (hy p) _
  have h₂ (p) (v : (TangentSpace I (M := M)) p) : α p v (X p) = 0 := by rw [a.skew, a.null p _ (hx p),neg_zero]
  have h₃ : (fun p => α p (U p) (X p)) = fun _ => 0 := funext fun p => h₂ p _
  have h₄ : (fun p => α p (X p) (Y p)) = fun _ => 0 :=
    funext fun p => a.null p _ (hx p) _
  have h₅ : α x (VectorField.mlieBracket I U X x) (Y x) =
      inner ℝ (Y x) (VectorField.mlieBracket I X Z x) := by
    have hbot := compact_plaque_bracket atlas hsq hl X Z x hX hZ (a.regular Z x hZ) hx
    have hzero := a.null x _ hbot (Y x)
    have hneg : VectorField.mlieBracket I U X x = -VectorField.mlieBracket I X U x := by
      have hu := a.regular Z x hZ
      change MDiffAt (T% U) x at hu
      rw [← D.torsion_eq_zero_iff.mp hT hu hX,← D.torsion_eq_zero_iff.mp hT hX hu,neg_sub]
    have htest : α x (VectorField.mlieBracket I X U x) (Y x) =
        α x (J x (VectorField.mlieBracket I X Z x)) (Y x) := by
      change α x (VectorField.mlieBracket I X U x -
        J x (VectorField.mlieBracket I X Z x)) (Y x) = 0 at hzero
      rw [sub_eq_add_neg,a.add,a.neg,← sub_eq_add_neg] at hzero
      exact sub_eq_zero.mp hzero
    rw [hneg,a.neg,htest,a.skew,a.pairL x _ (hy x),neg_neg]
  unfold cartanThree at he
  rw [h₁,h₃,h₄,mvfderiv_const,h₂,h₅,a.pairR x _ (hz x),
    ← D.torsion_eq_zero_iff.mp hT hX hY, ← D.torsion_eq_zero_iff.mp hT hX hZ,
    inner_sub_left,inner_sub_right] at he
  have hxy : (fun p => inner ℝ (Y p) (X p)) = fun _ => 0 :=
    funext fun p => ho p _ (hy p) _ (hx p)
  have hxz : (fun p => inner ℝ (Z p) (X p)) = fun _ => 0 :=
    funext fun p => ho p _ (hz p) _ (hx p)
  have h₆ := hg.mvfderiv_inner_eq Z hY hX
  have h₇ := hg.mvfderiv_inner_eq Y hZ hX
  have h₈ := hg.mvfderiv_inner_eq X hY hZ
  rw [hxy,mvfderiv_const,zero_apply] at h₆
  rw [hxz,mvfderiv_const,zero_apply] at h₇
  rw [h₈,zero_apply,zero_apply] at he
  dsimp only at h₆ h₇ he
  rw [real_inner_comm (D X x (Y x)) (Z x)] at h₇
  linarith only [hi,he,h₆,h₇]

include hT hg in
/-- The two foliations now give parallelism in every direction. Normal
directions are handled by differentiating the orthogonality relation.
This is the same subbundle predicate used by the forward construction. -/
theorem parallel_of_leaf_atlases
    [∀ p, (K p).HasOrthogonalProjection]
    (hK : DifferentiableProjector (I := I) (F := E) K)
    (a : LeafData (I := I) K (fun p => (K p)ᗮ) J α)
    (b : LeafData (I := I) (fun p => (K p)ᗮ) K J β)
    (hsq : ∀ p v, J p (J p v) = -v)
    (atlasL : LeafDiskAtlas (I := I) (fun p => (K p)ᗮ) J)
    (atlasK : LeafDiskAtlas (I := I) K J) : PreservesSubbundle D K := by
  intro Y x ξ hY hy
  let proj := fun (V : (p : M) → TangentSpace I p) p => (K p).starProjection (V p)
  have hproj (V : (p : M) → TangentSpace I p) (hV : MDiffAt (T% V) x) :
      MDiffAt (T% (proj V)) x := (hK x).clm_bundle_apply hV
  let Z := FiberBundle.extend E ξ
  have hZ : MDiffAt (T% Z) x := FiberBundle.mdifferentiableAt_extend I E ξ
  have hU := hproj Z hZ
  have hV := mdifferentiableAt_sub_section hZ hU
  have ho (p : M) (v : TangentSpace I p) (hv : v ∈ K p) (w : TangentSpace I p)
      (hw : w ∈ (K p)ᗮ) : inner ℝ v w = 0 := ((K p).mem_orthogonal _).mp hw _ hv
  have ho' (p : M) (w : TangentSpace I p) (hw : w ∈ (K p)ᗮ) (v : TangentSpace I p)
      (hv : v ∈ K p) : inner ℝ w v = 0 := (real_inner_comm v w).trans (ho p v hv w hw)
  rw [← (K x).orthogonal_orthogonal]
  apply ((K x)ᗮ.mem_orthogonal _).mpr
  intro w hw
  let W := FiberBundle.extend E w
  let X := W - proj W
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_sub_section hW (hproj W hW)
  have hx (p) : X p ∈ (K p)ᗮ := (K p).sub_starProjection_mem_orthogonal _
  have he : X x = w := by
    change W x - (K x).starProjection (W x) = w
    simp [W, (K x).starProjection_apply_eq_zero_iff.mpr hw]
  have hJL (p : M) v (hv : v ∈ (K p)ᗮ) : J p v ∈ (K p)ᗮ := by
    apply ((K p).mem_orthogonal _).mpr
    intro u hu
    rw [← a.pairL p u hu, hsq, a.skew, a.null p _ ((K p)ᗮ.neg_mem hv),neg_zero]
  have hJK (p : M) v (hv : v ∈ K p) : J p v ∈ K p := by
    rw [← (K p).orthogonal_orthogonal]
    apply ((K p)ᗮ.mem_orthogonal _).mpr
    intro u hu
    rw [← b.pairL p u hu, hsq, b.skew, b.null p _ ((K p).neg_mem hv),neg_zero]
  have hp := leaf_geodesic_pairing D hT hg a b atlasL hsq hJL ho X Y (proj Z) x hX hY hU hx hy
    (fun p => (K p).starProjection_apply_mem _)
  have hq := leaf_geodesic_pairing D hT hg b a atlasK hsq hJK ho' Y X (Z-proj Z) x hY hX hV hy hx
    (fun p => (K p).sub_starProjection_mem_orthogonal _)
  have hz : (fun p => inner ℝ (X p) (Y p)) = fun _ => 0 :=
    funext fun p => ho' p _ (hx p) _ (hy p)
  have hdiff := hg.mvfderiv_inner_eq (Z-proj Z) hX hY
  rw [hz, mvfderiv_const, zero_apply] at hdiff
  dsimp only at hdiff
  rw [hq, zero_add] at hdiff
  have hsum : proj Z x + (Z - proj Z) x = ξ := by
    change proj Z x + (Z x - proj Z x) = ξ
    rw [add_sub_cancel, show Z x = ξ from FiberBundle.extend_apply_self E ξ]
  rw [← he, ← hsum, map_add, inner_add_right, ← hdiff, add_zero, real_inner_comm]
  exact hp

end CYDistortion
