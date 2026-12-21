module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Tactic.Abel

public section

open Bundle NormedSpace
open scoped Manifold ContDiff Bundle

namespace CYDistortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "TM" => TangentSpace I (M := M)

/-- Cartan's formula for the exterior derivative of a two-form on three vector fields.
The derivative and Lie bracket are mathlib's manifold operations. -/
noncomputable def cartanThree
    (form : (x : M) → TM x → TM x → ℝ) (X Y Z : ((y : M) → TM y)) (x : M) : ℝ :=
  (d% (fun p => form p (Y p) (Z p)) x) (X x) +
  (d% (fun p => form p (Z p) (X p)) x) (Y x) +
  (d% (fun p => form p (X p) (Y p)) x) (Z x) -
  form x (VectorField.mlieBracket I X Y x) (Z x) -
  form x (VectorField.mlieBracket I Y Z x) (X x) -
  form x (VectorField.mlieBracket I Z X x) (Y x)

/-- A parallel alternating two-tensor for a torsion-free connection is closed.
Parallelism here is precisely the covariant product rule, evaluated on vector fields. -/
theorem cartanThree_zero_of_parallel
    (D : CovariantDerivative I E TM) (hT : D.torsion = 0)
    (form : (x : M) → TM x →L[ℝ] TM x →L[ℝ] ℝ)
    (hskew : ∀ x v w, form x v w = -form x w v)
    (hpar : ∀ (Y Z : ((y : M) → TM y)) (x : M), MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      ∀ v : TM x, (d% (fun p => form p (Y p) (Z p)) x) v =
        form x (D Y x v) (Z x) + form x (Y x) (D Z x v))
    (X Y Z : ((y : M) → TM y)) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    cartanThree (I := I) (fun p v w => form p v w) X Y Z x = 0 := by
  unfold cartanThree
  rw [hpar Y Z x hY hZ, hpar Z X x hZ hX, hpar X Y x hX hY,
    ← D.torsion_eq_zero_iff.mp hT hX hY, ← D.torsion_eq_zero_iff.mp hT hY hZ,
    ← D.torsion_eq_zero_iff.mp hT hZ hX]
  simp only [map_sub, sub_apply]
  rw [hskew x (Y x) (D Z x (X x)), hskew x (Z x) (D X x (Y x)),
    hskew x (X x) (D Y x (Z x))]
  abel

end CYDistortion
