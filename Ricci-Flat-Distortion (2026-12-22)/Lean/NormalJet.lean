module
public import NormalDisk
public section
open Std Lean.Grind
namespace CYDistortion

/-- Value and first derivative of a coordinate along a real curve.
The product below is multiplication modulo the square of the increment. -/
structure RealJet (K : Type) where
  val : K
  slope : K

variable {K : Type} [CommRing K]
@[expose] def jetAdd (a b : RealJet K) : RealJet K :=
  ⟨a.val+b.val,a.slope+b.slope⟩
@[expose] def jetNeg (a : RealJet K) : RealJet K := ⟨-a.val,-a.slope⟩
@[expose] def jetMul (a b : RealJet K) : RealJet K :=
  ⟨a.val*b.val,a.slope*b.val+a.val*b.slope⟩

/-- Matrix action on jets, so the input section need not be constant. -/
@[expose] def jetAction (x y z w p q : RealJet K) : RealJet K × RealJet K :=
  (jetAdd (jetMul x p) (jetMul z q), jetAdd (jetMul y p) (jetMul w q))

/-- The two numerators of the disk chart in NormalDisk. -/
@[expose] def diskNumeratorJet (x y : RealJet K) : RealJet K × RealJet K :=
  (jetAdd (jetAdd ⟨1,0⟩ (jetNeg (jetMul y y))) (jetMul x x),
    jetMul ⟨2,0⟩ (jetMul x y))

/-- Value and derivative of the graph denominator. -/
@[expose] def diskDenominatorJet (x y : RealJet K) : RealJet K :=
  let u := jetAdd ⟨1,0⟩ y
  jetAdd (jetMul u u) (jetMul x x)

theorem graph_jet_values (x y : RealJet K) :
    (diskNumeratorJet x y).1.val = normalA x.val y.val ∧
    (diskNumeratorJet x y).2.val = normalB x.val y.val ∧
    (diskDenominatorJet x y).val = normalD x.val y.val := by
  dsimp only [diskNumeratorJet,diskDenominatorJet,jetAdd,jetNeg,jetMul,normalA,normalB,normalD]
  grind

section
variable {F : Type} [Field F]

/-- An actual quotient operation on first order data. -/
@[expose] def jetQuot (a b : RealJet F) : RealJet F :=
  ⟨a.val/b.val,(a.slope*b.val-a.val*b.slope)/(b.val*b.val)⟩

theorem jetQuot_spec (a b : RealJet F) (h : b.val ≠ 0) :
    jetMul (jetQuot a b) b = a := by
  have hb := Field.mul_inv_cancel h
  have hb₂ : b.val*b.val ≠ 0 := by grind
  have hd := Field.mul_inv_cancel hb₂
  cases a
  dsimp only [jetQuot,jetMul,Field.div_eq_mul_inv]
  congr 1 <;> grind

@[expose] def normalGraphJet (x y : RealJet F) : RealJet F × RealJet F :=
  let N := diskNumeratorJet x y
  let D := diskDenominatorJet x y
  (jetQuot N.1 D, jetQuot N.2 D)

/-- In normalized coordinates W' = (-y'+i x')/2. -/
theorem normalized_graph_slope (x y : RealJet F)
    (hx : x.val = 0) (hy : y.val = 1) (ht : (2:F) ≠ 0) :
    2*(normalGraphJet x y).1.slope = -y.slope ∧
    2*(normalGraphJet x y).2.slope = x.slope := by
  have hD : (diskDenominatorJet x y).val ≠ 0 := by
    dsimp only [diskDenominatorJet,jetAdd,jetMul]
    have he : (1+y.val)*(1+y.val)+x.val*x.val = 2*2 := by grind
    rw [he]
    intro h
    have hi := Field.mul_inv_cancel ht
    have hj := congrArg (fun b : F => b * (2:F)⁻¹) h
    change (2:F)*2*2⁻¹ = 0*2⁻¹ at hj
    rw [Semiring.mul_assoc,hi,Semiring.mul_one,Semiring.zero_mul] at hj
    exact ht hj
  have ha := congrArg RealJet.slope
    (jetQuot_spec (diskNumeratorJet x y).1 (diskDenominatorJet x y) hD)
  have hb := congrArg RealJet.slope
    (jetQuot_spec (diskNumeratorJet x y).2 (diskDenominatorJet x y) hD)
  have hz : (diskNumeratorJet x y).1.val = 0 ∧ (diskNumeratorJet x y).2.val = 0 := by
    dsimp only [diskNumeratorJet,jetMul,jetAdd,jetNeg]
    grind
  have h₁ : (normalGraphJet x y).1.val = 0 ∧ (normalGraphJet x y).2.val = 0 := by
    dsimp only [normalGraphJet,jetQuot,Field.div_eq_mul_inv]
    grind
  have h₂ : (diskDenominatorJet x y).val = 4 := by
    dsimp only [diskDenominatorJet,jetAdd,jetMul]
    grind
  have h₃ : (diskNumeratorJet x y).1.slope = -2*y.slope ∧
      (diskNumeratorJet x y).2.slope = 2*x.slope := by
    dsimp only [diskNumeratorJet,jetMul,jetAdd,jetNeg]
    grind
  change (normalGraphJet x y).1.slope * (diskDenominatorJet x y).val +
    (normalGraphJet x y).1.val * (diskDenominatorJet x y).slope = _ at ha
  change (normalGraphJet x y).2.slope * (diskDenominatorJet x y).val +
    (normalGraphJet x y).2.val * (diskDenominatorJet x y).slope = _ at hb
  rw [h₁.1,h₂,h₃.1] at ha
  rw [h₁.2,h₂,h₃.2] at hb
  have h₄ := Field.mul_inv_cancel ht
  have h₅ := congrArg (fun t : F => t * (2:F)⁻¹) ha
  have h₆ := congrArg (fun t : F => t * (2:F)⁻¹) hb
  grind

/-- Only the first column of J at the centre is specified. J²(e₁)=-e₁
as a first order identity and W'=0 force BOTH columns to have zero
derivative. No transverse invariance is assumed. -/
theorem normal_matrix_stationary (x y z w : RealJet F)
    (hx : x.val = 0) (hy : y.val = 1) (ht : (2:F) ≠ 0)
    (hj : jetAction x y z w x y = (⟨-1,0⟩,⟨0,0⟩))
    (ha : (normalGraphJet x y).1.slope = 0)
    (hb : (normalGraphJet x y).2.slope = 0) :
    z.val = -1 ∧ w.val = 0 ∧ x.slope = 0 ∧ y.slope = 0 ∧ z.slope = 0 ∧ w.slope = 0 := by
  have h := normalized_graph_slope x y hx hy ht
  dsimp only [jetAction,jetAdd,jetMul] at hj
  grind

/-- The coordinate projection of [X,JZ] - J[X,Z] vanishes in a product
chart. p,q are the input components along a curve tangent to X. -/
theorem normal_jet_intertwines (x y z w p q : RealJet F)
    (hx : x.val = 0) (hy : y.val = 1) (ht : (2:F) ≠ 0)
    (hj : jetAction x y z w x y = (⟨-1,0⟩,⟨0,0⟩))
    (ha : (normalGraphJet x y).1.slope = 0)
    (hb : (normalGraphJet x y).2.slope = 0) :
    (jetAction x y z w p q).1.slope = -q.slope ∧
    (jetAction x y z w p q).2.slope = p.slope := by
  have h := normal_matrix_stationary x y z w hx hy ht hj ha hb
  dsimp only [jetAction,jetAdd,jetMul]
  grind

end
end CYDistortion

