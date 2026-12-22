module
public section
open Std Lean.Grind
namespace CYDistortion

/-- Complex scalars written in real coordinates over a commutative ring. -/
structure PairScalar (K : Type) where
  re : K
  im : K

structure PairMatrix (K : Type) where
  a : PairScalar K
  b : PairScalar K
  c : PairScalar K
  d : PairScalar K

variable {K : Type} [CommRing K]

@[expose] def pairMul (x y : PairScalar K) : PairScalar K :=
  ⟨x.re*y.re-x.im*y.im, x.im*y.re+x.re*y.im⟩

@[expose] def pairAdd (x y : PairScalar K) : PairScalar K :=
  ⟨x.re+y.re, x.im+y.im⟩

@[expose] def pairMatMul (M N : PairMatrix K) : PairMatrix K :=
  ⟨pairAdd (pairMul M.a N.a) (pairMul M.b N.c),
   pairAdd (pairMul M.a N.b) (pairMul M.b N.d),
   pairAdd (pairMul M.c N.a) (pairMul M.d N.c),
   pairAdd (pairMul M.c N.b) (pairMul M.d N.d)⟩

/-- aI plus the traceless Hermitian matrix with coordinates x,y,z. -/
@[expose] def pauli (a x y z : K) : PairMatrix K :=
  ⟨⟨a+x,0⟩,⟨y,z⟩,⟨y,-z⟩,⟨a-x,0⟩⟩

/-- Real coordinates of the product R σ(v) R, including its scalar part.
This identity does not require det R = 1. -/
theorem pauli_sandwich (a x y z c d e : K) :
    let R := pauli a x y z
    let t := x*c+y*d+z*e
    let D := a^2-(x^2+y^2+z^2)
    pairMatMul (pairMatMul R (pauli 0 c d e)) R =
      pauli (2*a*t) (D*c+2*t*x) (D*d+2*t*y) (D*e+2*t*z) := by
  dsimp only [pauli,pairMatMul,pairAdd,pairMul]
  congr 2 <;> grind

/-- An actual change of frame. The traceless correction is rank one. -/
theorem pauli_transport (a x y z c d e : K)
    (h : a^2-(x^2+y^2+z^2) = 1) :
    let R := pauli a x y z
    let t := x*c+y*d+z*e
    pairMatMul (pairMatMul R (pauli 0 c d e)) R =
      pauli (2*a*t) (c+2*t*x) (d+2*t*y) (e+2*t*z) := by
  dsimp only
  rw [pauli_sandwich, h]
  grind

/-- The matrix entries used in the trace excess are computed by multiplication. -/
theorem pauli_trace (a x y z : K) (h : a^2-(x^2+y^2+z^2) = 1) :
    let R := pauli a x y z
    let G := pairMatMul R R
    G.a.re + G.d.re - 2 = 4*(x^2+y^2+z^2) := by
  dsimp only [pauli,pairMatMul,pairAdd,pairMul]
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- For unit v, the squared norm of twice the traceless displacement
is bounded by the squared trace excess of R². -/
theorem pauli_displacement (a x y z c d e : K)
    (h : a^2-(x^2+y^2+z^2) = 1) (hv : c^2+d^2+e^2 = 1) :
    let R := pauli a x y z
    let G := pairMatMul R R
    let B := pairMatMul (pairMatMul R (pauli 0 c d e)) R
    (B.a.re-B.d.re-2*c)^2+(2*B.b.re-2*d)^2+(2*B.b.im-2*e)^2 ≤
      (G.a.re+G.d.re-2)^2 := by
  have hu : (x*c+y*d+z*e)^2 ≤ x^2+y^2+z^2 := by
    have he : (c^2+d^2+e^2)*(x^2+y^2+z^2) =
        (x*c+y*d+z*e)^2+(c*y-d*x)^2+(c*z-e*x)^2+(d*z-e*y)^2 := by grind
    rw [hv] at he
    have h₁ := OrderedRing.sq_nonneg (a := c*y-d*x)
    have h₂ := OrderedRing.sq_nonneg (a := c*z-e*x)
    have h₃ := OrderedRing.sq_nonneg (a := d*z-e*y)
    grind
  have hp : 0 ≤ x^2+y^2+z^2 := by
    have h₁ := OrderedRing.sq_nonneg (a := x)
    have h₂ := OrderedRing.sq_nonneg (a := y)
    have h₃ := OrderedRing.sq_nonneg (a := z)
    grind
  have ht := OrderedRing.mul_le_mul_of_nonneg_right hu hp
  dsimp only
  rw [pauli_transport a x y z c d e h,pauli_trace a x y z h]
  dsimp only [pauli]
  grind

theorem bounded_error_transfer {S m C : K} (hS : 2 ≤ S) (hm : m ≤ C) :
    S*m ≤ 2*m+C*(S-2) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hm (show 0 ≤ S-2 by grind)
  grind

end CYDistortion

