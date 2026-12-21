module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace CYDistortion.Kummer

/-- Underlying real torus of the product of two square elliptic curves. -/
abbrev SquareTorus := Fin 4 → AddCircle (1 : ℝ)

/-- Reduce the four real coordinates of the complex plane squared modulo the integer lattice. -/
noncomputable def squareCover (u : ℂ × ℂ) : SquareTorus :=
  ![(u.1.re : AddCircle (1 : ℝ)), u.1.im, u.2.re, u.2.im]

theorem squareCover_surjective : Function.Surjective squareCover := by
  intro z
  let a (i : Fin 4) : ℝ := AddCircle.equivIco (1 : ℝ) 0 (z i)
  refine ⟨(⟨a 0, a 1⟩, ⟨a 2, a 3⟩), ?_⟩
  funext i
  fin_cases i <;> simp [squareCover, a]

theorem squareCover_neg (u : ℂ × ℂ) : squareCover (-u) = -squareCover u := by
  funext i
  fin_cases i <;> simp [squareCover]

/-- The derivative of the lift of the involution on the complex universal covering space. -/
theorem inversion_hasFDerivAt (u : ℂ × ℂ) :
    HasFDerivAt (fun z : ℂ × ℂ => -z) (-(ContinuousLinearMap.id ℂ (ℂ × ℂ))) u :=
  (hasFDerivAt_id (𝕜 := ℂ) u).neg

/-- Two half-lattice points on the unit additive circle. -/
noncomputable def halfPeriod (j : Fin 2) : AddCircle (1 : ℝ) := ((j.val : ℝ) / 2 : ℝ)

private theorem halfPeriod_injective : Function.Injective halfPeriod := by
  intro i j hij
  have hmem (k : Fin 2) : (k.val : ℝ) / 2 ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    have hk : (k.val : ℝ) < 2 := by exact_mod_cast k.isLt
    have hk₀ : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem i) (hmem j)).mp hij
  apply Fin.ext
  have he : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast he

theorem circle_neg_fixed_iff (z : AddCircle (1 : ℝ)) :
    -z = z ↔ ∃ j : Fin 2, halfPeriod j = z := by
  rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
  constructor
  · intro h
    obtain ⟨m, hm, hz⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp h
    exact ⟨⟨m, hm⟩, by simpa [halfPeriod] using hz⟩
  · rintro ⟨j, rfl⟩
    apply (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mpr
    exact ⟨j.val, j.isLt, by simp [halfPeriod]⟩

/-- The fixed locus of the actual torus inversion has one point per binary four-vector. -/
noncomputable def fixedPointsEquiv : (Fin 4 → Fin 2) ≃ {z : SquareTorus // -z = z} :=
  Equiv.ofBijective (fun b => ⟨fun i => halfPeriod (b i), funext fun i =>
    (circle_neg_fixed_iff _).mpr ⟨b i, rfl⟩⟩) (by
      constructor
      · intro b c h
        exact funext fun i => halfPeriod_injective (congrFun (congrArg Subtype.val h) i)
      · intro z
        have hz (i : Fin 4) : ∃ j : Fin 2, halfPeriod j = z.val i :=
          (circle_neg_fixed_iff _).mp (congrFun z.property i)
        choose b hb using hz
        exact ⟨b, Subtype.ext (funext hb)⟩)

theorem sixteen_fixed_points : Nat.card {z : SquareTorus // -z = z} = 16 := by
  rw [← Nat.card_congr fixedPointsEquiv, Nat.card_fun]
  simp

/-- The sign-orbit relation, used both on points and on tangent vectors with their base points. -/
def signSetoid (A : Type*) [AddGroup A] : Setoid A where
  r a b := a = b ∨ a = -b
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro a b hab
      rcases hab with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    trans := by
      intro a b c hab hbc
      rcases hab with h | h <;> rcases hbc with k | k
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (by rw [h, k])
      · exact Or.inl (by rw [h, k, neg_neg]) }

/-- The sign quotient of the flat tangent model, including isotropy over the 16 points. -/
abbrev TangentOrbit := Quotient (signSetoid (SquareTorus × (ℂ × ℂ)))

abbrev PointOrbit := Quotient (signSetoid SquareTorus)

def tangentClass (z : SquareTorus) (v : ℂ × ℂ) : TangentOrbit := Quotient.mk _ (z, v)

def orbitBase : TangentOrbit → PointOrbit := Quotient.map Prod.fst (by
  intro a b h
  rcases h with h | h
  · exact Or.inl (congrArg Prod.fst h)
  · exact Or.inr (congrArg Prod.fst h))

/-- A constant complex-coordinate projector descends to the simultaneous sign quotient. -/
def orbitProject (keepFirst : Bool) : TangentOrbit → TangentOrbit :=
  let p : SquareTorus × (ℂ × ℂ) → SquareTorus × (ℂ × ℂ) :=
    fun a => (a.1, if keepFirst then (a.2.1, 0) else (0, a.2.2))
  Quotient.map p (by
    intro a b h
    rcases h with h | h
    · exact Or.inl (congrArg p h)
    · apply Or.inr
      rw [h]
      cases keepFirst <;> simp [p])

theorem orbitProject_first (z : SquareTorus) (v : ℂ × ℂ) :
    orbitProject true (tangentClass z v) = tangentClass z (v.1, 0) := rfl

theorem orbitProject_second (z : SquareTorus) (v : ℂ × ℂ) :
    orbitProject false (tangentClass z v) = tangentClass z (0, v.2) := rfl

theorem orbitProject_over_base (b : Bool) (v : TangentOrbit) :
    orbitBase (orbitProject b v) = orbitBase v := by
  induction v using Quotient.inductionOn with
  | _ a => cases b <;> rfl

theorem orbitProject_idempotent (b : Bool) (v : TangentOrbit) :
    orbitProject b (orbitProject b v) = orbitProject b v := by
  induction v using Quotient.inductionOn with
  | _ a => cases b <;> rfl

/-- At a free base point the quotient identifies no two different vectors over the same lift. -/
theorem regular_tangentClass_injective {z : SquareTorus} (hz : -z ≠ z) :
    Function.Injective (tangentClass z) := by
  intro v w h
  have he : (signSetoid (SquareTorus × (ℂ × ℂ))).r (z, v) (z, w) := Quotient.exact h
  rcases he with he | he
  · exact congrArg Prod.snd he
  · exact (hz (congrArg Prod.fst he).symm).elim

/-- At a fixed point the quotient identifies a vector with its negative. -/
theorem fixed_tangentClass_neg {z : SquareTorus} (hz : -z = z) (v : ℂ × ℂ) :
    tangentClass z v = tangentClass z (-v) := by
  apply Quotient.sound
  apply Or.inr
  exact Prod.ext hz.symm (neg_neg v).symm

end CYDistortion.Kummer
