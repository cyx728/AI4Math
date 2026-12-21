module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix Module

namespace CYDistortion.K3Holonomy

abbrev C2 := Fin 2 → ℂ

/-- The two standard quaternion generators acting on the defining representation of SU(2). -/
noncomputable def phase : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

noncomputable def turn : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem phase_specialUnitary : phase ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [phase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.I_mul_I, Matrix.one_apply]
  · norm_num [phase, Matrix.det_fin_two, Complex.I_mul_I]

theorem turn_specialUnitary : turn ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [turn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply]
  · norm_num [turn, Matrix.det_fin_two]

/-- Even these two specified special-unitary matrices have no common complex eigenvector. -/
theorem no_common_eigenvector (v : C2) (hv : v ≠ 0) (a b : ℂ)
    (ha : a • v = phase.mulVec v) (hb : b • v = turn.mulVec v) : False := by
  have ha₀ : a * v 0 = Complex.I * v 0 := by
    simpa [phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
  have ha₁ : a * v 1 = (-Complex.I) * v 1 := by
    simpa [phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
  have hb₀ : b * v 0 = v 1 := by
    simpa [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 0
  have hb₁ : b * v 1 = -v 0 := by
    simpa [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 1
  have h₀ : v 0 ≠ 0 := by
    intro h₀
    have h₁ : v 1 = 0 := by simpa [h₀] using hb₀.symm
    exact hv (funext fun i => by fin_cases i <;> simp [h₀, h₁])
  have h₁ : v 1 ≠ 0 := by
    intro h₁
    apply h₀
    simpa [h₁] using hb₁.symm
  have hI : Complex.I = -Complex.I :=
    (mul_right_cancel₀ h₀ ha₀).symm.trans (mul_right_cancel₀ h₁ ha₁)
  have him := congrArg Complex.im hI
  norm_num at him

/-- On a complex line, invariance under both generators would give a common eigenvector. -/
theorem no_common_invariant_line (P : Submodule ℂ C2) (hP : finrank ℂ P = 1)
    (hphase : ∀ v ∈ P, phase.mulVec v ∈ P) (hturn : ∀ v ∈ P, turn.mulVec v ∈ P) : False := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hP
  obtain ⟨a, ha⟩ := hspan ⟨phase.mulVec v.val, hphase v.val v.property⟩
  obtain ⟨b, hb⟩ := hspan ⟨turn.mulVec v.val, hturn v.val v.property⟩
  exact no_common_eigenvector v.val (Subtype.coe_injective.ne hv) a b
    (congrArg Subtype.val ha) (congrArg Subtype.val hb)

theorem specialUnitary_two_no_invariant_line :
    ¬ ∃ P : Submodule ℂ C2, finrank ℂ P = 1 ∧
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ v ∈ P, U.mulVec v ∈ P := by
  rintro ⟨P, hP, hinv⟩
  exact no_common_invariant_line P hP (hinv phase phase_specialUnitary) (hinv turn turn_specialUnitary)

end CYDistortion.K3Holonomy

