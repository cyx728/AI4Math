module
public import KummerLinear
public section
namespace CYDistortion

/-- Coefficients in a real orthogonal basis of the flat primitive forms. -/
structure FlatTriple where
  x : ℝ
  y : ℝ
  z : ℝ

@[expose] noncomputable def tripleSq (v : FlatTriple) : ℝ :=
  v.x^2+v.y^2+v.z^2

@[expose] noncomputable def tripleDot (v w : FlatTriple) : ℝ :=
  v.x*w.x+v.y*w.y+v.z*w.z

/-- Rows of the linear map taking a direction to the scalar and the
three traceless coordinates of its Hermitian correction. -/
structure CorrectionRows where
  scalar : FlatTriple
  first : FlatTriple
  second : FlatTriple
  third : FlatTriple

@[expose] noncomputable def correctionSq (F : CorrectionRows) : ℝ :=
  tripleSq F.scalar + tripleSq F.first + tripleSq F.second + tripleSq F.third

@[expose] noncomputable def directionArea (F : CorrectionRows) (v : FlatTriple) : ℝ :=
  correctedArea v.x v.y v.z (tripleDot v F.scalar) (tripleDot v F.first)
    (tripleDot v F.second) (tripleDot v F.third)

/-- One estimate for the entire sphere of directions. -/
theorem simultaneous_area (F : CorrectionRows) {t : ℝ} (ht : 0 < t) (hs : 2*t ≤ 1)
    (hF : correctionSq F ≤ t^2) :
    ∀ v, tripleSq v = 1 →
      (1-t)^2 ≤ directionArea F v ∧ directionArea F v ≤ (1+t)^2 := by
  intro v hv
  have h (w : FlatTriple) : (tripleDot v w)^2 ≤ tripleSq w :=
    error_row (a := v.x) (b := v.y) (c := v.z) hv _ _ _
  apply corrected_area_bounds hv ht hs
  exact (add_le_add (add_le_add (add_le_add (h F.scalar) (h F.first)) (h F.second))
    (h F.third)).trans hF

/-- The three column errors correspond to the three fixed input forms. -/
@[expose] noncomputable def columnSq (F : CorrectionRows) (i : FlatTriple → ℝ) : ℝ :=
  (i F.scalar)^2 + (i F.first)^2 + (i F.second)^2 + (i F.third)^2

theorem correction_by_columns (F : CorrectionRows) :
    correctionSq F =
      columnSq F FlatTriple.x + columnSq F FlatTriple.y + columnSq F FlatTriple.z := by
  unfold correctionSq tripleSq columnSq
  grind

/-- A bad direction, which may depend on the point, forces one of the
three fixed columns to have a large correction. There is no net argument. -/
theorem bad_direction_covered {X : Type*} (F : X → CorrectionRows)
    {t : ℝ} (ht : 0 < t) (hs : 2*t ≤ 1) :
    {p | ∃ v, tripleSq v = 1 ∧
      (directionArea (F p) v < (1-t)^2 ∨ (1+t)^2 < directionArea (F p) v)} ⊆
    {p | t^2 < 3*columnSq (F p) FlatTriple.x} ∪
    {p | t^2 < 3*columnSq (F p) FlatTriple.y} ∪
    {p | t^2 < 3*columnSq (F p) FlatTriple.z} := by
  rintro p ⟨v,hv,hd⟩
  have he : t^2 < correctionSq (F p) := by
    apply lt_of_not_ge
    intro hh
    have h := simultaneous_area (F p) ht hs hh v hv
    exact hd.elim (not_lt.mpr h.1) (not_lt.mpr h.2)
  rw [correction_by_columns] at he
  change (_ ∨ _) ∨ _
  grind

/-- For the lower-tail functional, a common bad mass m costs at most
m+2t. The residual term gives the exact improvement over this estimate. -/
theorem tail_gap_identity (t m : ℝ) :
    1 - (1-t)^2*(1-m) = m+2*t - (t^2 + t*(2-t)*m) := by grind

theorem tail_gap_bound {t m : ℝ} (ht : 0 ≤ t) (hs : 2*t ≤ 1) (hm : 0 ≤ m) :
    1 - (1-t)^2*(1-m) ≤ m+2*t := by
  rw [tail_gap_identity]
  exact sub_le_self _ (add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg ht (by grind)) hm))

end CYDistortion
