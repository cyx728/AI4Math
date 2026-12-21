module
public import KummerModel
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace CYDistortion.Kummer
noncomputable section

def nodeMap (p : ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1^2,p.1*p.2,p.2^2)

/-- The three quadratic invariants separate the sign orbits, even at zero. -/
theorem node_fibres (p q : ℂ × ℂ) :
    nodeMap p = nodeMap q ↔ (signSetoid (ℂ × ℂ)).r p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  change (x^2, x*y, y^2) = (u^2, u*v, v^2) ↔ (x,y) = (u,v) ∨ (x,y) = (-u,-v)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hxy,hy⟩
    by_cases hu : u = 0
    · have hx' : x = 0 := by simpa [hu] using hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h
      · exact Or.inl ⟨hx'.trans hu.symm,h⟩
      · exact Or.inr ⟨by rw [hx',hu,neg_zero],h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h
    · rw [h] at hxy
      exact Or.inl ⟨h,mul_left_cancel₀ hu hxy⟩
    · rw [h,neg_mul] at hxy
      exact Or.inr ⟨h,mul_left_cancel₀ hu (by rw [mul_neg,← hxy,neg_neg])⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp

/-- The analytic surface equation in the local quotient model. -/
theorem node_range : Set.range nodeMap = {p | p.1 * p.2.2 = p.2.1^2} := by
  ext ⟨a,b,c⟩
  change (∃ z, nodeMap z = (a,b,c)) ↔ a*c=b^2
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    simp only [nodeMap, Prod.mk.injEq] at h
    rw [← h.1,← h.2.1,← h.2.2,mul_pow]
  · intro h
    by_cases ha : a = 0
    · have hb : b = 0 := by simpa [ha] using h.symm
      obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
      exact ⟨(0,y),by simp [nodeMap,ha,hb,hy]⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
    have hx' : x ≠ 0 := fun hz => ha (by rw [← hx,hz];norm_num)
    refine ⟨(x,b/x),?_⟩
    simp only [nodeMap,Prod.mk.injEq]
    exact ⟨hx, mul_div_cancel₀ _ hx', by rw [div_pow,hx,← h,mul_div_cancel_left₀ _ ha]⟩

def chartA (p : ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1,p.1*p.2,p.1*p.2^2)
def chartB (p : ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1*p.2^2,p.1*p.2,p.1)
def overlap (p : ℂ × ℂ) : ℂ × ℂ := (p.1*p.2^2,p.2⁻¹)

theorem node_chart_glue (s u : ℂ) (hu : u ≠ 0) :
    chartB (overlap (s,u)) = chartA (s,u) ∧ overlap (overlap (s,u)) = (s,u) := by
  simp only [chartA,chartB,overlap,Prod.mk.injEq,inv_inv]
  refine ⟨⟨?_,?_,trivial⟩,?_,trivial⟩ <;> field_simp

/-- Blow-down is a graph over the locus a ≠ 0, with the analogous formula
over c ≠ 0. The two charts meet along u ↦ 1/u on the exceptional curve. -/
theorem node_chart_inverse (a b c : ℂ) (h : a*c=b^2) (ha : a ≠ 0) :
    chartA (a,b/a) = (a,b,c) ∧ ∀ p, chartA p = (a,b,c) → p = (a,b/a) := by
  constructor
  · simp only [chartA,Prod.mk.injEq]
    refine ⟨trivial,mul_div_cancel₀ _ ha,?_⟩
    rw [div_pow,← h]
    field_simp
  · rintro ⟨s,u⟩ hp
    simp only [chartA,Prod.mk.injEq] at hp
    exact Prod.ext hp.1 (by change u = b/a; rw [← hp.2.1, hp.1, mul_div_cancel_left₀ _ ha])

theorem node_chart_inverse_second (a b c : ℂ) (h : a*c=b^2) (hc : c ≠ 0) :
    chartB (c,b/c) = (a,b,c) ∧ ∀ p, chartB p = (a,b,c) → p = (c,b/c) := by
  let rev := fun p : ℂ × ℂ × ℂ => (p.2.2,p.2.1,p.1)
  have hk := node_chart_inverse c b a ((mul_comm c a).trans h) hc
  exact ⟨congrArg rev hk.1,fun p hp => hk.2 p (congrArg rev hp)⟩

theorem node_exceptional_fibre (s u : ℂ) :
    (chartA (s,u) = 0 ↔ s = 0) ∧ (chartB (s,u) = 0 ↔ s = 0) ∧
    overlap (0,u) = (0,u⁻¹) := by
  change (chartA (s,u) = (0,0,0) ↔ s = 0) ∧ (chartB (s,u) = (0,0,0) ↔ s = 0) ∧ _
  by_cases hs : s = 0 <;> simp [chartA,chartB,overlap,hs]

/-- Actual complex partial derivatives of the resolution transition map. -/
def jacobian2 (f : ℂ × ℂ → ℂ × ℂ) (s u : ℂ) : ℂ :=
  deriv (fun z => (f (z,u)).1) s * deriv (fun z => (f (s,z)).2) u -
    deriv (fun z => (f (s,z)).1) u * deriv (fun z => (f (z,u)).2) s

theorem resolution_transition_det (s u : ℂ) (hu : u ≠ 0) :
    jacobian2 overlap s u = -1 := by
  simp only [jacobian2,overlap]
  have h := (hasDerivAt_id' s).mul_const (u^2)
  have hk : HasDerivAt (fun z : ℂ => z⁻¹) (-1 / u^2) u := (hasDerivAt_id' u).inv hu
  rw [h.deriv,hk.deriv,deriv_const,mul_zero,sub_zero]
  field_simp

/-- In chart A the original holomorphic two-form descends to one half of
ds ∧ du. The constant determinant stays nonzero at the exceptional curve. -/
theorem quotient_volume_det (x y : ℂ) (hx : x ≠ 0) :
    jacobian2 (fun p => (p.1^2,p.2/p.1)) x y = 2 := by
  simp only [jacobian2]
  have h : HasDerivAt (fun z : ℂ => z^2) ((2:ℕ) * x^(2-1) * 1) x :=
    (hasDerivAt_id' x).pow 2
  have hd : HasDerivAt (fun z : ℂ => z / x) (1 / x) y := (hasDerivAt_id' y).div_const x
  rw [h.deriv,hd.deriv,
    deriv_const,zero_mul,sub_zero]
  norm_num
  field_simp

end
end CYDistortion.Kummer
