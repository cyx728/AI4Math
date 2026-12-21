module
public import Mathlib.Data.Real.Basic
public section
namespace CYDistortion

/-- First order expansion in a real two-plane. The displacement from the
value at the centre is measured in squared Euclidean norm. -/
@[expose] def PlaneJet (p q : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, -d < h → h < d →
    (p h - p 0 - u*h)^2 + (q h - q 0 - v*h)^2 ≤ e*h^2

/-- A(z) = z - W conj(z). The two identities are the real and imaginary
parts of A(JZ)=i A(Z), where Z=p+iq, JZ=r+is and W=a+ib. -/
theorem graph_defect {a b p q r s : ℝ}
    (h₁ : r+q = a*(r-q)+b*(s+p)) (h₂ : s-p = b*(r-q)-a*(s+p)) :
    (r+q)^2+(s-p)^2 = (a^2+b^2)*((r-q)^2+(s+p)^2) := by
  rw [h₁,h₂]
  grind

/-- Absorb the two remainders in the first order expansions. -/
theorem plane_jet_estimate (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  have h := sq_nonneg (x-y)
  have k := sq_nonneg (x-z)
  have l := sq_nonneg (y-z)
  grind

/-- In a normalized graph of a negative line, vanishing graph derivative
forces the two transverse derivatives to intertwine J at the centre.
The input vector Z may itself vary along the curve. -/
theorem bott_graph_derivative {a b p q r s : ℝ → ℝ} {u v U V : ℝ}
    (ha : a 0 = 0) (hb : b 0 = 0) (hW : PlaneJet a b 0 0)
    (hZ : PlaneJet p q u v) (hJZ : PlaneJet r s U V)
    (hlocal : ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ h : ℝ, -R < h → h < R →
       r h + q h = a h*(r h-q h)+b h*(s h+p h) ∧
       s h - p h = b h*(r h-q h)-a h*(s h+p h) ∧
       (r h-q h)^2+(s h+p h)^2 ≤ C) :
    U = -v ∧ V = u := by
  obtain ⟨R,C,hR,hC,hl⟩ := hlocal
  obtain ⟨hc,hd,_⟩ := hl 0 (neg_lt_zero.mpr hR) hR
  simp only [ha,hb,zero_mul,add_zero,sub_zero] at hc hd
  by_contra hn
  let D := (U+v)^2+(V-u)^2
  have hD : 0 < D := by
    have h₁ := sq_nonneg (U+v)
    have h₂ := sq_nonneg (V-u)
    by_contra h
    have h₃ : (U+v)^2 = 0 :=
      le_antisymm ((le_add_of_nonneg_right h₂).trans (le_of_not_gt h)) h₁
    have h₄ : (V-u)^2 = 0 :=
      le_antisymm ((le_add_of_nonneg_left h₁).trans (le_of_not_gt h)) h₂
    have := sq_eq_zero_iff.mp h₃
    have := sq_eq_zero_iff.mp h₄
    grind
  let e := D / 18
  have he : 0 < e := div_pos hD (by grind)
  obtain ⟨l,hl₀,hw⟩ := hW (e/C) (div_pos he hC)
  obtain ⟨m,hm₀,hz⟩ := hZ e he
  obtain ⟨n,hn₀,hj⟩ := hJZ e he
  let d := min (min R l) (min m n)
  have hpos : 0 < d := lt_min (lt_min hR hl₀) (lt_min hm₀ hn₀)
  let h := d/2
  have hh : 0 < h := half_pos hpos
  have hlt : h < d := half_lt_self hpos
  obtain ⟨hr,ht⟩ := lt_min_iff.mp hlt
  obtain ⟨h₁,h₂,h₃⟩ := hl h (lt_trans (neg_lt_zero.mpr hR) hh) (lt_min_iff.mp hr).1
  have ha' := hw h (lt_trans (neg_lt_zero.mpr hl₀) hh) (lt_min_iff.mp hr).2
  simp only [ha,hb,zero_mul,sub_zero] at ha'
  have hb' : (r h+q h)^2+(s h-p h)^2 ≤ e*h^2 := by
    rw [graph_defect h₁ h₂]
    calc
      _ ≤ (a h^2+b h^2)*C :=
        mul_le_mul_of_nonneg_left h₃ (add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ e/C*h^2*C := mul_le_mul_of_nonneg_right ha' hC.le
      _ = e*h^2 := by rw [mul_right_comm, div_mul_cancel₀ _ hC.ne']
  have hz' := hz h (lt_trans (neg_lt_zero.mpr hm₀) hh) (lt_min_iff.mp ht).1
  have hj' := hj h (lt_trans (neg_lt_zero.mpr hn₀) hh) (lt_min_iff.mp ht).2
  have h₄ := plane_jet_estimate (r h+q h) (-(r h-r 0-U*h)) (-(q h-q 0-v*h))
  have h₅ := plane_jet_estimate (s h-p h) (-(s h-s 0-V*h)) (p h-p 0-u*h)
  have h₆ : D*h^2 ≤ 9*e*h^2 := by
    have ea : r h+q h + -(r h-r 0-U*h) + -(q h-q 0-v*h) = (U+v)*h := by grind
    have eb : s h-p h + -(s h-s 0-V*h) + (p h-p 0-u*h) = (V-u)*h := by grind
    rw [ea] at h₄
    rw [eb] at h₅
    unfold D
    grind
  have h₇ := le_of_mul_le_mul_right h₆ (pow_pos hh 2)
  unfold e at h₇
  grind

end CYDistortion

