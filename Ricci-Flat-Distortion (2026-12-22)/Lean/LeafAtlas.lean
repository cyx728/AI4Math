module
public import LeafRigidity
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

public section
open Filter Set
open scoped Topology ComplexConjugate

namespace CYDistortion

/-- Recentring a holomorphic graph by a disk automorphism preserves the
leaf density. The hypotheses give a transition of functions, an ordinary
metric coordinate change at the centre, and no identity on graph derivatives. -/
theorem leaf_density_change {W V u v φ : ℂ → ℂ} {z c : ℂ}
    (hW : DifferentiableAt ℂ W z) (hV : DifferentiableAt ℂ V 0)
    (hφ : DifferentiableAt ℂ φ z) (hφ₀ : φ z = 0)
    (hV₀ : V 0 = 0) (hc : ‖c‖ = 1) (hz : ‖W z‖ < 1)
    (hu : u z ≠ 0) (hv : v 0 ≠ 0)
    (hg : ‖v 0‖^2 * ‖deriv φ z‖^2 = ‖u z‖^2 * (1 - ‖W z‖^2))
    (htrans : ∀ᶠ w in 𝓝 z, V (φ w) * (1 - W w * conj (W z)) = c * (W w - W z)) :
    leafDensity W u z = leafDensity V v 0 := by
  have hv' : HasDerivAt V (deriv V 0) (φ z) := by rw [hφ₀]; exact hV.hasDerivAt
  have hleft := (hv'.comp z hφ.hasDerivAt).mul
    ((hasDerivAt_const z (1:ℂ)).sub (hW.hasDerivAt.mul_const (conj (W z))))
  have hright := (hW.hasDerivAt.sub_const (W z)).const_mul c
  have hd := hleft.unique (hright.congr_of_eventuallyEq htrans)
  simp only [Pi.sub_apply,Function.comp_apply,hφ₀,hV₀,zero_mul,add_zero, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub] at hd
  have hp : 0 < 1 - ‖W z‖^2 := by nlinarith [norm_nonneg (W z)]
  have hn := congrArg norm hd
  simp only [norm_mul,hc,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hn
  have ha := congrArg (fun r : ℝ => r^2) hn
  simp only [mul_pow] at ha
  have hu' := norm_ne_zero_iff.mpr hu
  have hv'' := norm_ne_zero_iff.mpr hv
  simp only [leafDensity,hV₀,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow,
    div_one,norm_div,div_pow]
  rw [← ha, div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 3 hp.ne'))
    (pow_ne_zero 2 hv'')]
  linear_combination (‖deriv V 0‖^2 * (1-‖W z‖^2)^2) * hg

/-- Rigidity for an atlas of complex disks in a compact space, with a
holomorphic transverse graph in each disk and the displayed overlap law.
Disks need not be compact or complete. -/
theorem compact_leaf_graph_rigidity {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (P : X → ℂ → X) (W u : X → ℂ → ℂ)
    (hW : ∀ p, AnalyticAt ℂ (W p) 0) (hu : ∀ p, AnalyticAt ℂ (u p) 0)
    (h₀ : ∀ p, W p 0 = 0) (hn : ∀ p, u p 0 ≠ 0)
    (hd : Continuous (fun p => ‖deriv (W p) 0 / u p 0‖^2))
    (htrans : ∀ p, ∀ᶠ z in 𝓝 (0:ℂ), ∃ (φ : ℂ → ℂ) (c : ℂ),
      DifferentiableAt ℂ φ z ∧ φ z = 0 ∧ ‖c‖ = 1 ∧
      ‖u (P p z) 0‖^2 * ‖deriv φ z‖^2 = ‖u p z‖^2 * (1 - ‖W p z‖^2) ∧
      ∀ᶠ w in 𝓝 z, W (P p z) (φ w) * (1 - W p w * conj (W p z)) = c * (W p w - W p z)) :
    ∀ p, deriv (W p) 0 = 0 := by
  let ρ := fun p => ‖deriv (W p) 0 / u p 0‖^2
  have hc : Continuous ρ := hd
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have he (q) : leafDensity (W q) (u q) 0 = ρ q := by simp [leafDensity,h₀,ρ]
  have hm : IsLocalMax (leafDensity (W p) (u p)) 0 := by
    have hb : ∀ᶠ z in 𝓝 (0:ℂ), ‖W p z‖ < 1 :=
      (hW p).continuousAt.norm.eventually (gt_mem_nhds (by simp [h₀]))
    filter_upwards [htrans p,hb,(hW p).eventually_analyticAt,
      (hu p).continuousAt.eventually_ne (hn p)] with z hz hsmall hdiff hne
    obtain ⟨φ,c,hφ,hφ₀,hc',hg,ho⟩ := hz
    have h := leaf_density_change (u := u p) (v := u (P p z)) hdiff.differentiableAt
      (hW (P p z)).differentiableAt hφ hφ₀ (h₀ _) hc' hsmall hne (hn _) hg ho
    rw [h,he,he]
    exact hp (Set.mem_univ (P p z))
  have hz := leaf_density_maximum (hW p) (hu p) (h₀ p) (hn p) hm
  intro q
  have h := hp (Set.mem_univ q)
  change ρ q ≤ ρ p at h
  have hq : ‖deriv (W q) 0 / u q 0‖^2 = 0 :=
    le_antisymm (by simpa [ρ,hz] using h) (sq_nonneg _)
  exact (div_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))).resolve_right (hn q)

end CYDistortion
