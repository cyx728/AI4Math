module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.Basic

public section
open Filter Set
open scoped Topology
namespace CYDistortion

private theorem second_derivative_nonpos_at_max {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt f a) (hM : IsLocalMax f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! hp
  have hm := isLocalMin_of_deriv_deriv_pos hp hM.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] (fun _ => f a) := (hM.and hm).mono fun _ h => le_antisymm h.1 h.2
  have hz := he.deriv.deriv_eq
  simp at hz
  exact hp.ne' hz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M]

/-- A real coordinate line in a chosen complex chart, defined as a germ at zero. -/
noncomputable def chartLine (p : M) (v : F) (t : ℝ) : M :=
  (chartAt F p).symm (chartAt F p p + (t : ℂ) • v)

private theorem chartLine_at_zero (p : M) (v : F) : chartLine p v 0 = p := by
  simp [chartLine, mem_chart_source]

private theorem continuousAt_chartLine (p : M) (v : F) : ContinuousAt (chartLine p v) 0 := by
  have h : ContinuousAt (fun t : ℝ => chartAt F p p + (t : ℂ) • v) 0 := by fun_prop
  apply ContinuousAt.comp _ h
  simp only [Complex.ofReal_zero, zero_smul, add_zero]
  exact (chartAt F p).continuousAt_symm (mem_chart_target F p)

/-- Sum of the two real second directional derivatives in a complex line.
For a C² real potential in holomorphic coordinates this is four times its
complex mixed derivative in that direction. -/
noncomputable def chartLeviDiagonal (f : M → ℝ) (p : M) (v : F) : ℝ :=
  deriv (deriv (f ∘ chartLine p v)) 0 +
    deriv (deriv (f ∘ chartLine p (Complex.I • v))) 0

/-- A continuous global potential on a compact nonempty space has a point
where every chart complex line has nonpositive Levi diagonal. -/
theorem exists_nonpositive_levi_diagonal [Nonempty M] [CompactSpace M]
    (f : M → ℝ) (hf : Continuous f) :
    ∃ p : M, ∀ v : F, chartLeviDiagonal f p v ≤ 0 := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have h (v : F) : deriv (deriv (f ∘ chartLine p v)) 0 ≤ 0 := by
    apply second_derivative_nonpos_at_max (hf.continuousAt.comp (continuousAt_chartLine p v))
    filter_upwards with t
    simpa only [Function.comp_apply, chartLine_at_zero, Set.mem_setOf_eq] using
      hp (Set.mem_univ (chartLine p v t))
  exact ⟨p, fun v => add_nonpos (h v) (h (Complex.I • v))⟩

/-- A tensor with a positive complex direction at every point cannot be the
chart Levi diagonal of a single global C² potential. This obstruction may
be applied to the growing subbundle of a split metric. -/
theorem no_global_levi_potential [Nonempty M] [CompactSpace M]
    (B : M → F → ℝ) (hB : ∀ p, ∃ v, 0 < B p v) :
    ¬ ∃ f : M → ℝ, Continuous f ∧ ∀ p v, B p v = chartLeviDiagonal f p v := by
  rintro ⟨f, hf, h⟩
  obtain ⟨p, hp⟩ := exists_nonpositive_levi_diagonal (F := F) f hf
  obtain ⟨v,hv⟩ := hB p
  exact (hp v).not_gt ((h p v) ▸ hv)

end CYDistortion
