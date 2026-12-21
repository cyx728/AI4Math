module
public import Eigenbundle
public import Pending.BlockEnergy
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SimpRw

public section
open MeasureTheory Filter Module
open scoped Topology
namespace CYDistortion
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The thresholds are not assumed bounded or convergent. Positive limiting
energy and near saturation select a subsequence with positive finite limit. -/
theorem positive_threshold_subsequence {k l : ℕ} (hl : 0 < l)
    {d s : ℕ → ℝ} {f : ℕ → X → ℝ} {budget : ℕ → ℝ} {b R : ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hs : ∀ j, 0 ≤ s j) (hR : ∀ j x, f j x ≤ R)
    (hb : Tendsto budget atTop (𝓝 b)) (hb₀ : 0 < b)
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) * μ.real {x | s j ≤ f j x} /
        budget j) atTop (𝓝 1)) :
    ∃ t : ℝ, 0 < t ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 t) := by
  have hbnd : ∀ᶠ j in atTop, s j ∈ Set.Icc 0 R := by
    filter_upwards [near.eventually_ne one_ne_zero] with j hj
    refine ⟨hs j,?_⟩
    apply le_of_not_gt
    intro hbad
    have he : {x | s j ≤ f j x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x => not_le.mpr ((hR j x).trans_lt hbad)
    exact hj (by simp [he])
  obtain ⟨t,ht,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hbnd.frequently
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,φ,hφ,hlim⟩
  intro hz
  subst t
  have hc := profile_quotient_limit (k := k) hl (d ∘ φ) (s ∘ φ)
    (hd.comp hφ.tendsto_atTop) (fun j => hd₀ _) hlim
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero,zero_div] at hc
  let cost := fun j => midpointQuotient (d (φ j)) (profileDirection k l (s (φ j)))
  let mass := fun j => μ.real {x | s (φ j) ≤ f (φ j) x}
  have hzero : Tendsto (fun j => cost j * mass j) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j => |cost j| * μ.real Set.univ) atTop (𝓝 0) := by
      simpa only [cost,Function.comp_apply,abs_zero,zero_mul] using
        hc.abs.mul_const (μ.real Set.univ)
    refine squeeze_zero_norm ?_ hnorm
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ mass j from measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (abs_nonneg _)
  have hr := hzero.div (hb.comp hφ.tendsto_atTop) hb₀.ne'
  rw [zero_div] at hr
  exact zero_ne_one (tendsto_nhds_unique hr (near.comp hφ.tendsto_atTop))

variable [TopologicalSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- No hypothesis about a positive limit of the rescaled observation threshold. -/
theorem near_sequence_rank_projector {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (a : X → Fin k → ℝ) (b : X → Fin l → ℝ) (v : X → ℝ)
    (hv : Continuous (fun x => |v x|)) (hF : Integrable (tangentEnergy a b) μ)
    (hcont : Continuous (tangentEnergy a b))
    (h₃ : Continuous (fun x => (∑ i, (a x i)^3) + (∑ j, (b x j)^3)))
    (balance : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hmean : ∀ x, (∑ i, a x i) = (k : ℝ) * v x)
    (hpos : 0 < ∫ x, tangentEnergy a b x ∂μ)
    (d s : ℕ → ℝ) (f : ℕ → X → ℝ) (h : Fin k ⊕ Fin l → ℕ → X → ℝ) (M : ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0) (hd₁ : ∀ j, |d j| ≤ 1)
    (hh : ∀ i j, Measurable (h i j)) (hM : ∀ j, ∀ᵐ x ∂μ, ∀ i, |h i j x| ≤ M)
    (hhlim : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => h i j x) atTop (𝓝 (Sum.elim (a x) (b x) i)))
    (hf : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 |v x|)) 
    (hs : ∀ j, 0 ≤ s j) (R : ℝ) (hR : ∀ j x, f j x ≤ R)
    (hm : ∀ j, MeasurableSet {x | s j ≤ f j x})
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) * μ.real {x | s j ≤ f j x} /
        (∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ)) atTop (𝓝 1))
    {n : ℕ} {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [∀ x, FiniteDimensional ℂ (V x)] (T : ∀ x, Module.End ℂ (V x))
    (hT : ∀ x, (T x).IsSymmetric) (hn : ∀ x, finrank ℂ (V x) = n)
    (e : ∀ _ : X, (Fin k ⊕ Fin l) ≃ Fin n)
    (ha : ∀ x i, (hT x).eigenvalues (hn x) (e x (.inl i)) = a x i)
    (hb : ∀ x j, (hT x).eigenvalues (hn x) (e x (.inr j)) = b x j) :
    ∃ t r u : ℝ, 0 < t ∧ r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      ∀ x, let P := rootProjector (T x) r u
           finrank ℂ (LinearMap.range P) = k ∧
           LinearMap.range P = Module.End.eigenspace (T x) (r : ℂ) ∧
           ∀ w, P (P w) = P w := by
  have hbgt := integrated_midpoint_quadratic_limit (μ := μ) d h
    (fun i x => Sum.elim (a x) (b x) i) M hd hd₀ hd₁ hh hM hhlim
  have he (x : X) : (∑ i, (Sum.elim (a x) (b x) i)^2) = tangentEnergy a b x := by
    exact block_energy_sum a b x
  simp_rw [he] at hbgt
  obtain ⟨t,ht,φ,hφ,hlim⟩ := positive_threshold_subsequence (μ := μ) (k := k)
    hl hd hd₀ hs hR hbgt
    (div_pos hpos (by norm_num)) near
  have h' : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => h i (φ j) x) atTop
      (𝓝 (Sum.elim (a x) (b x) i)) := by
    filter_upwards [hhlim] with x hx
    exact fun i => (hx i).comp hφ.tendsto_atTop
  obtain ⟨r,u,hru,hr,hu,hall⟩ := near_ratio_rank_projector hk hl ht a b v hv hF hcont h₃
    balance hmean hpos (d ∘ φ) (s ∘ φ) (f ∘ φ) (fun i => h i ∘ φ) M
    (hd.comp hφ.tendsto_atTop) (fun j => hd₀ _) (fun j => hd₁ _) (fun i j => hh i _)
    (fun j => hM _) h' (fun x => (hf x).comp hφ.tendsto_atTop) hlim
    (fun j => hm _) (near.comp hφ.tendsto_atTop) T hT hn e ha hb
  exact ⟨t,r,u,ht,hru,hr,hu,hall⟩

end CYDistortion
