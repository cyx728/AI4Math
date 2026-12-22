module
public import Pending.ThresholdExtraction
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
public section
open MeasureTheory Filter Module
open scoped Topology
namespace CYDistortion

/-- Largest absolute mean over all k-element selections. The permutation
picks the ordered first k coordinates, without a continuous sorting choice. -/
@[expose] noncomputable def spectralAmplitude {k l : ℕ}
    (w : Fin k ⊕ Fin l → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin k ⊕ Fin l) =>
    |(∑ i : Fin k, w (σ (.inl i)))/(k:ℝ)|)

theorem spectralAmplitude_continuous {k l : ℕ} :
    Continuous (spectralAmplitude (k := k) (l := l)) := by
  unfold spectralAmplitude
  refine Continuous.finset_sup'_apply (f := fun (σ : Equiv.Perm (Fin k ⊕ Fin l))
    (w : Fin k ⊕ Fin l → ℝ) => |(∑ i : Fin k, w (σ (.inl i)))/(k:ℝ)|)
    Finset.univ_nonempty ?_
  intro σ _
  exact ((continuous_finsetSum (Finset.univ : Finset (Fin k))
    (fun i _ => continuous_apply (σ (.inl i)))).div_const (k:ℝ)).abs

theorem spectralAmplitude_bound {k l : ℕ} (hk : 0 < k)
    (w : Fin k ⊕ Fin l → ℝ) {M : ℝ} (hM : ∀ i, |w i| ≤ M) :
    spectralAmplitude w ≤ M := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  apply Finset.sup'_le
  intro σ _
  rw [abs_div,abs_of_pos hk',div_le_iff₀ hk']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ => hM _
    _ = _ := by simp [mul_comm]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [TopologicalSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- The event and the budget are computed from the very same log-spectra.
The limiting list is indexed so that its first block maximizes the absolute
mean. No regularity of the maximizing permutation is used. -/
theorem spectral_event_rank_projector {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (a : X → Fin k → ℝ) (b : X → Fin l → ℝ) (v : X → ℝ)
    (hv : Continuous (fun x => |v x|)) (hF : Integrable (tangentEnergy a b) μ)
    (hcont : Continuous (tangentEnergy a b))
    (h₃ : Continuous (fun x => (∑ i, (a x i)^3) + (∑ j, (b x j)^3)))
    (balance : ∀ x, (∑ i, a x i) + (∑ j, b x j) = 0)
    (hmean : ∀ x, (∑ i, a x i) = (k : ℝ) * v x)
    (hpos : 0 < ∫ x, tangentEnergy a b x ∂μ)
    (d s : ℕ → ℝ) (h : Fin k ⊕ Fin l → ℕ → X → ℝ) (M : ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0) (hd₁ : ∀ j, |d j| ≤ 1)
    (hh : ∀ i j, Measurable (h i j)) (hM : ∀ j x i, |h i j x| ≤ M)
    (hhlim : ∀ x i, Tendsto (fun j => h i j x) atTop (𝓝 (Sum.elim (a x) (b x) i)))
    (hext : ∀ x, spectralAmplitude (Sum.elim (a x) (b x)) = |v x|) (hs : ∀ j, 0 ≤ s j)
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) * μ.real {x | s j ≤ spectralAmplitude (fun i => h i j x)} /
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
  let f := fun j x => spectralAmplitude (fun i => h i j x)
  have hf (x : X) : Tendsto (fun j => f j x) atTop (𝓝 |v x|) := by
    rw [← hext x]
    exact (spectralAmplitude_continuous.tendsto _).comp
      (tendsto_pi_nhds.mpr (hhlim x))
  have hm (j : ℕ) : MeasurableSet {x | s j ≤ f j x} := by
    have hmeas : Measurable (fun x i => h i j x) := measurable_pi_lambda _ (fun i => hh i j)
    exact measurableSet_le measurable_const (spectralAmplitude_continuous.measurable.comp hmeas)
  exact near_sequence_rank_projector hk hl a b v hv hF hcont h₃ balance hmean hpos d s f h M
    hd hd₀ hd₁ hh (fun j => Eventually.of_forall (hM j)) (Eventually.of_forall hhlim)
    hf hs M (fun j x => spectralAmplitude_bound hk _ (hM j x)) hm near T hT hn e ha hb

end CYDistortion
