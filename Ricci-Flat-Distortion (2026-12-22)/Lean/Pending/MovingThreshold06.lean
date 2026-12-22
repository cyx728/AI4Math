module
public import Pending.SpectralEvents
import all TangentRigidity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Full-sequence rigidity with arbitrary moving thresholds. The finite maximizer
at each point is selected only AFTER taking the integrated spectral limit,
so no regularity of a field of permutations is needed. -/

public section
open MeasureTheory Filter Module
open scoped Topology
namespace CYDistortion
set_option maxHeartbeats 1800000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [TopologicalSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- If the local quadratic energy controls the squared limiting amplitude,
every cluster threshold equals the amplitude at any fixed point. Both the
scaled thresholds and the event volumes therefore converge on the full
sequence, even if the limiting level set has positive mass. -/
theorem moving_threshold_saturation {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (p : X) (E g : X → ℝ) (hE : Continuous E) (hg : Continuous g)
    (hI : Integrable E μ) (hp : 0 < ∫ x, E x ∂μ)
    (hpoint : ∀ x, ((k:ℝ) + (k:ℝ)^2/l) * (g x)^2 ≤ E x)
    (d s budget : ℕ → ℝ) (f : ℕ → X → ℝ) (R : ℝ)
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hs : ∀ j, 0 ≤ s j) (hR : ∀ j x, f j x ≤ R)
    (hb : Tendsto budget atTop (𝓝 ((∫ x, E x ∂μ)/8)))
    (hf : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hm : ∀ j, MeasurableSet {x | s j ≤ f j x})
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) * μ.real {x | s j ≤ f j x} /
        budget j) atTop (𝓝 1)) :
    0 < g p ∧ Tendsto s atTop (𝓝 (g p)) ∧
      Tendsto (fun j => μ.real {x | s j ≤ f j x}) atTop (𝓝 (μ.real Set.univ)) ∧
      ∀ x, g x = g p ∧ E x = ((k:ℝ) + (k:ℝ)^2/l) * (g p)^2 := by
  let K : ℝ := (k:ℝ) + (k:ℝ)^2/l
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hK : 0 < K := by unfold K; positivity
  have hpos : 0 < (∫ x, E x ∂μ)/8 := div_pos hp (by norm_num)
  have h0 (x : X) : 0 ≤ E x := (mul_nonneg hK.le (sq_nonneg (g x))).trans (hpoint x)
  have every (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ ms : ℕ → ℕ,
        Tendsto (fun j => s (ns (ms j))) atTop (𝓝 (g p)) ∧
        Tendsto (fun j => μ.real {x | s (ns (ms j)) ≤ f (ns (ms j)) x})
          atTop (𝓝 (μ.real Set.univ)) ∧
        0 < g p ∧ ∀ x, g x = g p ∧ E x = K * (g p)^2 := by
    obtain ⟨t,ht,ms,hms,hlim⟩ := positive_threshold_subsequence
      (μ := μ) (k := k) (d := d ∘ ns) (s := s ∘ ns) (f := f ∘ ns)
      (budget := budget ∘ ns) hl (hd.comp hns) (fun j => hd₀ _)
      (fun j => hs _) (fun j => hR _) (hb.comp hns) hpos (near.comp hns)
    let ψ := ns ∘ ms
    have hψ : Tendsto ψ atTop atTop := hns.comp hms.tendsto_atTop
    have hc := profile_quotient_limit (k := k) hl (d ∘ ψ) (s ∘ ψ)
      (hd.comp hψ) (fun j => hd₀ _) hlim
    have hc₀ : 0 < K*t^2/8 := by positivity
    obtain ⟨hmass,hlow⟩ := near_ratio_closed_limit (μ := μ)
      (f := f ∘ ψ) (g := g) (s := s ∘ ψ) hc hc₀ (hb.comp hψ) hpos
      (fun x => (hf x).comp hψ) hlim (fun j => hm _) (near.comp hψ)
    have hclosed : IsClosed {x | t ≤ g x} := isClosed_le continuous_const hg
    have hbound : ∀ x ∈ {x | t ≤ g x}, K*t^2 ≤ E x := by
      intro x hx
      change t ≤ g x at hx
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hx 2) hK.le).trans (hpoint x)
    have heq : K*t^2 * μ.real {x | t ≤ g x} = ∫ x, E x ∂μ := by
      apply le_antisymm (event_volume_budget hclosed.measurableSet hI h0 hbound)
      change (∫ x, E x ∂μ)/8 ≤ K*t^2/8 * μ.real {x | t ≤ g x} at hlow
      linarith only [hlow]
    obtain ⟨hall,hconst⟩ := closed_event_budget_equality hclosed hI hE h0
      (mul_pos hK (sq_pos_of_pos ht)) hbound hp heq
    have hgt (x : X) : g x = t := by
      have hx : x ∈ {y | t ≤ g y} := by rw [hall]; exact Set.mem_univ x
      change t ≤ g x at hx
      have he : (g x)^2 ≤ t^2 :=
        le_of_mul_le_mul_left ((hpoint x).trans_eq (hconst x)) hK
      exact le_antisymm ((sq_le_sq₀ (ht.le.trans hx) ht.le).mp he) hx
    rw [hall] at heq
    have hfrac : ((∫ x, E x ∂μ)/8)/(K*t^2/8) = μ.real Set.univ := by
      rw [div_eq_iff hc₀.ne',← heq]
      ring
    refine ⟨ms,?_,?_,?_,?_⟩
    · rw [hgt p]
      exact hlim
    · rw [← hfrac]
      exact hmass
    · rwa [hgt p]
    · intro x
      rw [hgt x,hgt p]
      exact ⟨rfl,hconst x⟩
  obtain ⟨_,_,_,hgp,hall⟩ := every id tendsto_id
  refine ⟨hgp,tendsto_of_subseq_tendsto ?_,tendsto_of_subseq_tendsto ?_,hall⟩
  · intro ns hns
    obtain ⟨ms,hm',_⟩ := every ns hns
    exact ⟨ms,hm'⟩
  · intro ns hns
    obtain ⟨ms,_,hm',_⟩ := every ns hns
    exact ⟨ms,hm'⟩

section Spectra
variable [CompactSpace X]

/-- Uniform convergence on the compact manifold supplies one bound on all
labels. The separation only has to be small on a tail. -/
theorem continuous_spectral_budget {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (d : ℕ → ℝ)
    (h : ℕ → C(X, ι → ℝ)) (w : C(X, ι → ℝ))
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0)
    (hw : Tendsto h atTop (𝓝 w)) :
    (∃ M : ℝ, ∀ j x i, |h j x i| ≤ M) ∧
    Tendsto (fun j => ∫ x, midpointQuotient (d j) (h j x) ∂μ)
      atTop (𝓝 ((∫ x, ∑ i, (w x i)^2 ∂μ)/8)) := by
  obtain ⟨M,hM⟩ := hw.norm.bddAbove_range
  have hbound (j : ℕ) (x : X) (i : ι) : |h j x i| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (((h j).norm_coe_le_norm x).trans
      (hM (Set.mem_range_self j)))
  refine ⟨⟨M,hbound⟩,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hd.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)))
  apply (tendsto_add_atTop_iff_nat N).mp
  have heval (x : X) : Tendsto (fun j => h (j+N) x) atTop (𝓝 (w x)) :=
    ((continuous_eval_const x).tendsto w).comp (hw.comp (tendsto_add_atTop_nat N))
  exact integrated_midpoint_quadratic_limit (μ := μ) (fun j => d (j+N))
    (fun i j x => h (j+N) x i) (fun i x => w x i) M
    (hd.comp (tendsto_add_atTop_nat N)) (fun j => hd₀ _)
    (fun j => (hN _ (Nat.le_add_left N j)).le)
    (fun i j => ((continuous_apply i).comp (h (j+N)).continuous).measurable)
    (fun j => Eventually.of_forall (hbound _))
    (Eventually.of_forall fun x i => ((continuous_apply i).tendsto _).comp (heval x))

/-- No prescribed extremal block, nonzero energy, uniform bound, positivity of
the threshold limit, or convergence of the observed volumes is an input.
The label bijection e relates the limiting spectra to the tangent
endomorphism, independently of any maximizing k-plane. -/
theorem moving_threshold_projector {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (d s : ℕ → ℝ) (h : ℕ → C(X, (Fin k ⊕ Fin l) → ℝ))
    (w : C(X, (Fin k ⊕ Fin l) → ℝ))
    (hd : Tendsto d atTop (𝓝 0)) (hd₀ : ∀ j, d j ≠ 0) (hs : ∀ j, 0 ≤ s j)
    (hw : Tendsto h atTop (𝓝 w)) (hbal : ∀ j x, ∑ i, h j x i = 0)
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) *
        μ.real {x | s j ≤ spectralAmplitude (h j x)} /
        (∫ x, midpointQuotient (d j) (h j x) ∂μ)) atTop (𝓝 1))
    {n : ℕ} {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [∀ x, FiniteDimensional ℂ (V x)] (T : ∀ x, Module.End ℂ (V x))
    (hT : ∀ x, (T x).IsSymmetric) (hn : ∀ x, finrank ℂ (V x) = n)
    (e : ∀ _ : X, (Fin k ⊕ Fin l) ≃ Fin n)
    (labels : ∀ x i, (hT x).eigenvalues (hn x) (e x i) = w x i)
    (hne : ∃ x, T x ≠ 0) :
    ∃ t r u : ℝ, 0 < t ∧ r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      Tendsto s atTop (𝓝 t) ∧
      Tendsto (fun j => μ.real {x | s j ≤ spectralAmplitude (h j x)})
        atTop (𝓝 (μ.real Set.univ)) ∧
      ∀ x, let P := rootProjector (T x) r u
           spectralAmplitude (w x) = t ∧
           (∀ i, (hT x).eigenvalues (hn x) i = r ∨ (hT x).eigenvalues (hn x) i = u) ∧
           finrank ℂ (LinearMap.range P) = k ∧
           LinearMap.range P = Module.End.eigenspace (T x) (r : ℂ) ∧
           ∀ z, P (P z) = P z := by
  classical
  obtain ⟨p,hp⟩ := hne
  let E := fun x => ∑ i, (w x i)^2
  let g := fun x => spectralAmplitude (w x)
  let f := fun j x => spectralAmplitude (h j x)
  have hcont (m : ℕ) : Continuous (fun x => ∑ i, (w x i)^m) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp w.continuous).pow m
  have hE : Continuous E := hcont 2
  have hI : Integrable E μ := hE.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace E)
  have hpos : 0 < ∫ x, E x ∂μ := by
    have he : ∃ i, w p i ≠ 0 := by
      by_contra! hz
      apply hp
      apply ((hT p).eigenvectorBasis (hn p)).toBasis.ext
      intro i
      obtain ⟨j,rfl⟩ := (e p).surjective i
      simp [(hT p).apply_eigenvectorBasis (hn p), labels, hz]
    obtain ⟨i,hi⟩ := he
    have hp' : 0 < E p := (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (f := fun j => (w p j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    exact integral_pos_of_integrable_nonneg_nonzero hE hI
      (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) hp'.ne'
  have hg : Continuous g := spectralAmplitude_continuous.comp w.continuous
  have heval (x : X) : Tendsto (fun j => h j x) atTop (𝓝 (w x)) :=
    ((continuous_eval_const x).tendsto w).comp hw
  have hf (x : X) : Tendsto (fun j => f j x) atTop (𝓝 (g x)) :=
    (spectralAmplitude_continuous.tendsto _).comp (heval x)
  have hm (j : ℕ) : MeasurableSet {x | s j ≤ f j x} :=
    (isClosed_le continuous_const
      (spectralAmplitude_continuous.comp (h j).continuous)).measurableSet
  have hzero (x : X) : ∑ i, w x i = 0 := by
    have hsum : Tendsto (fun j => ∑ i, h j x i) atTop (𝓝 (∑ i, w x i)) :=
      tendsto_finsetSum _ (fun i _ => ((continuous_apply i).tendsto _).comp (heval x))
    simp_rw [hbal] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  -- The choice is used only in the limit. All global statistics below are
  -- invariant under it, and every integral on the sequence keeps its labels.
  have pick (x : X) : ∃ σ : Equiv.Perm (Fin k ⊕ Fin l),
      g x = |(∑ i : Fin k, w x (σ (.inl i)))/(k:ℝ)| := by
    obtain ⟨σ,_,hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k ⊕ Fin l) => |(∑ i : Fin k, w x (σ (.inl i)))/(k:ℝ)|)
    exact ⟨σ,hσ⟩
  choose σ hσ using pick
  let a : X → Fin k → ℝ := fun x i => w x (σ x (.inl i))
  let b : X → Fin l → ℝ := fun x i => w x (σ x (.inr i))
  let v := fun x => (∑ i, a x i)/(k:ℝ)
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hmean (x : X) : (∑ i, a x i) = (k:ℝ)*v x :=
    (mul_div_cancel₀ _ hk'.ne').symm
  have hv (x : X) : g x = |v x| := hσ x
  have hbalance (x : X) : (∑ i, a x i) + (∑ i, b x i) = 0 := by
    simpa only [a,b,Fintype.sum_sum_type] using (Equiv.sum_comp (σ x) (w x)).trans (hzero x)
  have hpowers (m : ℕ) (x : X) :
      (∑ i, (a x i)^m) + (∑ i, (b x i)^m) = ∑ i, (w x i)^m := by
    have hleft : (∑ i, (a x i)^m) + (∑ i, (b x i)^m) =
        ∑ i, (w x (σ x i))^m := by rw [Fintype.sum_sum_type] <;> rfl
    exact hleft.trans (Equiv.sum_comp (σ x) (fun i => (w x i)^m))
  have heq : tangentEnergy a b = E := funext (hpowers 2)
  have hpoint (x : X) : ((k:ℝ) + (k:ℝ)^2/l)*(g x)^2 ≤ E x := by
    rw [← heq,hv]
    change ((k:ℝ) + (k:ℝ)^2/l) * |v x|^2 ≤ (∑ i, (a x i)^2) + (∑ i, (b x i)^2)
    apply tracefree_energy_threshold hk hl (a x) (b x) (abs_nonneg (v x)) (hbalance x)
    exact le_of_eq (by rw [hmean,abs_mul,abs_of_pos hk'])
  obtain ⟨⟨M,hM⟩,hb⟩ := continuous_spectral_budget μ d h w hd hd₀ hw
  have hR (j x) : f j x ≤ M := spectralAmplitude_bound hk _ (hM j x)
  let budget := fun j => ∫ x, midpointQuotient (d j) (h j x) ∂μ
  obtain ⟨ht,hlim,hmass,hsat⟩ := moving_threshold_saturation hk hl p E g hE hg hI hpos
    hpoint d s budget f M hd hd₀ hs hR hb hf hm near
  have hvc : Continuous (fun x => |v x|) := by
    rw [← show g = (fun x => |v x|) from funext hv]
    exact hg
  have hcub : Continuous (fun x => (∑ i, (a x i)^3) + (∑ i, (b x i)^3)) := by
    rw [funext (hpowers 3)]
    exact hcont 3
  have hcost : (((k:ℝ) + (k:ℝ)^2/l)*(g p)^2) * μ.real {x | g p ≤ |v x|} =
      ∫ x, tangentEnergy a b x ∂μ := by
    have hevent : {x | g p ≤ |v x|} = Set.univ := Set.eq_univ_of_forall fun x =>
      show g p ≤ |v x| from ((hsat x).1.symm.trans (hv x)).le
    have hconst : E = (fun _ : X => ((k:ℝ) + (k:ℝ)^2/l)*(g p)^2) :=
      funext fun x => (hsat x).2
    rw [hevent,heq,hconst,integral_const,smul_eq_mul,mul_comm]
  obtain ⟨r,u,hru,hr,hu,hall⟩ := global_two_value_spectrum hk hl ht a b v hvc
    (heq.symm ▸ hI) (heq.symm ▸ hE) hcub hbalance hmean (heq.symm ▸ hpos) hcost
  refine ⟨g p,r,u,ht,hru,hr,hu,hlim,hmass,fun x => ?_⟩
  let ex := (σ x).trans (e x)
  have ha (i : Fin k) : (hT x).eigenvalues (hn x) (ex (.inl i)) = a x i := labels x _
  have hb' (i : Fin l) : (hT x).eigenvalues (hn x) (ex (.inr i)) = b x i := labels x _
  have hlabels : ∀ i, (hT x).eigenvalues (hn x) i = r ∨ (hT x).eigenvalues (hn x) i = u := by
    intro i
    obtain ⟨j,rfl⟩ := ex.surjective i
    rcases hall x with ⟨h₁,h₂⟩|⟨_,h₁,h₂⟩ <;> cases j <;> simp [ha,hb',h₁,h₂]
  have pp := projector_exact_range (hT x) (hn x) hru hlabels
  refine ⟨(hsat x).1,hlabels,?_,pp⟩
  rw [pp.1]
  rcases hall x with ⟨h₁,h₂⟩|⟨hkl,h₁,h₂⟩
  · exact eigenspace_rank_of_blocks (hT x) (hn x) ex hru
      (fun i => (ha i).trans (h₁ i)) (fun j => (hb' j).trans (h₂ j))
  · exact (eigenspace_rank_of_blocks (hT x) (hn x)
      ((Equiv.sumComm (Fin l) (Fin k)).trans ex) hru
      (fun j => (hb' j).trans (h₂ j)) (fun i => (ha i).trans (h₁ i))).trans hkl.symm

end Spectra
end CYDistortion
