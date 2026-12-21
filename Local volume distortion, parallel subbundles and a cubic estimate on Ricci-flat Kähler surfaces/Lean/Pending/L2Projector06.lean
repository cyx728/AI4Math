module
public import Pending.LevelTransfer06
public import Pending.SpectralEvents
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.ContinuousMap.Compact
import all TangentRigidity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Choose

/-! Only the scalar amplitudes are compared in L².
All block choices below are made in the continuous limiting spectrum.
Neither a bound on the moving amplitudes nor a limiting level is needed. -/
public section
open MeasureTheory Filter Module
open scoped Topology
namespace CYDistortion
set_option maxHeartbeats 2200000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
  [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- Unit integral of the dominating energy is enough. Cofinal levels force
the limiting amplitude to exhaust this energy before fixed-level rigidity
is applied. Both conclusions hold at every point. -/
theorem cofinal_levels_iff_constant_of_l2_budget (F : ℕ → X → ℝ) (g E : X → ℝ)
    (hg : Continuous g) (h₀ : ∀ x, 0 ≤ g x) (hE : Continuous E)
    (hpoint : ∀ x, (g x)^2 ≤ E x) (hunit : (∫ x, E x ∂μ) = 1)
    (hm : ∀ j, Measurable (fun x => F j x - g x))
    (hi : ∀ j, Integrable (fun x => (F j x - g x)^2) μ)
    (hlim : Tendsto (fun j => ∫ x, (F j x - g x)^2 ∂μ) atTop (𝓝 0)) :
    cofinalLevels μ F ↔ ∀ x, g x = 1 ∧ E x = 1 := by
  have ig : Integrable (fun x => (g x)^2) μ :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iE : Integrable E μ :=
    hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace E)
  rw [cofinal_levels_congr_L2 (F := F) (G := fun _ => g) hm hi hlim]
  constructor
  · intro h
    have meang : (∫ x, (g x)^2 ∂μ) = 1 := by
      refine le_antisymm ((integral_mono ig iE hpoint).trans_eq hunit) ?_
      apply le_of_not_gt
      intro hlt
      obtain ⟨_,_,s,hs,hlarge⟩ := h _ hlt 0
      have hbound : levelCharge μ g s ≤ ∫ x, (g x)^2 ∂μ :=
        event_volume_budget (E := {x | s ≤ g x}) (a := s^2)
          (isClosed_le continuous_const hg).measurableSet ig
          (fun x => sq_nonneg _) (fun x hx => pow_le_pow_left₀ hs.le hx 2)
      exact (not_lt.mpr hbound) hlarge
    have hg₁ := (fixed_levels_iff g hg h₀ ig meang).mp h
    have hle (x : X) : 1 ≤ E x := by
      simpa only [hg₁ x,one_pow] using hpoint x
    have hpos : 0 < ∫ x, E x ∂μ := zero_lt_one.trans_eq hunit.symm
    have heq : 1 * μ.real Set.univ = ∫ x, E x ∂μ := by
      rw [probReal_univ,one_mul,hunit]
    obtain ⟨_,hE₁⟩ := closed_event_budget_equality (E := Set.univ) (a := 1) isClosed_univ iE hE
      (fun x => zero_le_one.trans (hle x)) zero_lt_one (fun x _ => hle x) hpos heq
    exact fun x => ⟨hg₁ x,hE₁ x⟩
  · intro hall
    have hg₁ (x : X) : g x = 1 := (hall x).1
    have meang : (∫ x, (g x)^2 ∂μ) = 1 := by
      have hs : (fun x => (g x)^2) = E := by
        funext x
        rw [hg₁,one_pow,(hall x).2]
      rw [hs,hunit]
    exact (fixed_levels_iff g hg h₀ ig meang).mpr hg₁

/-- The observed amplitudes may come from a different representation of
the metric. Strong L² convergence to the normalized spectral amplitude and
cofinality suffice. The bijections e merely label the limiting eigenvalues.
No maximizing permutation, spectral gap or rank is assumed. -/
theorem l2_threshold_projector {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (F : ℕ → X → ℝ) (w : C(X, (Fin k ⊕ Fin l) → ℝ))
    (hzero : ∀ x, ∑ i, w x i = 0)
    (hunit : (∫ x, ∑ i, (w x i)^2 ∂μ) = 1)
    (hm : ∀ j, Measurable (fun x => F j x -
      Real.sqrt ((k:ℝ)+(k:ℝ)^2/l) * spectralAmplitude (w x)))
    (hi : ∀ j, Integrable (fun x => (F j x -
      Real.sqrt ((k:ℝ)+(k:ℝ)^2/l) * spectralAmplitude (w x))^2) μ)
    (hlim : Tendsto (fun j => ∫ x, (F j x -
      Real.sqrt ((k:ℝ)+(k:ℝ)^2/l) * spectralAmplitude (w x))^2 ∂μ) atTop (𝓝 0))
    (near : cofinalLevels μ F)
    {n : ℕ} {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [∀ x, FiniteDimensional ℂ (V x)] (T : ∀ x, Module.End ℂ (V x))
    (hT : ∀ x, (T x).IsSymmetric) (hn : ∀ x, finrank ℂ (V x) = n)
    (e : ∀ _ : X, (Fin k ⊕ Fin l) ≃ Fin n)
    (labels : ∀ x i, (hT x).eigenvalues (hn x) (e x i) = w x i) :
    ∃ t r u : ℝ, 0 < t ∧ r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      ∀ x, let P := rootProjector (T x) r u
           spectralAmplitude (w x) = t ∧
           (∀ i, (hT x).eigenvalues (hn x) i = r ∨ (hT x).eigenvalues (hn x) i = u) ∧
           finrank ℂ (LinearMap.range P) = k ∧
           LinearMap.range P = Module.End.eigenspace (T x) (r : ℂ) ∧
           ∀ z, P (P z) = P z := by
  classical
  let E := fun x => ∑ i, (w x i)^2
  let f := fun x => spectralAmplitude (w x)
  let K : ℝ := (k:ℝ) + (k:ℝ)^2/l
  let g := fun x => Real.sqrt K * f x
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hK : 0 < K := add_pos_of_pos_of_nonneg hk'
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hroot : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hcont (m : ℕ) : Continuous (fun x => ∑ i, (w x i)^m) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp w.continuous).pow m
  have hE : Continuous E := hcont 2
  have hI : Integrable E μ := hE.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace E)
  have hf : Continuous f := spectralAmplitude_continuous.comp w.continuous
  have hg : Continuous g := continuous_const.mul hf
  -- Only symmetric scalar sums will be integrated or differentiated.
  have pick (x : X) : ∃ σ : Equiv.Perm (Fin k ⊕ Fin l),
      f x = |(∑ i : Fin k, w x (σ (.inl i)))/(k:ℝ)| := by
    obtain ⟨σ,_,hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k ⊕ Fin l) => |(∑ i : Fin k, w x (σ (.inl i)))/(k:ℝ)|)
    exact ⟨σ,hσ⟩
  choose σ hσ using pick
  let a : X → Fin k → ℝ := fun x i => w x (σ x (.inl i))
  let b : X → Fin l → ℝ := fun x i => w x (σ x (.inr i))
  let v := fun x => (∑ i, a x i)/(k:ℝ)
  have hmean (x : X) : (∑ i, a x i) = (k:ℝ)*v x :=
    (mul_div_cancel₀ _ hk'.ne').symm
  have hv (x : X) : f x = |v x| := hσ x
  have hbalance (x : X) : (∑ i, a x i) + (∑ i, b x i) = 0 := by
    simpa only [a,b,Fintype.sum_sum_type] using (Equiv.sum_comp (σ x) (w x)).trans (hzero x)
  have hpowers (m : ℕ) (x : X) :
      (∑ i, (a x i)^m) + (∑ i, (b x i)^m) = ∑ i, (w x i)^m := by
    have hleft : (∑ i, (a x i)^m) + (∑ i, (b x i)^m) =
        ∑ i, (w x (σ x i))^m := by rw [Fintype.sum_sum_type] <;> rfl
    exact hleft.trans (Equiv.sum_comp (σ x) (fun i => (w x i)^m))
  have heq : tangentEnergy a b = E := funext (hpowers 2)
  have h₀ (x : X) : 0 ≤ g x := by
    change 0 ≤ Real.sqrt K * f x
    rw [hv]
    exact mul_nonneg hroot.le (abs_nonneg _)
  have hpoint (x : X) : (g x)^2 ≤ E x := by
    change (Real.sqrt K * f x)^2 ≤ E x
    rw [mul_pow,Real.sq_sqrt hK.le,← heq,hv]
    change ((k:ℝ) + (k:ℝ)^2/l) * |v x|^2 ≤ (∑ i, (a x i)^2) + (∑ i, (b x i)^2)
    apply tracefree_energy_threshold hk hl (a x) (b x) (abs_nonneg (v x)) (hbalance x)
    exact le_of_eq (by rw [hmean,abs_mul,abs_of_pos hk'])
  have hsat := (cofinal_levels_iff_constant_of_l2_budget (μ := μ) F g E hg h₀ hE
    hpoint hunit hm hi hlim).mp near
  let t := 1 / Real.sqrt K
  have ht : 0 < t := one_div_pos.mpr hroot
  have hft (x : X) : f x = t := by
    apply (eq_div_iff hroot.ne').mpr
    rw [mul_comm]
    exact (hsat x).1
  have hvc : Continuous (fun x => |v x|) := by
    rw [← show f = (fun x => |v x|) from funext hv]
    exact hf
  have hcub : Continuous (fun x => (∑ i, (a x i)^3) + (∑ i, (b x i)^3)) := by
    rw [funext (hpowers 3)]
    exact hcont 3
  have hpos : 0 < ∫ x, tangentEnergy a b x ∂μ := by
    rw [heq]
    exact zero_lt_one.trans_eq hunit.symm
  have hcost : (((k:ℝ) + (k:ℝ)^2/l)*t^2) * μ.real {x | t ≤ |v x|} =
      ∫ x, tangentEnergy a b x ∂μ := by
    have hevent : {x | t ≤ |v x|} = Set.univ := Set.eq_univ_of_forall fun x =>
      show t ≤ |v x| from ((hft x).symm.trans (hv x)).le
    have hevery : E = fun _ => (1:ℝ) := funext fun x => (hsat x).2
    rw [hevent,probReal_univ,mul_one,heq,hevery,integral_const,probReal_univ,one_smul]
    change K * (1 / Real.sqrt K)^2 = 1
    rw [div_pow,one_pow,Real.sq_sqrt hK.le,← mul_div_assoc,mul_one,div_self hK.ne']
  obtain ⟨r,u,hru,hr,hu,hall⟩ := global_two_value_spectrum hk hl ht a b v hvc
    (heq.symm ▸ hI) (heq.symm ▸ hE) hcub hbalance hmean hpos hcost
  refine ⟨t,r,u,ht,hru,hr,hu,fun x => ?_⟩
  let ex := (σ x).trans (e x)
  have ha (i : Fin k) : (hT x).eigenvalues (hn x) (ex (.inl i)) = a x i := labels x _
  have hb (j : Fin l) : (hT x).eigenvalues (hn x) (ex (.inr j)) = b x j := labels x _
  have hlabels : ∀ i, (hT x).eigenvalues (hn x) i = r ∨ (hT x).eigenvalues (hn x) i = u := by
    intro i
    obtain ⟨j,rfl⟩ := ex.surjective i
    rcases hall x with ⟨h₁,h₂⟩|⟨_,h₁,h₂⟩
    · cases j with
      | inl i => exact Or.inl ((ha i).trans (h₁ i))
      | inr j => exact Or.inr ((hb j).trans (h₂ j))
    · cases j with
      | inl i => exact Or.inr ((ha i).trans (h₁ i))
      | inr j => exact Or.inl ((hb j).trans (h₂ j))
  have pp := projector_exact_range (hT x) (hn x) hru hlabels
  refine ⟨hft x,hlabels,?_,pp⟩
  rw [pp.1]
  rcases hall x with ⟨h₁,h₂⟩|⟨hkl,h₁,h₂⟩
  · exact eigenspace_rank_of_blocks (hT x) (hn x) ex hru
      (fun i => (ha i).trans (h₁ i)) (fun j => (hb j).trans (h₂ j))
  · exact (eigenspace_rank_of_blocks (hT x) (hn x)
      ((Equiv.sumComm (Fin l) (Fin k)).trans ex) hru
      (fun j => (hb j).trans (h₂ j)) (fun i => (ha i).trans (h₁ i))).trans hkl.symm

end CYDistortion
