module
public import Pending.CutoffLimit06
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Choose

/-! Compactness is only required of the limiting normalized lengths. -/
public section
open MeasureTheory Filter
open scoped Topology
namespace CYDistortion

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

@[expose] def profileFunctions (K : Set C(X,ℝ)) : Set (X → ℝ) :=
  (fun f : C(X,ℝ) => (f : X → ℝ)) '' K

@[expose] def unitProfiles (μ : Measure X) (K : Set C(X,ℝ)) : Prop :=
  ∀ g ∈ K, (∀ x, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1

theorem unitProfiles.to_family {K : Set C(X,ℝ)} (h : unitProfiles μ K) :
    ∀ g ∈ profileFunctions K, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1 := by
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨Eventually.of_forall (h g hg).1,(h g hg).2⟩

theorem uniform_to_square {f : ℕ → C(X,ℝ)} {g : C(X,ℝ)}
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => ∫ x, (f j x - g x)^2 ∂μ) atTop (𝓝 0) := by
  have hz : Tendsto (fun j => ‖f j-g‖^2) atTop (𝓝 0) := by
    simpa using ((hf.sub (tendsto_const_nhds (x := g))).norm.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro j
  have hi : Integrable (fun x => (f j x-g x)^2) μ :=
    (((f j).continuous.sub g.continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : (∫ _ : X, ‖f j-g‖^2 ∂μ) = ‖f j-g‖^2 := by
    rw [integral_const,probReal_univ,one_smul]
  refine le_trans (integral_mono hi (integrable_const _) ?_) hc.le
  intro x
  have ht := pow_le_pow_left₀ (norm_nonneg _) ((f j-g).norm_coe_le_norm x) 2
  change ‖f j x-g x‖^2 ≤ ‖f j-g‖^2 at ht
  rw [Real.norm_eq_abs,sq_abs] at ht
  exact ht

variable [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- The supremum over a nonempty compact family and all positive thresholds
is one exactly when the family contains the constant length one. -/
theorem compact_profile_score_eq_one {K : Set C(X,ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (h : unitProfiles μ K) :
    cutoffFamilyScore μ (profileFunctions K) = 1 ↔ ∃ g ∈ K, ∀ x, g x = 1 := by
  constructor
  · intro he
    obtain ⟨t,_,ht,hlim⟩ := exists_seq_strictMono_tendsto (1:ℝ)
    have pick (j : ℕ) : ∃ g ∈ K, ∃ s : ℝ, 0 < s ∧ t j < levelCharge μ g s := by
      by_contra hno
      obtain ⟨g,hg⟩ := hne
      have hm : (g : X → ℝ) ∈ profileFunctions K := ⟨g,hg,rfl⟩
      have hu : cutoffFamilyScore μ (profileFunctions K) ≤ t j := by
        apply csSup_le
        · exact ⟨_,g,hm,1,zero_lt_one,rfl⟩
        · rintro _ ⟨_,⟨a,ha,rfl⟩,s,hs,rfl⟩
          exact le_of_not_gt fun hl => hno ⟨a,ha,s,hs,hl⟩
      rw [he] at hu
      exact (not_lt.mpr hu) (ht j)
    choose f hf s hs hlarge using pick
    obtain ⟨g,hg,φ,hφ,hconv⟩ := hK.tendsto_subseq hf
    let F := fun j x => f (φ j) x
    have hco : cofinalLevels μ F := by
      intro q hq N
      obtain ⟨j,hj,hN⟩ := (((tendsto_order.mp (hlim.comp hφ.tendsto_atTop)).1 q hq).and
        (eventually_ge_atTop N)).exists
      exact ⟨j,hN,s (φ j),hs _,hj.trans (hlarge _)⟩
    have hi (j : ℕ) := ((f (φ j)).continuous.sub g.continuous).pow 2
    have hfix : cofinalLevels μ (fun _ => (g : X → ℝ)) :=
      cofinal_transfer (F := F) (G := fun _ => g)
        (fun j => ((f (φ j)).continuous.sub g.continuous).measurable)
        (fun j => (hi j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (uniform_to_square hconv) hco
    exact ⟨g,hg,(fixed_levels_iff g g.continuous (h g hg).1
      ((g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h g hg).2).mp hfix⟩
  · rintro ⟨g,hg,hg₁⟩
    have hm : (g : X → ℝ) ∈ profileFunctions K := ⟨g,hg,rfl⟩
    obtain ⟨hu,hl⟩ := cutoff_family_bounds hm h.to_family
    apply le_antisymm hu
    simpa [levelCharge,hg₁,probReal_univ] using hl 1 zero_lt_one

end CYDistortion
