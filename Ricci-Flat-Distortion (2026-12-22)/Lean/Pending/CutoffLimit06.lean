module

public import Pending.LevelTransfer06
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Draft, not compiled. A two-parameter comparison for the local Kummer
problem. The comparison length and mixed pairing may depend on both the
cutoff index m and the degeneration index j. All limits in j are taken
with m fixed. No diagonal convergence hypothesis is used. -/

public section
open MeasureTheory Filter
open scoped Topology
namespace CYDistortion
set_option maxHeartbeats 950000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem cutoff_integrable_of_pos {g : X → ℝ} (h : 0 < ∫ x, g x ∂μ) :
    Integrable g μ := by
  by_contra hn
  exact h.ne' (integral_undef hn)

/-- Unit energy and a.e. nonnegativity suffice to choose a measurable
representative and to integrate the square distance to the constant one. -/
theorem cutoff_unit_regular {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (he : (∫ x, (f x)^2 ∂μ) = 1) :
    AEMeasurable f μ ∧ Integrable (fun x => (f x)^2) μ ∧
      Integrable (fun x => (f x-1)^2) μ := by
  have h₂ : Integrable (fun x => (f x)^2) μ :=
    cutoff_integrable_of_pos (by rw [he]; exact zero_lt_one)
  have hm : AEMeasurable f μ := by
    apply h₂.aemeasurable.sqrt.congr
    filter_upwards [hf] with x hx using Real.sqrt_sq hx
  refine ⟨hm,h₂,?_⟩
  have hdom := (h₂.add (integrable_const (1:ℝ))).const_mul 2
  apply hdom.mono'
  · exact ((hm.sub (aemeasurable_const (b := (1:ℝ)))).pow_const (2:ℕ)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    change ‖(f x-1)^2‖ ≤ 2*((f x)^2 + 1)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (f x+1)]

/-- Quantitative comparison at a single pair of indices. The difference
between the pointwise majorant and the target is exactly
(f - 2 z + 1)² + 4 (f z - w). The sign of z is immaterial. -/
theorem cutoff_square_bound {f z w : X → ℝ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (he : (∫ x, (f x)^2 ∂μ) = 1)
    (hmix : ∀ᵐ x ∂μ, w x ≤ f x * z x) (hw : 1 ≤ ∫ x, w x ∂μ)
    (hz : Integrable z μ) (hz₂ : Integrable (fun x => (z x)^2) μ) :
    (∫ x, (f x-1)^2 ∂μ) ≤ 4*((∫ x, (z x)^2 ∂μ) - ∫ x, z x ∂μ) := by
  obtain ⟨_,hf₂,hf₁⟩ := cutoff_unit_regular hf he
  have hw' : Integrable w μ := cutoff_integrable_of_pos (zero_lt_one.trans_le hw)
  have hc : Integrable (fun _ : X => (1:ℝ)) μ := integrable_const _
  have hD : Integrable (fun x => (z x)^2-z x) μ := hz₂.sub hz
  have hA : Integrable (fun x => 2*((f x)^2+1)) μ := (hf₂.add hc).const_mul 2
  have hB : Integrable (fun x => 4*((z x)^2-z x-w x)) μ := (hD.sub hw').const_mul 4
  have hbound : (∫ x, (f x-1)^2 ∂μ) ≤
      ∫ x, 2*((f x)^2 + 1) + 4*((z x)^2-z x-w x) ∂μ := by
    apply integral_mono_ae hf₁ (hA.add hB)
    filter_upwards [hmix] with x hx
    change (f x-1)^2 ≤ 2*((f x)^2 + 1) + 4*((z x)^2-z x-w x)
    nlinarith only [hx,sq_nonneg (f x-2*z x+1)]
  rw [integral_add hA hB,integral_const_mul,integral_const_mul,
    integral_add hf₂ hc,integral_sub hD hw',integral_sub hz₂ hz,
    integral_const,probReal_univ,one_smul,he] at hbound
  linarith only [hbound,hw]

/-- Choose a single cutoff with small limiting error, then pass sufficiently
far along the degeneration. Positive limiting moments give integrability
on the selected tail, so no uniform bound on the comparison lengths is needed. -/
theorem cutoff_L2_tendsto (f : ℕ → X → ℝ) (z w : ℕ → ℕ → X → ℝ) (a b : ℕ → ℝ)
    (hf : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) (he : ∀ j, (∫ x, (f j x)^2 ∂μ) = 1)
    (hmix : ∀ m j, ∀ᵐ x ∂μ, w m j x ≤ f j x * z m j x)
    (hw : ∀ m j, 1 ≤ ∫ x, w m j x ∂μ)
    (hz : ∀ m, Tendsto (fun j => ∫ x, z m j x ∂μ) atTop (𝓝 (a m)))
    (hz₂ : ∀ m, Tendsto (fun j => ∫ x, (z m j x)^2 ∂μ) atTop (𝓝 (b m)))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x, (f j x-1)^2 ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun j => hc.trans_le (integral_nonneg fun x => sq_nonneg _)
  · intro c hc
    have hlim : Tendsto (fun m => 4*(b m-a m)) atTop (𝓝 0) := by
      simpa only [sub_self,mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul (hb.sub ha)
    have ha₀ := (tendsto_order.mp ha).1 0 zero_lt_one
    have hb₀ := (tendsto_order.mp hb).1 0 zero_lt_one
    obtain ⟨m,ham,hbm,hm⟩ := (ha₀.and (hb₀.and ((tendsto_order.mp hlim).2 c hc))).exists
    have hfixed : Tendsto (fun j => 4*((∫ x, (z m j x)^2 ∂μ) - ∫ x, z m j x ∂μ))
        atTop (𝓝 (4*(b m-a m))) :=
      (tendsto_const_nhds (x := (4:ℝ))).mul ((hz₂ m).sub (hz m))
    filter_upwards [(tendsto_order.mp (hz m)).1 0 ham,
      (tendsto_order.mp (hz₂ m)).1 0 hbm,(tendsto_order.mp hfixed).2 c hm] with j h₁ h₂ hj
    exact (cutoff_square_bound (hf j) (he j) (hmix m j) (hw m j)
      (cutoff_integrable_of_pos h₁) (cutoff_integrable_of_pos h₂)).trans_lt hj

theorem levelCharge_congr_ae {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (s : ℝ) :
    levelCharge μ f s = levelCharge μ g s := by
  unfold levelCharge
  apply congrArg (fun r : ℝ => s^2 * r)
  apply measureReal_congr
  filter_upwards [hfg] with x hx
  change (s ≤ f x) = (s ≤ g x)
  rw [hx]

/-- A finite threshold estimate. Using a measurable representative in
transfer_level allows the original length to be specified only a.e. -/
theorem cutoff_level_bound {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (he : (∫ x, (f x)^2 ∂μ) = 1) {d : ℝ} (hd : 0 < d) :
    (1-d)^2 ≤ levelCharge μ f (1-d) +
      (1-d)^2 * ((∫ x, (f x-1)^2 ∂μ) / d^2) := by
  obtain ⟨hm,_,hi⟩ := cutoff_unit_regular hf he
  let g := hm.mk f
  have hg : Measurable g := hm.measurable_mk
  have hfg : f =ᵐ[μ] g := hm.ae_eq_mk
  have hsq : (fun x => (f x-1)^2) =ᵐ[μ] (fun x => (1-g x)^2) := by
    filter_upwards [hfg] with x hx
    change (f x-1)^2 = (1-g x)^2
    rw [hx,sub_sq_comm]
  have hl := levelCharge_congr_ae hfg.symm (1-d)
  have ht := transfer_level (μ := μ) (f := fun _ => 1) (g := g) (s := 1)
    zero_lt_one hd (measurable_const.sub hg) (hi.congr hsq)
  have hc : levelCharge μ (fun _ => 1) 1 = 1 := by simp [levelCharge,probReal_univ]
  simpa only [hc,mul_one,hl,← integral_congr_ae hsq] using ht

/-- Every fixed threshold below one can be used eventually. In particular,
the maximizing threshold need not exist and there is no exchange of limits. -/
theorem cutoff_Q_of_L2 (f : ℕ → X → ℝ) (Q : ℕ → ℝ)
    (hf : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) (he : ∀ j, (∫ x, (f j x)^2 ∂μ) = 1)
    (hlim : Tendsto (fun j => ∫ x, (f j x-1)^2 ∂μ) atTop (𝓝 0))
    (hupper : ∀ᶠ j in atTop, Q j ≤ 1)
    (hlower : ∀ s : ℝ, 0 < s → s < 1 →
      ∀ᶠ j in atTop, s^2 * μ.real {x | s ≤ f j x} ≤ Q j) :
    Tendsto Q atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    let d : ℝ := min ((1-c)/4) (1/2)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have hd₁ : d ≤ (1-c)/4 := min_le_left _ _
    have hd₂ : d ≤ 1/2 := min_le_right _ _
    have hgap : c < (1-d)^2 := by nlinarith [sq_nonneg d]
    have herr : Tendsto (fun j =>
        (1-d)^2 * ((∫ x, (f j x-1)^2 ∂μ) / d^2)) atTop (𝓝 0) := by
      simpa only [zero_div,mul_zero] using
        (tendsto_const_nhds (x := (1-d)^2)).mul (hlim.div_const (d^2))
    filter_upwards [hlower (1-d) (by linarith) (by linarith),
      (tendsto_order.mp herr).2 _ (sub_pos.mpr hgap)] with j hq hj
    change levelCharge μ (f j) (1-d) ≤ Q j at hq
    linarith only [cutoff_level_bound (hf j) (he j) hd,hq,hj]
  · intro c hc
    exact hupper.mono fun _ h => h.trans_lt hc

/-- Conditional scalar implication for the local boundary value. The pairing
bound and the two fixed-cutoff moment limits are geometric inputs. -/
theorem cutoff_boundary_limit (f : ℕ → X → ℝ) (z w : ℕ → ℕ → X → ℝ) (a b Q : ℕ → ℝ)
    (hf : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) (he : ∀ j, (∫ x, (f j x)^2 ∂μ) = 1)
    (hmix : ∀ m j, ∀ᵐ x ∂μ, w m j x ≤ f j x * z m j x)
    (hw : ∀ m j, 1 ≤ ∫ x, w m j x ∂μ)
    (hz : ∀ m, Tendsto (fun j => ∫ x, z m j x ∂μ) atTop (𝓝 (a m)))
    (hz₂ : ∀ m, Tendsto (fun j => ∫ x, (z m j x)^2 ∂μ) atTop (𝓝 (b m)))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hupper : ∀ j, Q j ≤ 1)
    (hlower : ∀ j, ∀ s : ℝ, 0 < s → s < 1 → s^2 * μ.real {x | s ≤ f j x} ≤ Q j) :
    Tendsto (fun j => ∫ x, (f j x-1)^2 ∂μ) atTop (𝓝 0) ∧ Tendsto Q atTop (𝓝 1) := by
  have h := cutoff_L2_tendsto f z w a b hf he hmix hw hz hz₂ ha hb
  exact ⟨h,cutoff_Q_of_L2 f Q hf he h (Eventually.of_forall hupper)
    (fun s hs hs' => Eventually.of_forall fun j => hlower j s hs hs')⟩

/-- The upper bound holds for every unit-energy competitor. -/
theorem cutoff_level_le_one {f : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (he : (∫ x, (f x)^2 ∂μ) = 1) {s : ℝ} (hs : 0 < s) :
    levelCharge μ f s ≤ 1 := by
  obtain ⟨hm,h₂,_⟩ := cutoff_unit_regular hf he
  let g := hm.mk f
  have hg : Measurable g := hm.measurable_mk
  have hfg : f =ᵐ[μ] g := hm.ae_eq_mk
  have hsq : (fun x => (f x)^2) =ᵐ[μ] (fun x => (g x)^2) := by
    filter_upwards [hfg] with x hx
    exact congrArg (fun r : ℝ => r^2) hx
  rw [levelCharge_congr_ae hfg s,← he,integral_congr_ae hsq]
  unfold levelCharge
  apply event_volume_budget (measurableSet_le measurable_const hg) (h₂.congr hsq)
    (fun x => sq_nonneg _)
  exact fun x hx => pow_le_pow_left₀ hs.le hx 2

/-- Squared weak L² score for an arbitrary family of normalized lengths. -/
@[expose] noncomputable def cutoffFamilyScore (μ : Measure X) (A : Set (X → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ g ∈ A, ∃ s : ℝ, 0 < s ∧ r = levelCharge μ g s}

@[expose] noncomputable def cutoffWeakScore (μ : Measure X) (f : X → ℝ) : ℝ :=
  cutoffFamilyScore μ {f}

theorem cutoff_family_bounds {A : Set (X → ℝ)} {f : X → ℝ} (hf : f ∈ A)
    (hA : ∀ g ∈ A, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1) :
    cutoffFamilyScore μ A ≤ 1 ∧
    ∀ s : ℝ, 0 < s → levelCharge μ f s ≤ cutoffFamilyScore μ A := by
  let S := {r : ℝ | ∃ g ∈ A, ∃ s : ℝ, 0 < s ∧ r = levelCharge μ g s}
  have hmem (s : ℝ) (hs : 0 < s) : levelCharge μ f s ∈ S := ⟨f,hf,s,hs,rfl⟩
  have hup : ∀ r ∈ S, r ≤ 1 := by
    rintro _ ⟨g,hg,s,hs,rfl⟩
    exact cutoff_level_le_one (hA g hg).1 (hA g hg).2 hs
  have hbd : BddAbove S := by
    refine ⟨1,?_⟩
    intro r hr
    exact hup r hr
  exact ⟨csSup_le ⟨_,hmem 1 zero_lt_one⟩ hup,fun s hs => le_csSup hbd (hmem s hs)⟩

/-- One distinguished sequence of cutoff comparisons forces saturation
for an entire moving family of normalized competitors. Neither a maximizer
nor any assumed inequalities for the supremum occur among the inputs. -/
theorem cutoff_family_limit (A : ℕ → Set (X → ℝ)) (f : ℕ → X → ℝ)
    (z w : ℕ → ℕ → X → ℝ) (a b : ℕ → ℝ)
    (hf : ∀ j, f j ∈ A j)
    (hA : ∀ j, ∀ g ∈ A j, (∀ᵐ x ∂μ, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μ) = 1)
    (hmix : ∀ m j, ∀ᵐ x ∂μ, w m j x ≤ f j x * z m j x)
    (hw : ∀ m j, 1 ≤ ∫ x, w m j x ∂μ)
    (hz : ∀ m, Tendsto (fun j => ∫ x, z m j x ∂μ) atTop (𝓝 (a m)))
    (hz₂ : ∀ m, Tendsto (fun j => ∫ x, (z m j x)^2 ∂μ) atTop (𝓝 (b m)))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x, (f j x-1)^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun j => cutoffFamilyScore μ (A j)) atTop (𝓝 1) := by
  have hbds (j : ℕ) := cutoff_family_bounds (hf j) (hA j)
  exact cutoff_boundary_limit f z w a b (fun j => cutoffFamilyScore μ (A j))
    (fun j => (hA j _ (hf j)).1) (fun j => (hA j _ (hf j)).2)
    hmix hw hz hz₂ ha hb (fun j => (hbds j).1) (fun j s hs _ => (hbds j).2 s hs)

theorem cutoff_weak_score_limit (f : ℕ → X → ℝ) (z w : ℕ → ℕ → X → ℝ) (a b : ℕ → ℝ)
    (hf : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) (he : ∀ j, (∫ x, (f j x)^2 ∂μ) = 1)
    (hmix : ∀ m j, ∀ᵐ x ∂μ, w m j x ≤ f j x * z m j x)
    (hw : ∀ m j, 1 ≤ ∫ x, w m j x ∂μ)
    (hz : ∀ m, Tendsto (fun j => ∫ x, z m j x ∂μ) atTop (𝓝 (a m)))
    (hz₂ : ∀ m, Tendsto (fun j => ∫ x, (z m j x)^2 ∂μ) atTop (𝓝 (b m)))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun j => cutoffWeakScore μ (f j)) atTop (𝓝 1) := by
  refine (cutoff_family_limit (μ := μ) (fun j => {f j}) f z w a b
    (fun j => Set.mem_singleton _) ?_ hmix hw hz hz₂ ha hb).2
  intro j g hg
  have hgf : g = f j := Set.mem_singleton_iff.mp hg
  rw [hgf]
  exact ⟨hf j,he j⟩

end CYDistortion
