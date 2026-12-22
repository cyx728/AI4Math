module

public import SpectralSign
public import OptimalLimit
import all IntegratedLimit
import all TangentRigidity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
open MeasureTheory Filter Matrix
open scoped Topology
namespace CYDistortion

/-- Extremal profile for the rescaled logarithmic threshold. -/
@[expose] noncomputable def profileDirection (k l : ℕ) (s : ℝ) : Fin k ⊕ Fin l → ℝ :=
  Sum.elim (fun _ => s) (fun _ => -((k : ℝ)*s/l))

theorem profile_quotient_limit {k l : ℕ} (hl : 0 < l)
    (d s : ℕ → ℝ) {t : ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hd₀ : ∀ j, d j ≠ 0) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun j => midpointQuotient (d j) (profileDirection k l (s j))) atTop
      (𝓝 ((((k : ℝ) + (k : ℝ)^2/l)*t^2)/8)) := by
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hh (i : Fin k ⊕ Fin l) :
      Tendsto (fun j => profileDirection k l (s j) i) atTop (𝓝 (profileDirection k l t i)) := by
    cases i with
    | inl _ => exact hs
    | inr _ => exact ((tendsto_const_nhds.mul hs).div_const (l : ℝ)).neg
  have he : (∑ i, (profileDirection k l t i)^2) = ((k : ℝ) + (k : ℝ)^2/l)*t^2 := by
    simp [Fintype.sum_sum_type, profileDirection]
    field_simp
  rw [← he]
  exact midpoint_quadratic_limit d (fun i j => profileDirection k l (s j) i)
    (profileDirection k l t) hd hd₀ hh

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Near saturation determines the moving mass. In particular no convergence of
the masses, or measure zero at the limiting level, is needed as input. -/
theorem near_ratio_closed_limit {cost budget : ℕ → ℝ} {c b : ℝ}
    {f : ℕ → X → ℝ} {g : X → ℝ} {s : ℕ → ℝ} {t : ℝ}
    (hc : Tendsto cost atTop (𝓝 c)) (hc₀ : 0 < c)
    (hb : Tendsto budget atTop (𝓝 b)) (hb₀ : 0 < b)
    (hf : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) (hs : Tendsto s atTop (𝓝 t))
    (hm : ∀ j, MeasurableSet {x | s j ≤ f j x})
    (near : Tendsto (fun j => cost j * μ.real {x | s j ≤ f j x} / budget j) atTop (𝓝 1)) :
    Tendsto (fun j => μ.real {x | s j ≤ f j x}) atTop (𝓝 (b/c)) ∧
    b ≤ c * μ.real {x | t ≤ g x} := by
  have hp : Tendsto (fun j => μ.real {x | s j ≤ f j x}) atTop (𝓝 (b/c)) := by
    have h := (near.mul hb).div hc hc₀.ne'
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [hc.eventually_ne hc₀.ne', hb.eventually_ne hb₀.ne'] with j hj hj'
    dsimp
    rw [div_mul_cancel₀ _ hj', mul_div_cancel_left₀ _ hj]
  refine ⟨hp, ?_⟩
  rw [mul_comm, ← div_le_iff₀ hc₀]
  by_contra! hbad
  obtain ⟨q,hq,hq'⟩ := exists_between hbad
  have hex : ∀ x ∉ {x | t ≤ g x}, ∀ᶠ j in atTop, x ∉ {x | s j ≤ f j x} := by
    intro x hx
    change ¬t ≤ g x at hx
    filter_upwards [(hf x).eventually_lt hs (lt_of_not_ge hx)] with j hj
    exact not_le.mpr hj
  have hless := eventually_event_volume_lt (μ := μ) hm hex hq
  obtain ⟨j,h₁,h₂⟩ := (hless.and ((tendsto_order.mp hp).1 q hq')).exists
  exact lt_asymm h₁ h₂

variable [TopologicalSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- From rescaled logarithmic spectra to a global pair of roots. The near
ratio uses products of coshes and their actual integrals on the sequence. -/
theorem near_ratio_global_spectrum {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {t : ℝ} (ht : 0 < t) (a : X → Fin k → ℝ) (b : X → Fin l → ℝ) (v : X → ℝ)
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
    (hf : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 |v x|)) (hs : Tendsto s atTop (𝓝 t))
    (hm : ∀ j, MeasurableSet {x | s j ≤ f j x})
    (near : Tendsto (fun j =>
      midpointQuotient (d j) (profileDirection k l (s j)) * μ.real {x | s j ≤ f j x} /
        (∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ)) atTop (𝓝 1)) :
    ∃ r u : ℝ, r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      ∀ x, ((∀ i, a x i = r) ∧ (∀ j, b x j = u)) ∨
        (k = l ∧ (∀ i, a x i = u) ∧ (∀ j, b x j = r)) := by
  have hc := profile_quotient_limit (k := k) hl d s hd hd₀ hs
  have hb := integrated_midpoint_quadratic_limit (μ := μ) d h
    (fun i x => Sum.elim (a x) (b x) i) M hd hd₀ hd₁ hh hM hhlim
  have he (x : X) : (∑ i, (Sum.elim (a x) (b x) i)^2) = tangentEnergy a b x := by
    simp [Fintype.sum_sum_type, tangentEnergy]
  simp_rw [he] at hb
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hlow := (near_ratio_closed_limit hc (by positivity) hb
    (div_pos hpos (by norm_num)) hf hs hm near).2
  apply global_two_value_spectrum hk hl ht a b v hv hF hcont h₃ balance hmean hpos
  apply le_antisymm _ (by linarith only [hlow])
  apply event_volume_budget (isClosed_le continuous_const hv).measurableSet hF
  · intro x
    exact add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  · intro x hx
    apply tracefree_energy_threshold hk hl (a x) (b x) ht.le (balance x)
    rw [hmean x, abs_mul, abs_of_pos hk']
    exact mul_le_mul_of_nonneg_left hx hk'.le

end CYDistortion
