module
public import Best09
import Mathlib.Tactic.FieldSimp
import all TangentDeformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open Filter MeasureTheory Bundle
open scoped Topology Manifold Bundle
namespace CYDistortion
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 3500000

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [CompactSpace M] [Nonempty M]
  [IsManifold 𝓘(ℝ,F) 2 M] [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,F) 1 F (fun x : M => TangentSpace 𝓘(ℝ,F) x)]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, FiniteDimensional ℂ (V p)]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

local notation "TR" => TangentSpace 𝓘(ℝ,F) (M := M)
local notation "VecDiff" => MDifferentiableAt 𝓘(ℝ,F) (ModelWithCorners.tangent 𝓘(ℝ,F))
attribute [local instance] real_plane_projectable


open Secant
variable [OpensMeasurableSpace M] [PreconnectedSpace M] [μ.IsOpenPosMeasure]


variable {e : ∀ p, TangentSpace 𝓘(ℝ,F) (M := M) p ≃ₗ[ℝ] V p} {J : (p : M) → TangentSpace 𝓘(ℝ,F) (M := M) p →L[ℝ] TangentSpace 𝓘(ℝ,F) (M := M) p}
    {d : ℝ} {A H : LineForm V} {q : C(M,ℝ)}


@[expose] noncomputable def profileQ (e : ∀ p, TR p ≃ₗ[ℝ] V p)
    (J : (p : M) → TR p →L[ℝ] TR p) : ℝ :=
  cutoffFamilyScore μ (profileFunctions (primitiveProfiles μ e J))

theorem profile_level (hq : q ∈ primitiveProfiles μ e J) {s : ℝ} (hs : 0 < s) :
    levelCharge μ q s ≤ profileQ μ e J := by
  have hq' : (q : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨q,hq,rfl⟩
  exact (cutoff_family_bounds hq' (primitive_unit μ e J).to_family).2 s hs

theorem event_upper_finite (h : ClosedComparison μ e J d A H q)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hb' : b < 1) :
    (1-b)^2*(c*μ.real (lineEventAt e A (stretchRoot c))/d) ≤
    profileQ μ e J + (1-b)^2*((4*d*‖q‖^2)/b^2) := by
  obtain ⟨⟨p⟩,hq⟩ := ClosedComparison.periods μ h
  let a : C(M,ℝ) := A.t - 1
  let g := fun x => Real.sqrt (a x/d)
  let s := Real.sqrt (c/d)
  have hd := p.pos
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hc hd)
  have hc' : Continuous (fun x => g x-q x) :=
    (a.continuous.div_const d).sqrt.sub q.continuous
  have hi : Integrable (fun x => (g x - q x)^2) μ :=
    (hc'.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := transfer_level (μ := μ) (f := g) (g := q) hs hb hc'.measurable hi
  have hl : (∫ x, (g x-q x)^2 ∂μ) ≤ 4*d*‖q‖^2 := by
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,add_zero]
      using p.distance q
  have he : levelCharge μ g s = c*μ.real (lineEventAt e A (stretchRoot c))/d := by
    rw [ClosedComparison.event μ h hc]
    unfold g
    rw [scaled_level hd hs,show d*s^2=c by
      unfold s
      rw [Real.sq_sqrt (div_pos hc hd).le,mul_div_cancel₀ _ hd.ne']]
    rfl
  rw [← he]
  exact ht.trans (add_le_add (profile_level μ hq (mul_pos (sub_pos.mpr hb') hs))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (sq_nonneg b)) (sq_nonneg _)))

theorem fixed_le_profile (hne : (primitiveProfiles μ e J).Nonempty)
    {K : ℝ} (hk : ∀ q ∈ primitiveProfiles μ e J, ‖q‖ ≤ K) :
    fixedQ09 μ e J ≤ profileQ μ e J := by
  obtain ⟨q₀,hq₀⟩ := hne
  have h0 : 0 ≤ profileQ μ e J :=
    (mul_nonneg (sq_nonneg _) measureReal_nonneg).trans (profile_level μ hq₀ zero_lt_one)
  have ht : Tendsto (fun b : ℝ => (profileQ μ e J+b)/(1-b)^2) (𝓝[>] 0)
      (𝓝 (profileQ μ e J)) := by
    have hi : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Pi.div_def] using (hi.const_add (profileQ μ e J)).div
      (((tendsto_const_nhds (x := (1:ℝ))).sub hi).pow 2) (by norm_num)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with b hb hb'
  change 0 < b at hb
  change b < 1 at hb'
  have hden : 0 < 4*(K^2+1) := by positivity
  refine csInf_le ⟨0,fun _ hx => hx.1⟩ ⟨by positivity,b^3/(4*(K^2+1)),by positivity,?_⟩
  intro d A H q h hd c hc
  have hp := (Classical.choice (ClosedComparison.periods μ h).1).pos
  have hK := hk q (ClosedComparison.periods μ h).2
  have he : (4*d*‖q‖^2)/b^2 ≤ b := by
    rw [div_le_iff₀ (sq_pos_of_pos hb)]
    have hh := (lt_div_iff₀ hden).mp hd
    have hu := pow_le_pow_left₀ (norm_nonneg q) hK 2
    linarith only [hh,hp,mul_le_mul_of_nonneg_left hu hp.le]
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb')),mul_comm]
  apply (event_upper_finite μ h hc hb hb').trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
    (mul_le_of_le_one_left hb.le (by nlinarith)))

end CYDistortion
