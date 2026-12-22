module
public import EventUpper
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


omit [PreconnectedSpace M] [μ.IsOpenPosMeasure] in
private theorem positive_for_profile (hnn : ∀ x, 0 ≤ q x)
    (he : (∫ x, (q x)^2 ∂μ) = 1)
    (hc : closedOnSections (signedBlock e J H.P q))
    (h₀ : closedOnSections (fun p v w => inner ℝ (J p v) w))
    {b : ℝ} (hb : 0 < b) (hs : Real.sqrt ((1+b)^2-1)*‖q‖ < 1) :
    positiveUnit09 μ e J (pencil09 H q b) := by
  let n := Real.sqrt ((1+b)^2-1)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_⟩
  · have he : lineFundamental e J (pencil09 H q b) =
        fun x v w => (1+b)*inner ℝ (J x v) w + n*signedBlock e J H.P q x v w := by
      funext x v w
      exact lineFundamental_split e J (pencil09 H q b) (d := b) (q := q)
        (fun _ => rfl) (fun _ => rfl) x v w
    rw [he]
    exact closedOnSections.mix h₀ hc _ _
  · intro x
    have hx := q.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_of_nonneg (hnn x)] at hx
    exact ⟨mul_nonneg hn (hnn x),
      (mul_le_mul_of_nonneg_left hx hn).trans_lt (hs.trans (by change (1:ℝ) < 1+b; linarith))⟩
  · have hi : Integrable (fun x => (q x)^2) μ :=
      (q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [polar_self]
    change (∫ x, (1+b)^2-(n*q x)^2 ∂μ) = 1
    simp_rw [mul_pow]
    rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
      he,integral_const,probReal_univ,one_smul]
    unfold n
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg b] : 0 ≤ (1+b)^2-1)]
    ring


theorem profile_obstruction (hq : q ∈ primitiveProfiles μ e J)
    (h₀ : closedOnSections (fun p v w => inner ℝ (J p v) w))
    {s : ℝ} (hs : 0 < s) (hf : fixedQ09 μ e J < levelCharge μ q s)
    {η : ℝ} (hη : 0 < η) :
    ∃ (b : ℝ) (H : LineForm V), 0 < b ∧ b < η ∧
      positiveUnit09 μ e J (pencil09 H q b) ∧
      ¬ ∃ B : LineForm V, volumeSolution09 μ e J (pencil09 H q b) B := by
  obtain ⟨hnn,hmean,P,hrk,hcor,hregoff,hclosed⟩ := hq
  let H : LineForm V := ⟨P,hrk,hcor,0,0⟩
  by_contra! hall
  apply hf.not_ge
  apply le_csInf ⟨1,one_eventCap09 μ⟩
  rintro L ⟨_,r,hr,hu⟩
  obtain ⟨b,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hz : Tendsto (fun j => Real.sqrt ((1+b j)^2-1)*‖q‖) atTop (𝓝 0) := by
    simpa using ((((ht.const_add 1).pow 2).sub_const 1).sqrt.mul_const ‖q‖)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually (gt_mem_nhds hη)).and
    (hz.eventually (gt_mem_nhds zero_lt_one)))
  let u := fun j => b (j+N)
  have ht' : Tendsto u atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  have hh (j : ℕ) : ∃ B : LineForm V, ClosedComparison μ e J (u j) B (pencil09 H q (u j)) q := by
    obtain ⟨hl,hz'⟩ := hN (j+N) (Nat.le_add_left _ _)
    have hw := positive_for_profile μ (H := H) hnn hmean hclosed h₀ (hp (j+N)) hz'
    obtain ⟨B,hs'⟩ := hall (u j) H (hp _) hl hw
    refine ⟨B,?_⟩
    have hb : 0 < u j := hp _
    obtain ⟨hp,ho,hd,hc,he,hreg⟩ := hs'
    refine ⟨hp,ho,hd,?_,hc,hw.1,he,hreg,fun _ => rfl,fun _ => rfl,
      hnn,hregoff,hclosed⟩
    by_contra! hz
    have ht := he.1
    change (∫ x, B.t x ∂μ) = ∫ _ : M, 1+u j ∂μ at ht
    simp_rw [hz] at ht
    rw [integral_const,integral_const,probReal_univ,one_smul,one_smul] at ht
    linarith
  choose B hB using hh
  have per (j : ℕ) := Classical.choice (ClosedComparison.periods μ (hB j)).1
  refine level_of_small_comparisons ht' per ?_ hs
  filter_upwards [ht'.eventually (gt_mem_nhds hr)] with j hj
  intro c hc
  have hL := hu _ _ _ _ (hB j) hj c hc
  rw [ClosedComparison.event μ (hB j) hc] at hL
  exact hL


theorem fixed_variation_or_obstruction
    (h₀ : closedOnSections (fun p v w => inner ℝ (J p v) w))
    (hne : (primitiveProfiles μ e J).Nonempty)
    {K : ℝ} (hk : ∀ q ∈ primitiveProfiles μ e J, ‖q‖ ≤ K) :
    fixedQ09 μ e J = profileQ μ e J ∨
    ∀ η : ℝ, 0 < η → ∃ (q : C(M,ℝ)) (b : ℝ) (H : LineForm V),
      q ∈ primitiveProfiles μ e J ∧ 0 < b ∧ b < η ∧
      positiveUnit09 μ e J (pencil09 H q b) ∧
      ¬ ∃ B : LineForm V, volumeSolution09 μ e J (pencil09 H q b) B := by
  rcases (fixed_le_profile μ hne hk).eq_or_lt with hh|hh
  · exact Or.inl hh
  right
  intro η hη
  by_contra hn
  apply hh.not_ge
  obtain ⟨q₀,hq₀⟩ := hne
  unfold profileQ cutoffFamilyScore
  have hm : (q₀ : M → ℝ) ∈ profileFunctions (primitiveProfiles μ e J) := ⟨q₀,hq₀,rfl⟩
  refine csSup_le ?_ ?_
  · exact ⟨_,q₀,hm,1,zero_lt_one,rfl⟩
  rintro _ ⟨_,⟨q,hq,rfl⟩,s,hs,rfl⟩
  apply le_of_not_gt
  intro h
  obtain ⟨b,H,hp,hl,hw,hn'⟩ := profile_obstruction μ hq h₀ hs h hη
  exact hn ⟨q,b,H,hq,hp,hl,hw,hn'⟩

end CYDistortion
