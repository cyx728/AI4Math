module
public import Pending.VolumeRecenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Draft. The compact parameter space may contain several frames with
the same centre. The proof uses no continuous choice of a frame on M. -/

public section
open Filter Set
open scoped Topology ComplexConjugate
namespace CYDistortion
set_option maxHeartbeats 1500000

/-- Derived maximum principle for an arbitrary compact family of discs.
Only changes of the real normal covector occur in the transition data. -/
theorem volume_family_stationary {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (W u s : B → ℂ → ℂ)
    (hu : ∀ i, AnalyticAt ℂ (u i) 0) (hs : ∀ i, AnalyticAt ℂ (s i) 0)
    (hn : ∀ i, u i 0 ≠ 0) (h₀ : ∀ i, W i 0 = 0)
    (he : ∀ i, W i =ᶠ[𝓝 0] fun z => s i z / u i z)
    (hcu : Continuous (fun i => u i 0))
    (hcs : Continuous (fun i => deriv (s i) 0))
    (htrans : ∀ i, ∀ᶠ z in 𝓝 (0:ℂ), ∃ (j : B) (τ : ℂ → ℂ) (a b : ℂ),
      DifferentiableAt ℂ τ z ∧ τ z = 0 ∧ ‖a‖^2 - ‖b‖^2 = 1 ∧
      ∀ᶠ w in 𝓝 z, ∀ x : ℂ, u i w*x - s i w*conj x = deriv τ w *
        (u j (τ w)*(a*x+b*conj x) - s j (τ w)*conj (a*x+b*conj x))) :
    ∀ i, AnalyticAt ℂ (W i) 0 ∧ deriv (W i) 0 = 0 := by
  intro i
  have hW (j : B) : AnalyticAt ℂ (W j) 0 :=
    ((hs j).div (hu j) (hn j)).congr (he j).symm
  have hmul (j : B) : ∀ᶠ z in 𝓝 (0:ℂ), s j z = u j z * W j z := by
    filter_upwards [he j,(hu j).continuousAt.eventually_ne (hn j)] with z hz hnz
    rw [hz,mul_div_cancel₀ _ hnz]
  have hs₀ (j : B) : s j 0 = 0 := by
    rw [(hmul j).self_of_nhds,h₀,mul_zero]
  let ρ := fun j => ‖deriv (W j) 0 / u j 0‖^2
  have hρ (j : B) : ρ j = ‖deriv (s j) 0 / (u j 0)^2‖^2 := by
    dsimp only [ρ]
    rw [(he j).deriv_eq,deriv_fun_div (hs j).differentiableAt (hu j).differentiableAt
      (hn j),hs₀,zero_mul,sub_zero]
    have he' : deriv (s j) 0 * u j 0 / (u j 0)^2 / u j 0 =
        deriv (s j) 0 / (u j 0)^2 := by field_simp [hn j]
    rw [he']
  have hc : Continuous ρ := by
    rw [show ρ = (fun j => ‖deriv (s j) 0 / (u j 0)^2‖^2) from funext hρ]
    exact (hcs.div (hcu.pow 2) (fun j => pow_ne_zero _ (hn j))).norm.pow 2
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn ⟨i,mem_univ _⟩ hc.continuousOn
  have hc₀ (j : B) : leafDensity (W j) (u j) 0 = ρ j := by
    simp [leafDensity,h₀,ρ]
  have hm : IsLocalMax (leafDensity (W p) (u p)) 0 := by
    have hb : ∀ᶠ z in 𝓝 (0:ℂ), ‖W p z‖ < 1 :=
      (hW p).continuousAt.norm.eventually (gt_mem_nhds (by simp [h₀]))
    have hnear := ((hu p).continuousAt.eventually_ne (hn p)).and (hmul p)
    filter_upwards [htrans p,hb,(hW p).eventually_analyticAt,
      eventually_eventually_nhds.mpr hnear] with z hz hsmall hdiff hlocal
    obtain ⟨q,τ,a,b,hτ,hτ₀,harea,hchange⟩ := hz
    obtain ⟨hnz,hprod⟩ := hlocal.self_of_nhds
    have hcenter := hchange.self_of_nhds
    rw [hτ₀,hs₀,hprod] at hcenter
    obtain ⟨ha,hb',hmetric⟩ := normal_center_change hnz harea hcenter
    have hunit : ‖a / conj a‖ = 1 := by
      rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr ha)]
    have ht : Tendsto τ (𝓝 z) (𝓝 0) := by
      simpa only [hτ₀] using hτ.continuousAt.tendsto
    have hg : ∀ᶠ w in 𝓝 z, W q (τ w) * (1-W p w * conj (W p z)) =
        (a/conj a) * (W p w-W p z) := by
      filter_upwards [hchange,hlocal,ht.eventually (hmul q)] with w hw hw' hwq
      rw [hw'.2,hwq] at hw
      exact normal_disk_change hw'.1 ha hb' hw
    have h := leaf_density_change (u := u p) (v := u q) hdiff.differentiableAt
      (hW q).differentiableAt hτ hτ₀ (h₀ q) hunit hsmall hnz (hn q) hmetric hg
    rw [h,hc₀,hc₀]
    exact hp (mem_univ q)
  have hz := leaf_density_maximum (hW p) (hu p) (h₀ p) (hn p) hm
  have hh := hp (mem_univ i)
  change ρ i ≤ ρ p at hh
  have hzero : ‖deriv (W i) 0 / u i 0‖^2 = 0 :=
    le_antisymm (by simpa [ρ,hz] using hh) (sq_nonneg _)
  exact ⟨hW i,(div_eq_zero_iff.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp hzero))).resolve_right (hn i)⟩

end CYDistortion
