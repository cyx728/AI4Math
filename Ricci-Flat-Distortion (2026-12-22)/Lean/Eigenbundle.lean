module
public import NearRigidity
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp

public section
open MeasureTheory Filter Module
open scoped Topology
namespace CYDistortion

section Point

variable {n k l : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {T : Module.End ℂ E}

/-- A labelled list has k entries at r. The calculation takes place in the
actual complex eigenspace, without a local choice of eigenvectors. -/
theorem eigenspace_rank_of_blocks (hT : T.IsSymmetric) (hn : finrank ℂ E = n)
    (e : Fin k ⊕ Fin l ≃ Fin n) {r u : ℝ} (hru : r ≠ u)
    (ha : ∀ i, hT.eigenvalues hn (e (.inl i)) = r)
    (hb : ∀ j, hT.eigenvalues hn (e (.inr j)) = u) :
    finrank ℂ (Module.End.eigenspace T (r : ℂ)) = k := by
  classical
  rw [← hT.card_filter_eigenvalues_eq hn]
  have he : Finset.univ.image (fun i : Fin k => e (.inl i)) =
      Finset.univ.filter (fun i => (hT.eigenvalues hn i : ℂ) = (r : ℂ)) := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl i =>
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun _ => ⟨Finset.mem_univ _, by rw [ha]⟩,
        fun _ => ⟨i,Finset.mem_univ _,rfl⟩⟩
    | inr i =>
      simp [hb, hru.symm, e.injective.eq_iff]
  have hinj : Function.Injective (fun i : Fin k => e (.inl i)) :=
    e.injective.comp Sum.inl_injective
  trans (Finset.univ.image (fun i : Fin k => e (.inl i))).card
  · apply congrArg Finset.card
    rw [he]
    ext i
    simp
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The polynomial projector onto the r-eigenspace of a two-root family. -/
@[expose] noncomputable def rootProjector (T : Module.End ℂ E) (r u : ℝ) : Module.End ℂ E :=
  ((r : ℂ) - (u : ℂ))⁻¹ • (T - (u : ℂ) • LinearMap.id)

theorem projector_exact_range (hT : T.IsSymmetric) (hn : finrank ℂ E = n)
    {r u : ℝ} (hru : r ≠ u)
    (hl : ∀ i, hT.eigenvalues hn i = r ∨ hT.eigenvalues hn i = u) :
    LinearMap.range (rootProjector T r u) = Module.End.eigenspace T (r : ℂ) ∧
    ∀ v, rootProjector T r u (rootProjector T r u v) = rootProjector T r u v := by
  have hd : (r : ℂ) - (u : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hru)
  have hp : (T - (r : ℂ) • LinearMap.id).comp (T - (u : ℂ) • LinearMap.id) = 0 := by
    apply (hT.eigenvectorBasis hn).toBasis.ext
    intro i
    rcases hl i with h|h <;>
      simp [LinearMap.comp_apply, hT.apply_eigenvectorBasis hn, h, smul_sub, smul_comm u r]
  have hmem (v : E) : rootProjector T r u v ∈ Module.End.eigenspace T (r : ℂ) := by
    apply Submodule.smul_mem
    rw [Module.End.mem_eigenspace_iff]
    exact sub_eq_zero.mp (DFunLike.congr_fun hp v)
  have hid (v) (hv : v ∈ Module.End.eigenspace T (r : ℂ)) : rootProjector T r u v = v := by
    rw [Module.End.mem_eigenspace_iff] at hv
    simp only [rootProjector, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hv, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine ⟨le_antisymm ?_ ?_, fun v => hid _ (hmem v)⟩
  · rintro _ ⟨v,rfl⟩
    exact hmem v
  · exact fun v hv => ⟨v,hid v hv⟩

end Point

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [TopologicalSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- Near saturation gives a constant-rank complex spectral distribution and a
single affine formula for its idempotent, including the equal-rank case. -/
theorem near_ratio_rank_projector {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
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
        (∫ x, midpointQuotient (d j) (fun i => h i j x) ∂μ)) atTop (𝓝 1))
    {n : ℕ} {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [∀ x, FiniteDimensional ℂ (V x)] (T : ∀ x, Module.End ℂ (V x))
    (hT : ∀ x, (T x).IsSymmetric) (hn : ∀ x, finrank ℂ (V x) = n)
    (e : ∀ _ : X, (Fin k ⊕ Fin l) ≃ Fin n)
    (ha : ∀ x i, (hT x).eigenvalues (hn x) (e x (.inl i)) = a x i)
    (hb : ∀ x j, (hT x).eigenvalues (hn x) (e x (.inr j)) = b x j) :
    ∃ r u : ℝ, r ≠ u ∧ (r = t ∨ r = -t) ∧ u = -((k : ℝ)*r/l) ∧
      ∀ x, let P := rootProjector (T x) r u
           finrank ℂ (LinearMap.range P) = k ∧
           LinearMap.range P = Module.End.eigenspace (T x) (r : ℂ) ∧
           ∀ w, P (P w) = P w := by
  obtain ⟨r,u,hru,hr,hu,hall⟩ := near_ratio_global_spectrum hk hl ht a b v hv hF hcont h₃
    balance hmean hpos d s f h M hd hd₀ hd₁ hh hM hhlim hf hs hm near
  refine ⟨r,u,hru,hr,hu,fun x => ?_⟩
  have hlabels : ∀ i, (hT x).eigenvalues (hn x) i = r ∨ (hT x).eigenvalues (hn x) i = u := by
    intro i
    obtain ⟨j,rfl⟩ := (e x).surjective i
    rcases hall x with ⟨h₁,h₂⟩|⟨_,h₁,h₂⟩ <;> cases j <;> simp [ha,hb,h₁,h₂]
  have pp := projector_exact_range (hT x) (hn x) hru hlabels
  refine ⟨?_,pp⟩
  rw [pp.1]
  rcases hall x with ⟨h₁,h₂⟩|⟨hkl,h₁,h₂⟩
  · exact eigenspace_rank_of_blocks (hT x) (hn x) (e x) hru
      (fun i => (ha x i).trans (h₁ i)) (fun j => (hb x j).trans (h₂ j))
  · exact (eigenspace_rank_of_blocks (hT x) (hn x)
      ((Equiv.sumComm (Fin l) (Fin k)).trans (e x)) hru
      (fun j => (hb x j).trans (h₂ j)) (fun i => (ha x i).trans (h₁ i))).trans hkl.symm

end CYDistortion
