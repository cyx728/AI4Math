module
public import Pending.Intersection07
public import Pending.CompactProfile07
public import Pending.GlobalGap06
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact graph of normalized primitive lengths at varying backgrounds.
There is no uniform convergence hypothesis on the observed amplitudes.
The converse construction in this file is in the space of period data. -/
public section
open MeasureTheory Filter
open scoped Topology
namespace CYDistortion.Secant
set_option maxHeartbeats 1500000
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem square_from_profiles {d : ℕ → ℝ} {a q : ℕ → C(X,ℝ)} {g : C(X,ℝ)}
    (hd : Tendsto d atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 g))
    (h : ∀ j, SurfacePeriods μ (d j) (a j) (q j)) :
    Tendsto (fun j => ∫ x, (Real.sqrt (a j x/d j)-g x)^2 ∂μ) atTop (𝓝 0) := by
  have hz : Tendsto (fun j => ‖q j-g‖) atTop (𝓝 0) := by
    simpa using (hq.sub (tendsto_const_nhds (x := g))).norm
  have hup : Tendsto (fun j => (4*d j)*‖q j‖^2+2*‖q j-g‖^2) atTop (𝓝 0) := by
    simpa using ((hd.const_mul 4).mul (hq.norm.pow 2)).add ((hz.pow 2).const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => (h j).distance g)

variable [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- The point in the limiting fibre is selected by compactness of the graph.
The graph is the set of all (background, primitive length) pairs. -/
theorem limiting_constant {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [T2Space Y] {K : Set (Y × C(X,ℝ))} (hK : IsCompact K)
    (hu : ∀ z ∈ K, (∀ p, 0 ≤ z.2 p) ∧ (∫ p, (z.2 p)^2 ∂μ) = 1)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {d : ℕ → ℝ} {a q : ℕ → C(X,ℝ)} (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ j, SurfacePeriods μ (d j) (a j) (q j))
    (hm : ∀ j, (y j,q j) ∈ K)
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (near : Tendsto (fun j => c j * μ.real {p | c j ≤ a j p} / d j) atTop (𝓝 1)) :
    (y₀,(1 : C(X,ℝ))) ∈ K := by
  obtain ⟨⟨z,g⟩,hz,φ,hφ,hlim⟩ := hK.tendsto_subseq (x := fun j => (y j,q j)) hm
  have hφ' := hφ.tendsto_atTop
  have hzlim : Tendsto (y ∘ φ) atTop (𝓝 z) := hlim.fst_nhds
  have he : z = y₀ := tendsto_nhds_unique hzlim (hy.comp hφ')
  subst z
  have hq : Tendsto (q ∘ φ) atTop (𝓝 g) := hlim.snd_nhds
  let F := fun j p => Real.sqrt (a (φ j) p / d (φ j))
  have hco : cofinalLevels μ F := cofinal_of_event_ratio (ν := μ)
    (fun j p => a (φ j) p) (d ∘ φ) (c ∘ φ) (fun j => (h (φ j)).pos)
    (fun j => hc _) (near.comp hφ')
  have hcont (j : ℕ) : Continuous (fun p => F j p-g p) :=
    ((a (φ j)).continuous.div_const _).sqrt.sub g.continuous
  have hl := square_from_profiles (μ := μ) (a := a ∘ φ) (hd.comp hφ') hq (fun j => h (φ j))
  have hf : cofinalLevels μ (fun _ => (g : X → ℝ)) :=
    cofinal_transfer (F := F) (G := fun _ => g) (fun j => (hcont j).measurable)
      (fun j => ((hcont j).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hl hco
  obtain ⟨hg,he⟩ := hu (y₀,g) hz
  have hg₁ := (fixed_levels_iff g g.continuous hg
    ((g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    he).mp hf
  have heq : g = (1 : C(X,ℝ)) := ContinuousMap.ext fun x => hg₁ x
  rwa [heq] at hz

/-- The same conclusion with no normalized period integrals among the
hypotheses. The class is represented once by a positive determinant-one
field and once by a constant-trace field. -/
theorem limiting_constant_of_intersections {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [T2Space Y] {K : Set (Y × C(X,ℝ))} (hK : IsCompact K)
    (hu : ∀ z ∈ K, (∀ p, 0 ≤ z.2 p) ∧ (∫ p, (z.2 p)^2 ∂μ) = 1)
    {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀))
    {Z : ℕ → Set (Components X)} {A H : ℕ → Components X} {m : ℕ → ℝ}
    (hI : ∀ j, baseComponents X ∈ Z j) (hA : ∀ j, A j ∈ Z j) (hH : ∀ j, H j ∈ Z j)
    (hc : ∀ j, samePeriods μ (Z j) (A j) (H j))
    (htr : ∀ j x, (H j).halfTrace x = m j)
    (hpos : ∀ j x, 0 < (A j).halfTrace x)
    (hdet : ∀ j x, ((A j).halfTrace x)^2 - tripleSq ((A j).part x) = 1)
    (hne : ∀ j, ∃ p, (A j).halfTrace p ≠ 1)
    (hAH : ∀ j, Continuous (fun x => tripleDot ((A j).part x) ((H j).part x)))
    (hHH : ∀ j, Continuous (fun x => tripleSq ((H j).part x)))
    (hm : Tendsto m atTop (𝓝 1))
    (hprof : ∀ j, (y j, (⟨fun p => Real.sqrt (tripleSq ((H j).part p) / ((m j)^2-1)),
      ((hHH j).div_const _).sqrt⟩ : C(X,ℝ))) ∈ K)
    (c : ℕ → ℝ) (hlevel : ∀ j, 0 < c j)
    (near : Tendsto (fun j => c j * μ.real {p | c j ≤ (A j).halfTrace p-1} / (m j-1))
      atTop (𝓝 1)) : (y₀,(1 : C(X,ℝ))) ∈ K := by
  let q := fun j => (⟨fun p => Real.sqrt (tripleSq ((H j).part p) / ((m j)^2-1)),
    ((hHH j).div_const _).sqrt⟩ : C(X,ℝ))
  have hp (j : ℕ) : Nonempty (SurfacePeriods μ (m j-1) ((A j).halfTrace-1) (q j)) := by
    obtain ⟨_,f,hf,hf'⟩ := periods_of_representative (hI j) (hA j) (hH j) (hc j)
      (htr j) (hpos j) (hdet j) (hne j) (hAH j) (hHH j)
    have he : f = q j := ContinuousMap.ext hf
    rwa [he] at hf'
  have ht : Tendsto (fun j => m j-1) atTop (𝓝 0) := by
    simpa using hm.sub (tendsto_const_nhds (x := (1:ℝ)))
  exact limiting_constant hK hu hy (a := fun j => (A j).halfTrace-1) (q := q)
    ht (fun j => Classical.choice (hp j)) hprof c hlevel near

end CYDistortion.Secant
