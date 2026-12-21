module
public import KummerResolution
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Set
open scoped Manifold ContDiff
namespace CYDistortion.Kummer
noncomputable section
set_option maxHeartbeats 1900000

abbrev Plane := ℂ × ℂ

/-- A point over a finite direction, or a point over the missing direction. -/
inductive Resolution where
  | affine (p : Plane)
  | infinity (s : ℂ)

namespace Resolution

def flip : Resolution → Resolution
  | infinity s => affine (s,0)
  | affine p => if p.2 = 0 then infinity p.1 else affine (overlap p)

theorem flip_twice (x : Resolution) : flip (flip x) = x := by
  rcases x with ⟨⟨s,u⟩⟩|s
  · by_cases h : u = 0
    · simp [flip,h]
    have hn : (overlap (s,u)).2 ≠ 0 := inv_ne_zero h
    simp only [flip,if_neg h,if_neg hn,(node_chart_glue s u h).2]
  · simp [flip]

def coords : Resolution → Plane
  | affine p => p
  | infinity _ => 0

def finiteDir : Set Resolution := {x | ∃ p, x = affine p}

def first : PartialEquiv Resolution Plane where
  toFun := coords
  invFun := affine
  source := finiteDir
  target := univ
  map_source' := fun _ _ => trivial
  map_target' := fun p _ => ⟨p,rfl⟩
  left_inv' := by rintro _ ⟨p,rfl⟩; rfl
  right_inv' := fun _ _ => rfl

def second : PartialEquiv Resolution Plane where
  toFun x := coords (flip x)
  invFun p := flip (affine p)
  source := flip ⁻¹' finiteDir
  target := univ
  map_source' := fun _ _ => trivial
  map_target' := fun p _ => ⟨p,flip_twice _⟩
  left_inv' := by
    intro x hx
    obtain ⟨p,hp⟩ : ∃ p, flip x = affine p := hx
    rw [hp]
    exact (congrArg flip hp.symm).trans (flip_twice x)
  right_inv' := by intro p _; rw [flip_twice]; rfl

def crossDomain : Set Plane := {p | p.2 ≠ 0}

theorem flip_finite (p : Plane) : flip (affine p) ∈ finiteDir ↔ p.2 ≠ 0 := by
  by_cases hp : p.2 = 0 <;> simp [finiteDir,flip,hp]
  exact ⟨_,_,rfl⟩

theorem overlap_smooth : ContDiffOn ℂ ∞ overlap crossDomain := by
  exact (contDiffOn_fst.mul (contDiffOn_snd.pow 2)).prodMk
    (contDiffOn_snd.inv (fun _ hx => hx))

private theorem change_cross :
    IsOpen crossDomain ∧ ContDiffOn ℂ ∞ (fun p => coords (flip (affine p))) crossDomain := by
  refine ⟨isOpen_ne_fun continuous_snd continuous_const,overlap_smooth.congr ?_⟩
  intro p hp
  change p.2 ≠ 0 at hp
  simp [flip,hp,coords]

private theorem change_self (e : PartialEquiv Resolution Plane) (he : e.target = univ) :
    IsOpen (e.symm.trans e).source ∧
    ContDiffOn ℂ ∞ (e.symm.trans e) (e.symm.trans e).source := by
  have hh : ∀ p, p ∈ e.target := by simp [he]
  have hu : (e.symm.trans e).source = univ := eq_univ_of_forall
    (fun p => ⟨hh p,e.map_target (hh p)⟩)
  refine ⟨hu.symm ▸ isOpen_univ,contDiffOn_id.congr ?_⟩
  exact fun p _ => e.right_inv (hh p)

theorem transitions (e f : PartialEquiv Resolution Plane)
    (he : e ∈ ({first,second} : Set _)) (hf : f ∈ ({first,second} : Set _)) :
    IsOpen (e.symm.trans f).source ∧
    ContDiffOn ℂ ∞ (e.symm.trans f) (e.symm.trans f).source := by
  have hab : (first.symm.trans second).source = crossDomain := by
    ext p
    change True ∧ flip (affine p) ∈ finiteDir ↔ p.2 ≠ 0
    simp only [true_and,flip_finite]
  have hba : (second.symm.trans first).source = crossDomain := by
    ext p
    change True ∧ flip (affine p) ∈ finiteDir ↔ p.2 ≠ 0
    simp only [true_and,flip_finite]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he hf
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact change_self _ rfl
  · rw [hab]; exact change_cross
  · rw [hba]; exact change_cross
  · exact change_self _ rfl

def core : ChartedSpaceCore Plane Resolution where
  atlas := {first,second}
  chartAt x := match x with
    | affine _ => first
    | infinity _ => second
  mem_chart_source := by
    rintro (p|s)
    · exact ⟨p,rfl⟩
    · exact ⟨(s,0),rfl⟩
  chart_mem_atlas := by rintro (p|s) <;> simp
  open_source := fun e f he hf => (transitions e f he hf).1
  continuousOn_toFun := fun e f he hf => (transitions e f he hf).2.continuousOn

instance : TopologicalSpace Resolution := core.toTopologicalSpace
instance : ChartedSpace Plane Resolution := core.toChartedSpace

theorem smooth_resolution : IsManifold 𝓘(ℂ,Plane) ∞ Resolution := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ ⋃ (u : PartialEquiv Resolution Plane) (hu : u ∈ core.atlas),
    {core.openPartialHomeomorph u hu} at he
  change f ∈ ⋃ (v : PartialEquiv Resolution Plane) (hv : v ∈ core.atlas),
    {core.openPartialHomeomorph v hv} at hf
  simp only [Set.mem_iUnion,Set.mem_singleton_iff] at he hf
  obtain ⟨u,hu,rfl⟩ := he
  obtain ⟨v,hv,rfl⟩ := hf
  exact (transitions u v hu hv).2.mono (fun _ hx => hx.1)

end Resolution
end
end CYDistortion.Kummer
