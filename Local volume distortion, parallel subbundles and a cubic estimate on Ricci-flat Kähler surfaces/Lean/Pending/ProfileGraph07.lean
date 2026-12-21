module
public import Pending.CompactProfile07
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.CompactOpen

/-! The parameter space itself can be noncompact. A continuous pointwise
norm of finite-dimensional unit directions yields compactness of the graph
over every compact subset of parameters. -/
public section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace CYDistortion
variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[expose] def compactOver (G : Set (Y × C(X,ℝ))) : Prop :=
  ∀ T : Set Y, IsCompact T → IsCompact {z | z.1 ∈ T ∧ z ∈ G}

theorem compactOver.of_sphere {G : Set (Y × C(X,ℝ))}
    (length : C((Y × E) × X,ℝ))
    (h : ∀ y f, (y,f) ∈ G ↔ ∃ v : E, ‖v‖ = 1 ∧ ∀ p, f p = length ((y,v),p)) :
    compactOver G := by
  intro T hT
  let F : Y × E → Y × C(X,ℝ) := fun z => (z.1, length.curry z)
  have hF : Continuous F := continuous_fst.prodMk length.curry.continuous
  have he : {z | z.1 ∈ T ∧ z ∈ G} = F '' (T ×ˢ sphere (0:E) 1) := by
    ext ⟨y,f⟩
    constructor
    · rintro ⟨hy,hf⟩
      obtain ⟨v,hv,heq⟩ := (h y f).mp hf
      have hv' : v ∈ sphere (0:E) 1 := by simpa [mem_sphere] using hv
      exact ⟨(y,v),⟨hy,hv'⟩,Prod.ext rfl (ContinuousMap.ext fun p => (heq p).symm)⟩
    · rintro ⟨⟨z,v⟩,⟨hz,hv⟩,hh⟩
      change (z,length.curry (z,v)) = (y,f) at hh
      cases hh
      exact ⟨hz,(h _ _).mpr ⟨v,by simpa [mem_sphere] using hv,fun _ => rfl⟩⟩
  rw [he]
  exact (hT.prod (isCompact_sphere (0:E) 1)).image hF

theorem compact_profiles_of_sphere (A : Set C(X,ℝ)) (length : C(E × X,ℝ))
    (h : ∀ f, f ∈ A ↔ ∃ v : E, ‖v‖ = 1 ∧ ∀ p, f p = length (v,p)) : IsCompact A := by
  have he : A = length.curry '' sphere (0:E) 1 := by
    ext f
    constructor
    · intro hf
      obtain ⟨v,hv,heq⟩ := (h f).mp hf
      exact ⟨v,by simpa [mem_sphere] using hv,ContinuousMap.ext fun p => (heq p).symm⟩
    · rintro ⟨v,hv,rfl⟩
      exact (h _).mpr ⟨v,by simpa [mem_sphere] using hv,fun _ => rfl⟩
  rw [he]
  exact (isCompact_sphere (0:E) 1).image length.curry.continuous

end CYDistortion
