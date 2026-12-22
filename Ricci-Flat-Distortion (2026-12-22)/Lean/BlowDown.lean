module
public import ResolutionAtlas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public section
open Set
namespace CYDistortion.Kummer.Resolution
noncomputable section
set_option maxHeartbeats 1600000

private theorem open_piece (e : PartialEquiv Resolution Plane) (he : e ∈ core.atlas)
    {U : Set Plane} (hu : IsOpen U) : IsOpen (e ⁻¹' U ∩ e.source) := by
  apply TopologicalSpace.GenerateOpen.basic
  simp only [exists_prop,mem_iUnion,mem_singleton_iff]
  exact ⟨e,he,U,hu,rfl⟩

private def separated (x y : Resolution) : Prop :=
  ∃ U V : Set Resolution, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

private theorem sep_one {x y : Resolution} (hne : x ≠ y)
    (e : PartialEquiv Resolution Plane) (he : e ∈ core.atlas)
    (hx : x ∈ e.source) (hy : y ∈ e.source) : separated x y := by
  obtain ⟨U,V,hu,hv,h₁,h₂,hd⟩ := t2_separation (show e x ≠ e y from
    fun eq => hne (e.injOn hx hy eq))
  exact ⟨_,_,open_piece e he hu,open_piece e he hv,⟨h₁,hx⟩,⟨h₂,hy⟩,
    Set.disjoint_left.2 fun _ ha hb => Set.disjoint_left.1 hd ha.1 hb.1⟩

private theorem sep_mixed (p : Plane) (s : ℂ) : separated (affine p) (infinity s) := by
  let r := ‖p.2‖+1
  have hr : 0 < r := by unfold r; positivity
  have hu : IsOpen {z : Plane | ‖z.2‖ < r} := isOpen_lt continuous_snd.norm continuous_const
  have hv : IsOpen {z : Plane | ‖z.2‖ < r⁻¹} := isOpen_lt continuous_snd.norm continuous_const
  refine ⟨_,_,open_piece first (by simp [core]) hu, open_piece second (by simp [core]) hv,
    ⟨show ‖p.2‖ < ‖p.2‖+1 by linarith,⟨p,rfl⟩⟩,
    ⟨show ‖(0:ℂ)‖ < r⁻¹ by rw [norm_zero]; exact inv_pos.mpr hr,⟨(s,0),rfl⟩⟩,?_⟩
  apply Set.disjoint_left.2
  rintro x ⟨ha,⟨q,rfl⟩⟩ ⟨hb,hc⟩
  have hn := (flip_finite q).mp hc
  change ‖q.2‖ < r at ha
  change ‖(coords (flip (affine q))).2‖ < r⁻¹ at hb
  simp only [flip,if_neg hn,coords,overlap,norm_inv] at hb
  exact (inv_lt_inv₀ (norm_pos_iff.mpr hn) hr).mp hb |>.not_ge ha.le

instance hausdorff : T2Space Resolution where
  t2 := by
    intro x y h
    change separated x y
    rcases x with p|s <;> rcases y with q|t
    · exact sep_one h first (by simp [core]) ⟨p,rfl⟩ ⟨q,rfl⟩
    · exact sep_mixed p t
    · obtain ⟨u,v,hu,hv,ha,hb,hd⟩ := sep_mixed q s
      exact ⟨v,u,hv,hu,hb,ha,hd.symm⟩
    · exact sep_one h second (by simp [core]) ⟨(s,0),rfl⟩ ⟨(t,0),rfl⟩

def blowDown : Resolution → ℂ × ℂ × ℂ
  | affine p => chartA p
  | infinity s => (0,0,s)

theorem blowDown_second (p : Plane) : blowDown (second.symm p) = chartB p := by
  rcases p with ⟨s,u⟩
  change blowDown (flip (affine (s,u))) = _
  by_cases h : u = 0
  · simp [h,flip,blowDown,chartB]
  simp only [flip,if_neg h,blowDown]
  have hk := node_chart_glue (overlap (s,u)).1 (overlap (s,u)).2 (inv_ne_zero h)
  exact hk.1.symm.trans (congrArg chartB (node_chart_glue s u h).2)

theorem continuous_blowDown : Continuous blowDown := by
  have h₁ : ContinuousOn blowDown first.source := by
    have h := (core.openPartialHomeomorph first (by simp [core])).continuousOn
    have ha : Continuous chartA := by unfold chartA; fun_prop
    apply (ha.comp_continuousOn h).congr
    rintro _ ⟨p,rfl⟩
    rfl
  have h₂ : ContinuousOn blowDown second.source := by
    have h := (core.openPartialHomeomorph second (by simp [core])).continuousOn
    have hb : Continuous chartB := by unfold chartB; fun_prop
    apply (hb.comp_continuousOn h).congr
    intro x hx
    exact (congrArg blowDown (second.left_inv hx)).symm.trans (blowDown_second (second x))
  apply continuous_iff_continuousAt.2
  rintro (p|s)
  · exact h₁.continuousAt ((core.open_source' (e := first) (by simp [core])).mem_nhds ⟨p,rfl⟩)
  · exact h₂.continuousAt ((core.open_source' (e := second) (by simp [core])).mem_nhds ⟨(s,0),rfl⟩)

theorem image_node : range blowDown = range nodeMap := by
  rw [node_range]
  ext ⟨a,b,c⟩
  change (∃ x, blowDown x = (a,b,c)) ↔ a*c=b^2
  constructor
  · rintro ⟨(⟨s,u⟩|s),he⟩ <;> simp only [blowDown,chartA,Prod.mk.injEq] at he <;>
      rw [← he.1,← he.2.1,← he.2.2] <;> ring
  intro h
  by_cases ha : a = 0
  · have hb : b = 0 := by simpa [ha] using h.symm
    exact ⟨infinity c,by simp [ha,hb,blowDown]⟩
  exact ⟨affine (a,b/a),(node_chart_inverse a b c h ha).1⟩

theorem regular_injective : InjOn blowDown {x | blowDown x ≠ 0} := by
  rintro (⟨s,u⟩|s) hx (⟨t,v⟩|t) hy he
  · have hn : s ≠ 0 := fun hs => hx ((node_exceptional_fibre s u).1.mpr hs)
    simp only [blowDown,chartA,Prod.mk.injEq] at he
    obtain ⟨rfl,hu,_⟩ := he
    rw [mul_left_cancel₀ hn hu]
  · exact (hx ((node_exceptional_fibre s u).1.mpr (congrArg Prod.fst he))).elim
  · exact (hy ((node_exceptional_fibre t v).1.mpr (congrArg Prod.fst he.symm))).elim
  · exact congrArg infinity (congrArg (fun p => p.2.2) he)

/-- The exceptional fibre consists of one affine line and one extra point. -/
def exceptionalParam : Option ℂ → Resolution
  | none => infinity 0
  | some u => affine (0,u)

theorem exceptional_fibre : Function.Injective exceptionalParam ∧
    range exceptionalParam = {x | blowDown x = 0} := by
  constructor
  · rintro (_|u) (_|v) <;> simp [exceptionalParam]
  ext x
  rcases x with ⟨⟨s,u⟩⟩|s
  · change (∃ t, exceptionalParam t = affine (s,u)) ↔ chartA (s,u) = 0
    rw [(node_exceptional_fibre s u).1]
    constructor
    · rintro ⟨(_|v),hv⟩ <;> simp [exceptionalParam] at hv
      exact hv.1.symm
    · rintro rfl; exact ⟨some u,rfl⟩
  · change (∃ t, exceptionalParam t = infinity s) ↔ (0,0,s) = ((0:ℂ),(0:ℂ),0)
    constructor
    · rintro ⟨(_|v),hv⟩ <;> simp [exceptionalParam] at hv
      simp [← hv]
    · intro hs
      simp at hs
      exact ⟨none,by simp [exceptionalParam,hs]⟩

end
end CYDistortion.Kummer.Resolution
