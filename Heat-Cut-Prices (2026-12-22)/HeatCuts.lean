import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace HeatCuts
variable {I J : Type} [Fintype J]

def osc (s : Finset I) (hs : s.Nonempty) (f : I → ℝ) :=
  s.sup' hs f - s.inf' hs f

theorem at_extrema (s : Finset I) (hs : s.Nonempty) (f : I → ℝ)
    (i j : I) (hi : i ∈ s) (hj : j ∈ s)
    (hmax : ∀ z ∈ s, f z ≤ f i) (hmin : ∀ z ∈ s, f j ≤ f z) :
    osc s hs f = f i - f j := by
  unfold osc
  rw [le_antisymm (sup'_le hs f hmax) (le_sup' f hi),
      le_antisymm (inf'_le f hj) (le_inf' hs f hmin)]

/-- Both summands keep the order of f, including ties. -/
theorem peel (s : Finset I) (hs : s.Nonempty) (f g u : I → ℝ) (a : ℝ)
    (h : ∀ i, f i = g i + a*u i)
    (hg : ∀ i j, f i ≤ f j → g i ≤ g j)
    (hu : ∀ i j, f i ≤ f j → u i ≤ u j) :
    osc s hs f = osc s hs g + a * osc s hs u := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image f hs
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image f hs
  rw [at_extrema s hs f i j hi hj hmax hmin,
      at_extrema s hs g i j hi hj (fun z hz => hg z i (hmax z hz)) (fun z hz => hg j z (hmin z hz)),
      at_extrema s hs u i j hi hj (fun z hz => hu z i (hmax z hz)) (fun z hz => hu j z (hmin z hz)),
      h i, h j]
  ring

variable (e : J → Finset I) (he : ∀ j, (e j).Nonempty) (w : J → ℝ)

def cost (f : I → ℝ) := ∑ j, w j * osc (e j) (he j) f

theorem split_cost (f g u : I → ℝ) (a : ℝ)
    (h : ∀ i, f i = g i + a*u i)
    (hg : ∀ i j, f i ≤ f j → g i ≤ g j)
    (hu : ∀ i j, f i ≤ f j → u i ≤ u j) :
    cost e he w f = cost e he w g + a * cost e he w u := by
  unfold cost
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [peel (e j) (he j) f g u a h hg hu]
  ring

/-- Q may be any sublinear functional vanishing on constants, e.g. the
weighted output variation after applying a constant-preserving operator. -/
theorem cut_test [Fintype I] [Nonempty I] (Q : (I → ℝ) → ℝ) (C : ℝ)
    (hconst : ∀ a, Q (fun _ => a) = 0)
    (hadd : ∀ f g, Q (fun i => f i + g i) ≤ Q f + Q g)
    (hscale : ∀ a : ℝ, 0 ≤ a → ∀ u, Q (fun i => a * u i) = a * Q u) :
    (∀ f, Q f ≤ C * cost e he w f) ↔
    (∀ u, (∀ i, u i = 0 ∨ u i = 1) → Q u ≤ C * cost e he w u) := by
  classical
  refine ⟨fun h u _ => h u, fun hcut f => ?_⟩
  have step (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : Q f ≤ C * cost e he w f := by
    suffices aux : ∀ s : Finset I, ∀ v : I → ℝ, (∀ i, 0 ≤ v i) →
        (∀ i, 0 < v i → i ∈ s) → Q v ≤ C * cost e he w v from
      aux univ f hf (fun i _ => mem_univ i)
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro v hv hsub
      let t := s.filter fun i => 0 < v i
      by_cases ht : t.Nonempty
      · obtain ⟨p,hp,hm⟩ := t.exists_min_image v ht
        have hp0 := (mem_filter.mp hp).2
        let u : I → ℝ := fun i => if 0 < v i then 1 else 0
        let g : I → ℝ := fun i => max (v i - v p) 0
        have hd : ∀ i, v i = g i + v p * u i := by
          intro i
          by_cases h : 0 < v i
          · have hh := hm i (mem_filter.mpr ⟨hsub i h,h⟩)
            simp [g,u,h,max_eq_left (sub_nonneg.mpr hh)]
          · have hz := le_antisymm (le_of_not_gt h) (hv i)
            simp [g,u,hz,max_eq_right (neg_nonpos.mpr hp0.le)]
        have hg : ∀ i j, v i ≤ v j → g i ≤ g j :=
          fun _ _ hij => max_le_max (sub_le_sub_right hij _) le_rfl
        have hu : ∀ i j, v i ≤ v j → u i ≤ u j := by
          intro i j hij
          by_cases h : 0 < v i
          · simp [u,h,h.trans_le hij]
          · simp [u,h]; split <;> simp
        have hsmall : Q g ≤ C * cost e he w g := by
          apply ih (s.erase p) (erase_ssubset (mem_filter.mp hp).1) g (fun _ => le_max_right _ _)
          intro i hi
          have h : v p < v i := sub_pos.mp (lt_of_not_ge fun hle =>
            (not_le_of_gt hi) (max_le hle le_rfl))
          exact mem_erase.mpr ⟨fun eq => (ne_of_lt h) (congrArg v eq.symm), hsub i (hp0.trans h)⟩
        have hbin : ∀ i, u i = 0 ∨ u i = 1 := by
          intro i
          unfold u
          split <;> simp
        have hq := hadd g (fun i => v p * u i)
        rw [← show v = fun i => g i + v p * u i from funext hd, hscale _ hp0.le] at hq
        rw [split_cost e he w v g u (v p) hd hg hu]
        linarith only [hq,hsmall,mul_le_mul_of_nonneg_left (hcut u hbin) hp0.le]
      · apply hcut
        intro i
        exact Or.inl (le_antisymm (le_of_not_gt fun h =>
          ht ⟨i,mem_filter.mpr ⟨hsub i h,h⟩⟩) (hv i))
  obtain ⟨p,_,hm⟩ := univ.exists_min_image f univ_nonempty
  let g := fun i => f i - f p
  have hsame : cost e he w f = cost e he w g := by
    unfold cost
    apply sum_congr rfl
    intro j _
    obtain ⟨k,hk,hM⟩ := (e j).exists_max_image f (he j)
    obtain ⟨l,hl,hm'⟩ := (e j).exists_min_image f (he j)
    rw [at_extrema _ _ f k l hk hl hM hm',
        at_extrema _ _ g k l hk hl (fun i hi => sub_le_sub_right (hM i hi) _)
          (fun i hi => sub_le_sub_right (hm' i hi) _)]
    simp [g]
  have hq := hadd g (fun _ => f p)
  have hid : (fun i => g i + f p) = f := by ext i; simp [g]
  rw [hid,hconst,add_zero] at hq
  rw [hsame]
  exact hq.trans (step g fun i => sub_nonneg.mpr (hm i (mem_univ i)))

#print axioms at_extrema
#print axioms peel
#print axioms split_cost
#print axioms cut_test
end HeatCuts
