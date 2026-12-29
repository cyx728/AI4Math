import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.Prod

private theorem countByBasis (K : Type) [Field K] [Fintype K] {W : Type}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {X : Type} [Fintype X] (g : X → W) (hg : Function.Injective g) :
    Fintype.card X ≤ Fintype.card K ^ Module.finrank K W := by
  let e := (Module.finBasis K W).equivFun
  have h := Fintype.card_le_of_injective (e ∘ g) (e.injective.comp hg)
  simpa [Fintype.card_fun] using h

theorem OG.Sb10d27326355e2467fae59ae4c0ca8ce : ∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : Finset (Module.Dual K V)) (B : Finset V), ((∀ f ∈ A, ∀ v ∈ B, f v = 1) → Fintype.card K * A.card * B.card ≤ Fintype.card K ^ Module.finrank K V) ∧ ((∀ f ∈ A, ∀ v ∈ B, f v = 0) → (0 : Module.Dual K V) ∉ A → (0 : V) ∉ B → (A.card + 1) * (B.card + 1) ≤ Fintype.card K ^ Module.finrank K V) := by
  classical
  intro K V _ _ _ _ _ A B
  let W := Submodule.span K (B : Set V)
  have sub {v : V} (hv : v ∈ B) : v ∈ W := Submodule.subset_span hv
  have bound (C : Finset (Module.Dual K V)) (p : Module.Dual K V)
      (h : ∀ f ∈ C, ∀ v ∈ B, f v = p v)
      {X : Type} [Fintype X] (g : X → W) (hg : Function.Injective g) :
      C.card * Fintype.card X ≤ Fintype.card K ^ Module.finrank K V := by
    have diff (f : ↥C) : f.val - p ∈ W.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      have hker : W ≤ LinearMap.ker (f.val - p) := by
        apply Submodule.span_le.mpr
        intro v hv
        change (f.val - p) v = 0
        rw [LinearMap.sub_apply, h _ f.property _ hv, sub_self]
      intro v hv
      exact hker hv
    let shift : ↥C → W.dualAnnihilator := fun f => ⟨f.val - p, diff f⟩
    have hs : Function.Injective shift := by
      intro f f' he
      apply Subtype.ext
      have he' : f.val - p = f'.val - p := congrArg Subtype.val he
      exact sub_left_inj.mp he'
    have ha := countByBasis K shift hs
    rw [Fintype.card_coe] at ha
    have prod := Nat.mul_le_mul ha (countByBasis K g hg)
    rw [← pow_add, add_comm (Module.finrank K W.dualAnnihilator),
      Subspace.finrank_add_finrank_dualAnnihilator_eq] at prod
    exact prod
  constructor
  · intro h
    by_cases ha : A.Nonempty
    · obtain ⟨p, hp⟩ := ha
      by_cases hb : B.Nonempty
      · obtain ⟨u, hu⟩ := hb
        let g : K × ↥B → W := fun t =>
          ⟨t.2.val + t.1 • u, W.add_mem (sub t.2.property) (W.smul_mem t.1 (sub hu))⟩
        have hg : Function.Injective g := by
          rintro ⟨a,x⟩ ⟨b,y⟩ hxy
          have he : x.val + a • u = y.val + b • u := congrArg Subtype.val hxy
          have hab : a = b := by
            have he' := congrArg p he
            simpa [map_add, map_smul, h p hp _ x.property, h p hp _ y.property,
              h p hp _ hu] using he'
          subst b
          have hxy' : x = y := Subtype.ext (add_right_cancel he)
          subst y
          rfl
        have hh := bound A p (fun f hf v hv => (h f hf v hv).trans (h p hp v hv).symm) g hg
        rw [Fintype.card_prod, Fintype.card_coe, ← mul_assoc, mul_comm A.card] at hh
        exact hh
      · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  · intro h ha hb
    let g : ↥(insert (0 : V) B : Finset V) → W := fun v => ⟨v.val, by
      rcases Finset.mem_insert.mp v.property with hv | hv
      · rw [hv]
        exact W.zero_mem
      · exact sub hv⟩
    have hg : Function.Injective g := by
      intro x y he
      exact Subtype.ext (congrArg (fun z : W => z.val) he)
    have hz : ∀ f ∈ insert (0 : Module.Dual K V) A, ∀ v ∈ B, f v = (0 : Module.Dual K V) v := by
      intro f hf v hv
      rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact h f hf v hv
    have hh := bound _ 0 hz g hg
    rwa [Fintype.card_coe, Finset.card_insert_of_notMem ha,
      Finset.card_insert_of_notMem hb] at hh
