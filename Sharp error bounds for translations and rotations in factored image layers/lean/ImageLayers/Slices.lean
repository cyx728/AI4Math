import ImageLayers.Images

/-! A sign-independent bound. We prove the identity-matrix approximation
inequality directly by orthogonalizing a list of outer products. -/
noncomputable section
open Finset
namespace ImageLayers
namespace Slices
variable {P A : Type}

def outer (a b : P → ℝ) : Kernel P := fun z => a z.1 * b z.2

inductive Decomp : ℕ → Kernel P → Prop
  | zero : Decomp 0 0
  | step {n g} (a b : P → ℝ) : Decomp n g → Decomp (n+1) (outer a b + g)

variable [Fintype P]
def den (a : P → ℝ) : ℝ := ∑ i, a i ^ 2
def coeff (a : P → ℝ) (g : Kernel P) (j : P) := (∑ i, a i * g (i,j)) / den a
def residual (a : P → ℝ) (g : Kernel P) := g - outer a (coeff a g)

theorem residual_step (a u v : P → ℝ) (g : Kernel P) :
    residual a (outer u v + g) =
      outer (fun i => u i - a i * ((∑ x, a x * u x) / den a)) v + residual a g := by
  funext ⟨i,j⟩
  have h : (∑ x, a x * (u x * v j)) = (∑ x, a x * u x) * v j := by
    simp only [sum_mul,mul_assoc]
  simp only [residual, outer, coeff, Pi.add_apply, Pi.sub_apply, mul_add, sum_add_distrib, h]
  ring

theorem residual_decomp (a : P → ℝ) {n : ℕ} {g : Kernel P} (hg : Decomp n g) :
    Decomp n (residual a g) := by
  induction hg with
  | zero =>
    have h : residual a 0 = 0 := by funext z; simp [residual,coeff,outer]
    rw [h]
    exact .zero
  | step _ _ _ ih =>
    rw [residual_step]
    exact .step _ _ ih

theorem orthogonal (a b : P → ℝ) (g : Kernel P) :
    dot (outer a b) (residual a g) = 0 := by
  have hc (j : P) : (∑ i, a i * residual a g (i,j)) = 0 := by
    have h : (∑ i, a i * (a i * coeff a g j)) = den a * coeff a g j := by
      simp only [den, sum_mul, pow_two, mul_assoc]
    simp only [residual, Pi.sub_apply, outer, mul_sub, sum_sub_distrib,h]
    by_cases ha : den a = 0
    · have hz (i : P) : a i = 0 := by
        have hle : a i ^ 2 ≤ den a :=
          single_le_sum (f := fun x => (a x)^2) (fun x _ => sq_nonneg _) (mem_univ i)
        nlinarith
      simp [hz,ha]
    · rw [coeff,mul_div_cancel₀ _ ha,sub_self]
  unfold dot
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro j _
  calc
    _ = (∑ i, a i * residual a g (i,j)) * b j := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by simp only [outer]; ring
    _ = 0 := by rw [hc,zero_mul]

theorem split_energy (u v : Kernel P) (h : dot u v = 0) :
    energy (u+v) = energy u + energy v := by
  calc
    _ = energy u + energy v + 2 * dot u v := by
      simp only [energy,dot,Pi.add_apply,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; ring

theorem identity_lower [DecidableEq P] {n : ℕ} {g : Kernel P} (hg : Decomp n g) :
    (Fintype.card P : ℝ) - n ≤ loss (fun _ => 1) g := by
  induction n generalizing g with
  | zero =>
    cases hg
    simp [loss_one,energy,tr]
  | succ n ih =>
    cases hg with
    | @step _ f a b hf =>
      let u := outer a (b + coeff a f)
      let v := residual a f
      have eq : outer a b + f = u + v := by
        funext z
        simp only [u,v,residual,outer,Pi.add_apply,Pi.sub_apply]
        ring
      have eu : tr u ^ 2 ≤ energy u :=
        factor_trace_sq (L := straight _) ⟨a,b + coeff a f, fun _ _ => rfl⟩
      have hv : (Fintype.card P : ℝ) - n ≤ loss (fun _ => 1) v :=
        ih (residual_decomp a hf)
      have tv : tr (u+v) = tr u + tr v := by simp [tr,sum_add_distrib]
      have ev : dot u v = 0 := orthogonal _ _ _
      rw [eq, loss_one, split_energy u v ev,tv,Nat.cast_succ]
      rw [loss_one] at hv
      nlinarith [sq_nonneg (tr u - 1)]

def row (i : A) (g : Kernel (A × A)) : Kernel A := fun z => g ((i,z.1),(i,z.2))

theorem row_factor (i : A) {g : Kernel (A × A)} (h : ordinary g ∨ crossed g) :
    ∃ a b, row i g = outer a b := by
  rcases h with ⟨u,v,h⟩ | ⟨u,v,h⟩
  · exact ⟨fun j => u (i,j), fun l => v (i,l), funext fun z => h i z.1 i z.2⟩
  · refine ⟨fun j => v (i,j), fun l => u (i,l), ?_⟩
    funext z
    exact (h i z.1 i z.2).trans (mul_comm _ _)

theorem row_rank {B : Type} (i : A) (g : B → Kernel (A × A)) (s : Finset B)
    (h : ∀ b, ordinary (g b) ∨ crossed (g b)) :
    Decomp s.card (row i (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty]
    exact .zero
  | @insert b s hb ih =>
    obtain ⟨a,c,he⟩ := row_factor i (h b)
    rw [sum_insert hb,card_insert_of_notMem hb]
    change Decomp _ (row i (g b) + row i (∑ x ∈ s, g x))
    rw [he]
    exact .step _ _ ih

variable [DecidableEq A] [Fintype A]

theorem diagonal_rows (g : Kernel (A × A)) :
    (∑ i, loss (fun _ => 1) (row i g)) ≤ loss (fun _ => 1) g := by
  unfold loss
  simp only [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun k =>
      ∑ l, (diag (fun _ => 1) ((i,j),(k,l)) - g ((i,j),(k,l)))^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i))
  simp [diag,row]

theorem unconditional {B : Type} [Fintype B] (g : B → Kernel (A × A))
    (h : ∀ b, ordinary (g b) ∨ crossed (g b)) :
    (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - Fintype.card B) ≤
      loss (fun _ => 1) (∑ b, g b) := by
  apply le_trans _ (diagonal_rows _)
  calc
    _ = ∑ _i : A, ((Fintype.card A : ℝ) - Fintype.card B) := by simp [mul_sub]
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa only [card_univ] using identity_lower (row_rank i g univ h)

theorem signed_motion {B : Type} [Fintype B] (g : B → Kernel (A × A))
    (p q : Equiv.Perm A) (h : ∀ b, ordinary (g b) ∨ crossed (g b)) :
    (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - Fintype.card B) ≤
      test (move (p.prodCongr q)) (∑ b, g b) := by
  let e := p.prodCongr q
  have hh : ∀ b, ordinary (reindex e (g b)) ∨ crossed (reindex e (g b)) := by
    intro b
    rcases h b with ⟨u,v,he⟩ | ⟨u,v,he⟩
    · exact Or.inl ⟨u,fun z => v (p z.1,q z.2),fun i j k l => he i j (p k) (q l)⟩
    · exact Or.inr ⟨fun z => u (z.1,q z.2),fun z => v (p z.1,z.2),
        fun i j k l => he i j (p k) (q l)⟩
  have hs : reindex e (∑ b, g b) = ∑ b, reindex e (g b) := by
    funext z
    simp [reindex]
  rw [move_loss,hs]
  exact unconditional _ hh

theorem signed_motion_energy {B : Type} [Fintype B] (g : B → Kernel (A × A))
    (p q : Equiv.Perm A) (h : ∀ b, ordinary (g b) ∨ crossed (g b)) {c : ℝ} (hc : 0 < c)
    (hs : (∑ b, energy (g b)) ≤ c * energy (∑ b, g b)) :
    (Fintype.card A : ℝ)^2 - c * Fintype.card B ≤
      test (move (p.prodCongr q)) (∑ b, g b) := by
  let e := p.prodCongr q
  have he : reindex e (∑ b, g b) = ∑ b, reindex e (g b) := by
    funext z
    simp [reindex]
  have hf : ∀ b, ∃ L, Factor L (reindex e (g b)) := by
    intro b
    rcases h b with h1 | h2
    · exact ⟨_,(ordinary_iff p q _).mpr h1⟩
    · exact ⟨_,(crossed_iff p q _).mpr h2⟩
  have hs' : (∑ b, energy (reindex e (g b))) ≤ c * energy (∑ b, reindex e (g b)) := by
    rw [← he]
    simpa only [energy_reindex] using hs
  rw [move_loss,he]
  simpa only [Fintype.card_prod, Nat.cast_mul,pow_two] using signed_bound _ hf hc hs'

end Slices
end ImageLayers
