import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/- A prime chain starting at the parametrisation kernel gives the dimension
   estimate directly. This avoids any assumption on independence of the
   parameter matrices, and needs no presentation theorem for the minors. -/
namespace RankOneSection
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3400

/-- Krull's height theorem in the quotient by the first prime in a chain. -/
lemma chain_bound {R ι : Type} [CommRing R] [IsNoetherianRing R] [Fintype ι]
    (P : ℕ → Ideal R) (N : ℕ) (f : ι → R)
    (hp : ∀ s, (P s).IsPrime)
    (h0 : ∀ s, P 0 ≤ P s)
    (hs : ∀ s < N, P s < P (s + 1))
    (hf : Ideal.span (Set.range f) ≤ P N)
    (hr : P N ≤ (P 0 ⊔ Ideal.span (Set.range f)).radical) :
    N ≤ Fintype.card ι := by
  classical
  let q := Ideal.Quotient.mk (P 0)
  let Q := fun s => Ideal.map q (P s)
  have hc (s) : Ideal.comap q (Q s) = P s := Ideal.comap_map_mk (h0 s)
  have hq (s) : (Q s).IsPrime := by
    have := hp s
    exact Ideal.isPrime_map_quotientMk_of_isPrime (h0 s)
  have hl (s) (h : s < N) : Q s < Q (s + 1) := by
    refine ⟨Ideal.map_mono (hs s h).le, fun bad => (hs s h).not_ge ?_⟩
    simpa only [hc] using (Ideal.comap_mono (f := q) bad)
  have hlow (s : ℕ) (h : s ≤ N) : (s : ℕ∞) ≤ (Q s).height := by
    induction s with
    | zero => simp
    | succ s ih =>
      have := hq s
      have := hq (s+1)
      rw [Nat.cast_succ]
      exact le_trans (add_le_add_left (ih (by omega)) 1)
        (Ideal.height_add_one_le_of_lt_of_isPrime (hl s h))
  let S := Finset.univ.image (q ∘ f)
  have he : Ideal.span (S : Set (R ⧸ P 0)) = Ideal.map q (Ideal.span (Set.range f)) := by
    rw [Ideal.map_span]
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp]
  have hlower : Ideal.span (S : Set (R ⧸ P 0)) ≤ Q N := he ▸ Ideal.map_mono hf
  have hupper : Q N ≤ (Ideal.span (S : Set (R ⧸ P 0))).radical := by
    rw [he]
    apply Ideal.map_le_iff_le_comap.mpr
    rw [Ideal.comap_radical]
    simpa only [q, Ideal.comap_map_quotientMk] using hr
  have hmin : Q N ∈ (Ideal.span (S : Set (R ⧸ P 0))).minimalPrimes := by
    refine ⟨⟨hq N, hlower⟩, ?_⟩
    intro J hJ _
    exact hupper.trans (hJ.1.radical_le_iff.mpr hJ.2)
  have hhigh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : N ≤ S.card := ENat.natCast_le_natCast.mp ((hlow N le_rfl).trans hhigh)
  exact hcard.trans (Finset.card_image_le.trans_eq Finset.card_univ)

abbrev Cell (m n : ℕ) := Fin (m+1) × Fin (n+1)
abbrev Vars (m n p : ℕ) := Fin p ⊕ Cell m n
abbrev Poly (K : Type) [Field K] (m n p : ℕ) := MvPolynomial (Vars m n p) K

variable {K : Type} [Field K] {m n p : ℕ}

/- Order the variables as p parameters, m rows, n+1 columns, and the last row.
   The final row is left alive until the column variables are all gone. -/
def row (m n p : ℕ) (i : Fin (m+1)) : ℕ :=
  if i.val < m then p + i.val else p + m + n + 1

def col (m p : ℕ) (j : Fin (n+1)) : ℕ := p + m + j.val

def keep (K : Type) [Field K] (s a : ℕ) : MvPolynomial ℕ K :=
  if s ≤ a then X a else 0

def parametrise (K : Type) [Field K] (m n p s : ℕ) :
    Poly K m n p →ₐ[K] MvPolynomial ℕ K :=
  aeval (fun u : Vars m n p => Sum.elim
    (fun k => keep K s k.val)
    (fun ij => keep K s (row m n p ij.1) * keep K s (col m p ij.2)) u)

def prime (K : Type) [Field K] (m n p s : ℕ) : Ideal (Poly K m n p) :=
  RingHom.ker (parametrise K m n p s)

lemma prime_isPrime (K : Type) [Field K] (m n p s : ℕ) : (prime K m n p s).IsPrime :=
  RingHom.ker_isPrime _

lemma erase {s t : ℕ} (h : s ≤ t) (a : ℕ) :
    aeval (keep K t) (keep K s a) = keep K t a := by
  by_cases ha : s ≤ a
  · rw [keep, ite_eq_left ha, aeval_X]
  · have hb : ¬t ≤ a := fun he => ha (h.trans he)
    simp [keep, ha, hb]

lemma prime_mono {s t : ℕ} (h : s ≤ t) : prime K m n p s ≤ prime K m n p t := by
  have he : parametrise K m n p t =
      (aeval (keep K t)).comp (parametrise K m n p s) := by
    apply MvPolynomial.algHom_ext
    intro u
    cases u <;> simp [parametrise, erase h]
  intro f hf
  change parametrise K m n p s f = 0 at hf
  change parametrise K m n p t f = 0
  rw [he, AlgHom.comp_apply, hf, map_zero]

lemma keep_self (s : ℕ) : keep K s s ≠ 0 := by simp [keep, X_ne_zero]
lemma keep_next (s : ℕ) : keep K (s+1) s = 0 := by simp [keep]

lemma prime_step (s : ℕ) (hs : s < p+m+n+1) :
    prime K m n p s < prime K m n p (s+1) := by
  refine ⟨prime_mono (by omega), fun h => ?_⟩
  have step (u : Vars m n p) (hu : parametrise K m n p (s+1) (X u) = 0)
      (hv : parametrise K m n p s (X u) ≠ 0) : False := hv (h hu)
  by_cases h1 : s < p
  · apply step (.inl ⟨s, h1⟩)
    · simp [parametrise, keep_next]
    · simpa [parametrise] using keep_self (K := K) s
  by_cases h2 : s < p+m
  · let i : Fin (m+1) := ⟨s-p, by omega⟩
    have hi : row m n p i = s := by
      dsimp [row, i]
      rw [ite_eq_left (by omega)]
      omega
    have hj : s ≤ col m p (0 : Fin (n+1)) := by unfold col; omega
    apply step (.inr (i, 0))
    · simp [parametrise, hi, keep_next]
    · simp [parametrise, hi, keep, hj, X_ne_zero]
  · let j : Fin (n+1) := ⟨s-(p+m), by omega⟩
    have hj : col m p j = s := by dsimp [col, j]; omega
    have hi : s ≤ row m n p (Fin.last m) := by simp [row]; omega
    apply step (.inr (Fin.last m, j))
    · simp [parametrise, hj, keep_next]
    · simp [parametrise, hj, keep, hi, X_ne_zero]

def stop (m n p : ℕ) := p + m + n + 1

lemma last_X (u : Vars m n p) :
    parametrise K m n p (stop m n p) (X u) = 0 := by
  cases u with
  | inl k =>
    have h : ¬ stop m n p ≤ k.val := by unfold stop; omega
    simp [parametrise, keep, h]
  | inr ij =>
    have h : ¬ stop m n p ≤ col m p ij.2 := by unfold col stop; omega
    simp [parametrise, keep, h]

lemma vanish_at_origin {g : Poly K m n p} (hg : g ∈ prime K m n p (stop m n p)) :
    aeval (0 : Vars m n p → K) g = 0 := by
  have he : aeval (R := K) (0 : Vars m n p → K) =
      (aeval (0 : ℕ → K)).comp (parametrise K m n p (stop m n p)) := by
    apply MvPolynomial.algHom_ext
    intro u
    rw [aeval_X, AlgHom.comp_apply, last_X, map_zero]
    rfl
  rw [he, AlgHom.comp_apply, show parametrise K m n p (stop m n p) g = 0 from hg,
    map_zero]

abbrev Family (K : Type) (m n p : ℕ) := Fin (m+1) → Fin (n+1) → Fin p → K

def entry (A : Family K m n p) (v : Fin p → K) (i : Fin (m+1)) (j : Fin (n+1)) : K :=
  ∑ k, A i j k * v k

def Small (A : Family K m n p) (v : Fin p → K) : Prop :=
  ∀ i i' j j', entry A v i j * entry A v i' j' = entry A v i j' * entry A v i' j

def equation (A : Family K m n p) (ij : Cell m n) : Poly K m n p :=
  X (.inr ij) - ∑ k, C (A ij.1 ij.2 k) * X (.inl k)

def system (A : Family K m n p) : Ideal (Poly K m n p) :=
  prime K m n p 0 ⊔ Ideal.span (Set.range (equation A))

lemma through_origin (A : Family K m n p) :
    Ideal.span (Set.range (equation A)) ≤ prime K m n p (stop m n p) := by
  apply Ideal.span_le.mpr
  rintro g ⟨ij, rfl⟩
  change parametrise K m n p (stop m n p) (equation A ij) = 0
  simp only [equation, map_sub, map_sum, map_mul, last_X, mul_zero, Finset.sum_const_zero,
    sub_zero]

lemma small_solution {A : Family K m n p} {w : Vars m n p → K}
    (hw : w ∈ zeroLocus K (system A)) :
    (∀ i j, w (.inr (i,j)) = entry A (fun k => w (.inl k)) i j) ∧
      Small A (fun k => w (.inl k)) := by
  have hv := mem_zeroLocus_iff.mp hw
  have he (i j) : w (.inr (i,j)) = entry A (fun k => w (.inl k)) i j := by
    have h : equation A (i,j) ∈ system A :=
      (le_sup_right : Ideal.span (Set.range (equation A)) ≤ system A)
        (Ideal.subset_span (Set.mem_range_self (i,j)))
    have heq := hv _ h
    simpa [equation, entry, sub_eq_zero] using heq
  refine ⟨he, ?_⟩
  intro i i' j j'
  let D : Poly K m n p :=
    X (.inr (i,j)) * X (.inr (i',j')) - X (.inr (i,j')) * X (.inr (i',j))
  have hd : D ∈ prime K m n p 0 := by
    change parametrise K m n p 0 D = 0
    simp only [D, parametrise, map_sub, map_mul, aeval_X, Sum.elim_inr]
    ring
  have hvd := hv D ((le_sup_left : prime K m n p 0 ≤ system A) hd)
  simpa only [D, map_sub, map_mul, aeval_X, he, sub_eq_zero] using hvd

/-- In an (m+1) by (n+1) linear family, more than mn parameters suffice. -/
theorem exists_small [IsAlgClosed K] (A : Family K m n p) (h : m*n < p) :
    ∃ v : Fin p → K, v ≠ 0 ∧ Small A v := by
  by_contra bad
  have only_zero (w : Vars m n p → K) (hw : w ∈ zeroLocus K (system A)) : w = 0 := by
    obtain ⟨he, hs⟩ := small_solution hw
    have hv : (fun k => w (.inl k)) = 0 := by
      by_contra hn
      exact bad ⟨_, hn, hs⟩
    funext u
    cases u with
    | inl k => exact congrFun hv k
    | inr ij =>
      rw [he ij.1 ij.2, hv]
      simp [entry]
  have hr : prime K m n p (stop m n p) ≤ (system A).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro g hg
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    rw [only_zero w hw]
    exact vanish_at_origin hg
  have hb := chain_bound (prime K m n p) (stop m n p) (equation A)
    (prime_isPrime K m n p) (fun s => prime_mono (Nat.zero_le s))
    (fun s hs => prime_step s hs) (through_origin A) hr
  simp only [stop, Cell, Fintype.card_prod, Fintype.card_fin, Nat.add_mul, Nat.mul_add,
    Nat.mul_one, Nat.one_mul] at hb
  omega

/- Below the threshold, put a +1 and a -1 on neighbouring positions of
   a single antidiagonal. The first active antidiagonal has two exposed
   endpoints, which force a nonvanishing minor over every field. -/
def differences (K : Type) [Field K] (u : Fin p → Fin m × Fin n) :
    Family K m n p := fun i j k =>
  (if i.val = (u k).1.val ∧ j.val = (u k).2.val + 1 then 1 else 0) -
  (if i.val = (u k).1.val + 1 ∧ j.val = (u k).2.val then 1 else 0)

lemma endpoints {v : Fin p → K} (hv : v ≠ 0) (r c : Fin p → ℕ) :
    ∃ a b, v a ≠ 0 ∧ v b ≠ 0 ∧ r a + c a = r b + c b ∧ r a ≤ r b ∧
      ∀ k, v k ≠ 0 → r a + c a ≤ r k + c k ∧
       (r k + c k = r a + c a → r a ≤ r k ∧ r k ≤ r b) := by
  classical
  let S := Finset.univ.filter (fun k => v k ≠ 0)
  have hS : S.Nonempty := by
    by_contra hs
    apply hv
    funext k
    by_contra hk
    exact hs ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let w := fun k => r k + c k
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image w hS
  let T := S.filter (fun k => w k = w t)
  have hT : T.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  obtain ⟨a, ha, hlow⟩ := T.exists_min_image r hT
  obtain ⟨b, hb, hhigh⟩ := T.exists_max_image r hT
  obtain ⟨haS, haW⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hbW⟩ := Finset.mem_filter.mp hb
  refine ⟨a, b, (Finset.mem_filter.mp haS).2, (Finset.mem_filter.mp hbS).2,
    haW.trans hbW.symm, hlow b hb, ?_⟩
  intro k hk
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  refine ⟨le_trans haW.le (hmin k hkS), fun hw => ?_⟩
  have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hkS, hw.trans haW⟩
  exact ⟨hlow k hkT, hhigh k hkT⟩

theorem differences_avoid (u : Fin p → Fin m × Fin n) (hu : Function.Injective u)
    (v : Fin p → K) (hv : v ≠ 0) : ¬ Small (differences K u) v := by
  let r := fun k => (u k).1.val
  let c := fun k => (u k).2.val
  have inj (k l) (hr : r k = r l) (hc : c k = c l) : k = l :=
    hu (Prod.ext (Fin.ext hr) (Fin.ext hc))
  obtain ⟨a, b, ha, hb, he, hr, hmin⟩ := endpoints hv r c
  let I := (u a).1.castSucc
  let J := (u a).2.succ
  let I' := (u b).1.succ
  let J' := (u b).2.castSucc
  let A := differences K u
  have hA (i j k) : A i j k =
      (if i.val = r k ∧ j.val = c k + 1 then 1 else 0) -
      (if i.val = r k + 1 ∧ j.val = c k then 1 else 0) := rfl
  have hi : I.val = r a := rfl
  have hj : J.val = c a + 1 := rfl
  have hi' : I'.val = r b + 1 := rfl
  have hj' : J'.val = c b := rfl
  have h₁ : entry A v I J = v a := by
    unfold entry
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [hA, hi, hj]
    intro k _ hk
    by_cases hvk : v k = 0
    · exact mul_eq_zero_of_right _ hvk
    obtain ⟨_, hbound⟩ := hmin k hvk
    have hx : ¬ (r a = r k ∧ c a + 1 = c k + 1) :=
      fun h => hk (inj k a h.1.symm (by omega))
    have hy : ¬ (r a = r k + 1 ∧ c a + 1 = c k) := by
      intro h
      have := hbound (by omega)
      omega
    rw [hA, hi, hj, ite_eq_right hx, ite_eq_right hy, sub_self, zero_mul]
  have h₂ : entry A v I' J' = -v b := by
    unfold entry
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · simp [hA, hi', hj']
    intro k _ hk
    by_cases hvk : v k = 0
    · exact mul_eq_zero_of_right _ hvk
    obtain ⟨_, hbound⟩ := hmin k hvk
    have hx : ¬ (r b + 1 = r k ∧ c b = c k + 1) := by
      intro h
      have := hbound (by omega)
      omega
    have hy : ¬ (r b + 1 = r k + 1 ∧ c b = c k) :=
      fun h => hk (inj k b (by omega) h.2.symm)
    rw [hA, hi', hj', ite_eq_right hx, ite_eq_right hy, sub_self, zero_mul]
  have h₃ : entry A v I J' = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hvk : v k = 0
    · exact mul_eq_zero_of_right _ hvk
    have := (hmin k hvk).1
    rw [hA, hi, hj', ite_eq_right (by omega), ite_eq_right (by omega), sub_self, zero_mul]
  intro hs
  have hminor := hs I I' J J'
  rw [h₁, h₂, h₃, zero_mul] at hminor
  exact (mul_ne_zero ha (neg_ne_zero.mpr hb)) hminor

theorem threshold (K : Type) [Field K] [IsAlgClosed K] (m n p : ℕ) :
    (∀ A : Family K m n p, ∃ v : Fin p → K, v ≠ 0 ∧ Small A v) ↔ m*n < p := by
  refine ⟨fun h => ?_, fun ht A => exists_small A ht⟩
  by_contra! hp
  let u := fun k : Fin p => (finProdFinEquiv (m := m) (n := n)).symm (Fin.castLE hp k)
  have hu : Function.Injective u :=
    finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hp)
  obtain ⟨v, hv, hs⟩ := h (differences K u)
  exact differences_avoid u hu v hv hs

end
end RankOneSection

theorem OG.S7f6edb2e21f7f94b44213baf8bc77eb1 : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Fin 3 → Fin 3 → Fin 5 → K), ∃ v : Fin 5 → K, v ≠ 0 ∧ (Matrix.of fun r c => ∑ k, A r c k * v k).adjugate = 0 := by
  intro K _ _ A
  obtain ⟨v, hn, hv⟩ := RankOneSection.exists_small (m := 2) (n := 2) A (by decide)
  refine ⟨v, hn, ?_⟩
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Matrix.zero_apply]
  apply mul_eq_zero_of_right
  apply sub_eq_zero.mpr
  exact hv (j.succAbove 0) (j.succAbove 1) (i.succAbove 0) (i.succAbove 1)
