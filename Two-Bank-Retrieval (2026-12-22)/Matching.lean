import Std

/-!
A compact verification of the combinatorial decoding lemma.
The two sides of the bipartite graph may have different types.
The colour 0 denotes a missing edge. All channels have weights 0 and 1.
No asymptotic graph construction or external tensor theorem is assumed by
the finite eight-label calculation at the end of this file.
-/
namespace Matching
variable {I J : Type}

/-- Count common, positive colours by summing the products of indicators. -/
def channels (a b : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => channels a b v +
      (if a = v + 1 then 1 else 0) * (if b = v + 1 then 1 else 0)

theorem count_formula (a b v : Nat) :
    channels a b v = if 0 < a ∧ a ≤ v ∧ a = b then 1 else 0 := by
  induction v with
  | zero => simp [channels]; omega
  | succ v ih =>
    rw [channels, ih]
    split <;> split <;> split <;> split <;> omega

/-- Two different edges of the same nonzero colour cannot have a present
cross-edge. This also prevents a shared endpoint. -/
def Induced (f : I → J → Nat) : Prop :=
  ∀ i j k l, 0 < f i j → 0 < f i l → f i l = f k j → k = i ∧ l = j

def ExactOnSupport (f : I → J → Nat) (v : Nat) : Prop :=
  ∀ i j k l, 0 < f i j →
     (channels (f i l) (f k j) v = 1 ↔ k = i ∧ l = j)

theorem exact_iff_induced (f : I → J → Nat) (v : Nat)
    (bound : ∀ i j, f i j ≤ v) : ExactOnSupport f v ↔ Induced f := by
  constructor
  · intro exact i j k l he ha hab
    apply (exact i j k l he).mp
    rw [count_formula, if_pos ⟨ha, bound i l, hab⟩]
  · intro induced i j k l he
    rw [count_formula]
    constructor
    · intro h
      split at h
      · rename_i data
        exact induced i j k l he data.1 data.2.2
      · contradiction
    · intro eqs
      rw [eqs.1, eqs.2, if_pos ⟨he, bound i j, rfl⟩]

theorem score_on_edge (f : I → J → Nat) (v : Nat)
    (bound : ∀ i j, f i j ≤ v) (induced : Induced f)
    (i : I) (j : J) (k : I) (l : J) (he : 0 < f i j)
    [DecidableEq I] [DecidableEq J] :
    channels (f i l) (f k j) v = if k = i ∧ l = j then 1 else 0 := by
  have eqv := (exact_iff_induced f v bound).mpr induced i j k l he
  by_cases correct : k = i ∧ l = j
  · rw [if_pos correct]
    exact eqv.mpr correct
  · rw [if_neg correct]
    have ne : channels (f i l) (f k j) v ≠ 1 := fun h => correct (eqv.mp h)
    rw [count_formula] at ne ⊢
    split
    · rename_i h
      exact False.elim (ne (if_pos h))
    · rfl

-- The rows are 0,...,7. Edges have XOR difference 0,1,2,4.
-- For a nonzero difference split by its bit of i. For zero split by parity.
def eight (i j : Nat) : Nat :=
  match i ^^^ j with
  | 0 => 1 + (i % 2 + i / 2 % 2 + i / 4 % 2) % 2
  | 1 => 3 + i % 2
  | 2 => 5 + i / 2 % 2
  | 4 => 7 + i / 4 % 2
  | _ => 0

def labels := List.range 8

def checkRows (i : Nat) : Bool :=
  ((labels.filter (fun j => eight i j > 0)).length == 4) &&
  ((labels.filter (fun j => eight j i > 0)).length == 4) &&
  labels.all fun j =>
    eight i j ≤ 8 && (eight i j == 0 ||
    labels.all fun k => labels.all fun l =>
      channels (eight i l) (eight k j) 8 == (if k == i && l == j then 1 else 0))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem eight_verified : labels.all checkRows = true := by decide +kernel

#print axioms exact_iff_induced
#print axioms score_on_edge
#print axioms eight_verified
end Matching
