import Std

/-!
Finite count identities for the 20-cell phase histogram.
Take N to be a common denominator of the paper-weighted masses.
Each entry of a list is the signed excess 20 * cellCount - N together
with a Boolean marking membership in the event under study.
No parsing, corpus statistics or properties of logarithms are assumed verified.
-/
namespace PhaseMass

abbrev Cell := Int × Bool

def signed : List Cell → Int
  | [] => 0
  | x :: xs => x.1 + signed xs

def selected : List Cell → Int
  | [] => 0
  | x :: xs => (if x.2 then x.1 else 0) + selected xs

def variation : List Cell → Int
  | [] => 0
  | x :: xs => max x.1 (-x.1) + variation xs

theorem contrast (xs : List Cell) :
    2 * selected xs - signed xs ≤ variation xs ∧
    signed xs - 2 * selected xs ≤ variation xs := by
  induction xs with
  | nil => simp [selected, signed, variation]
  | cons x xs ih =>
    obtain ⟨e, flag⟩ := x
    cases flag <;> simp only [selected, signed, variation, Bool.false_eq_true,
      ↓reduceIte] <;> omega

theorem event_bound (xs : List Cell) (z : signed xs = 0) :
    2 * max (selected xs) (-selected xs) ≤ variation xs := by
  have h := contrast xs
  omega

theorem split_excess (N C A : Int) :
    20*C - 3*N = 17*A + (20*(C-A) - 3*(N-A)) := by
  omega

theorem atom_bound (xs : List Cell) (N C A : Int)
    (z : signed xs = 0) (h : selected xs = 20*C - 3*N) (sub : A ≤ C) :
    2 * (20*A - 3*N) ≤ variation xs := by
  have b := event_bound xs z
  omega

#print axioms event_bound
#print axioms split_excess
#print axioms atom_bound
end PhaseMass
