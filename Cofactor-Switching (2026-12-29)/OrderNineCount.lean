import Std

/-!
Independent executable for the order-nine table.
Run this file with Lean 4.36.0 using "lean --run OrderNineCount.lean".
It checks the finite count, separately from the kernel proofs for the other orders.
-/
namespace OrderNine

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

-- Enumerate increasing subsets with no repetition.
def choose : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 => ((choose xs k).map (x :: ·)) ++ choose xs (k+1)

-- Bit b records entry (0,0). When b=0, vertices 1 and 2 must meet in column zero.
def complete (b : Nat) : List Nat → (Nat → Nat) → Graph → List Graph
  | [], _, es => [es]
  | u::us, deg, es =>
    let openNodes := us.filter fun v => decide (0 < deg v) && !(b == 0 && u == 1 && v == 2)
    (choose openNodes (deg u)).flatMap fun vs =>
      complete b us (fun w => if vs.contains w then deg w - 1 else deg w)
        ((vs.map fun v => (u,v)) ++ es)

def casesOf (b h : Nat) : List Graph :=
  let marked := (List.range h).map (· + 1)
  let ordinary := (List.range (4 + b - h)).map (· + (3-b))
  let nbr := marked ++ ordinary
  let deg := fun i => 2 + (if i ≤ 2-b then 1 else 0) - (if nbr.contains i then 1 else 0)
  complete b (List.range 8 |>.map (· + 1)) deg (nbr.map fun i => (0,i))

def gram (es : Graph) : Array Int := Id.run do
  let mut a := #[]
  for i in [0:9] do
    for j in [0:9] do
      let x : Int := if i == j then (if i == 0 then 2 else 3)
        else if es.contains (min i j, max i j) then 0 else 1
      a := a.push x
  return a

-- Fraction-free elimination with row pivoting. All divisions are checked.
def determinant (g : Array Int) : Option Int := Id.run do
  let mut a := g
  let mut sign : Int := 1
  let mut last : Int := 1
  for k in [0:8] do
    let mut p := k
    for i in [k:9] do
      if a[9*p+k]! == 0 && a[9*i+k]! != 0 then p := i
    if a[9*p+k]! == 0 then return some 0
    if p != k then
      sign := -sign
      for j in [k:9] do
        let save := a[9*p+j]!
        a := a.set! (9*p+j) a[9*k+j]!
        a := a.set! (9*k+j) save
    let pivot := a[9*k+k]!
    for i in [k+1:9] do
      for j in [k+1:9] do
        let x := pivot * a[9*i+j]! - a[9*i+k]! * a[9*k+j]!
        if last == 0 || x % last != 0 then return none
        a := a.set! (9*i+j) (x / last)
    last := pivot
  return some (sign * a[80]!)

def runCase (b h expected : Nat) : IO Unit := do
  let graphs := casesOf b h
  if graphs.length != expected then throw (IO.userError "Unexpected graph count")
  let mut hits : Nat := 0
  for es in graphs do
    if es.length != 11 then throw (IO.userError "Unexpected degree sum")
    match determinant (gram es) with
    | none => throw (IO.userError "Inexact elimination")
    | some d => if d == 1 then hits := hits + 1
  IO.println s!"b={b} h={h} graphs={graphs.length} det_one={hits}"
  if hits != 0 then throw (IO.userError "A determinant equals one")

end OrderNine

def main : IO Unit := do
  OrderNine.runCase 1 0 215
  OrderNine.runCase 0 0 80
  OrderNine.runCase 0 1 273
  OrderNine.runCase 0 2 710
