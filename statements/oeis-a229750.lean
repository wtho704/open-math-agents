import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fin.Basic

/-!
# Four-colorings of a three-column strip with two mistakes

On an n by 3 board, count the arrays with labels 0 through 3 introduced in
row-major order. A mistake is an unordered pair of equal horizontal, vertical
or diagonal neighbors. The array must have exactly two mistakes.

R. H. Hardin defined the sequence in 2013. Colin Barker conjectured the
ordinary generating function and the closed form in 2018.
Source: https://oeis.org/A229750
Credit: @wtho704
-/

namespace OMA.S_oeis_a229750

abbrev Row := Fin 4 × Fin 4 × Fin 4

/-- All possible rows, each listed once in lexicographic order. -/
def rows : List Row :=
  (List.finRange 4).flatMap fun x => (List.finRange 4).flatMap fun y =>
    (List.finRange 4).map fun z => (x, y, z)

/-- All boards of the given height, represented from top to bottom. -/
def boards : ℕ → List (List Row)
  | 0 => [[]]
  | n + 1 => rows.flatMap fun r => (boards n).map (r :: ·)

/-- Data carried from the already read part of the board. -/
structure Boundary where
  prev : Option Row
  used : Fin 5
  left : Fin 3
  deriving DecidableEq

def start : Boundary := ⟨none, 0, 2⟩

def same (i j : Fin 4) : ℕ := if i = j then 1 else 0

/-- Each edge is inspected when its last endpoint is read. There are two
horizontal edges and, if the preceding row exists, seven edges to that row. -/
def mistakes (prev : Option Row) (r : Row) : ℕ :=
  same r.1 r.2.1 + same r.2.1 r.2.2 +
    match prev with
    | none => 0
    | some p =>
      same p.1 r.1 + same p.2.1 r.2.1 + same p.2.2 r.2.2 +
      same p.1 r.2.1 + same p.2.1 r.2.2 + same p.2.1 r.1 + same p.2.2 r.2.1

/-- The next new color must equal the number of colors introduced so far. -/
def advance (s : Boundary) (r : Row) : Option Boundary :=
  let k₁ := max s.used.val (r.1.val + 1)
  let k₂ := max k₁ (r.2.1.val + 1)
  let k₃ := max k₂ (r.2.2.val + 1)
  let e := mistakes s.prev r
  if r.1.val ≤ s.used.val ∧ r.2.1.val ≤ k₁ ∧ r.2.2.val ≤ k₂ ∧ e ≤ s.left.val then
    some ⟨some r, ⟨k₃, by dsimp [k₃,k₂,k₁]; omega⟩,
      ⟨s.left.val - e, by have := s.left.isLt; omega⟩⟩
  else none

/-- Reading a whole board succeeds exactly when the names are admissible
and the two-mistake budget is used up. -/
def accept (s : Boundary) : List Row → Bool
  | [] => s.left == 0
  | r :: rs => match advance s r with
    | none => false
    | some t => accept t rs

def a (n : ℕ) : ℕ := (boards n).countP (accept start)

/-- Barker's generating function, with the offset-one constant term zero,
and his closed form for every board of height at least three. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - PowerSeries.X)^3 * (1 - 2*PowerSeries.X)^3) =
      PowerSeries.X * (1 + 51*PowerSeries.X + 91*PowerSeries.X^2 -
        1118*PowerSeries.X^3 + 1706*PowerSeries.X^4 - 176*PowerSeries.X^5 -
        612*PowerSeries.X^6 - 64*PowerSeries.X^7)) ∧
    (∀ n : ℕ, 2 < n → 8*(a n : ℤ) =
      2*(1732 + 117*(2:ℤ)^n) + (-4084 + 279*(2:ℤ)^n)*(n:ℤ) +
        (484 + 9*(2:ℤ)^n)*(n:ℤ)^2) := by
  sorry

end OMA.S_oeis_a229750
