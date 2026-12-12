import Mathlib

/-!
# OEIS A194697 — stabilization at the two corners of the narrow triangle

Source: https://oeis.org/A194697, Omar E. Pol, 3 September 2011.
Credit: @wtho704

A194442 and A194694 count all segments. Their first differences A194443 and
A194695 count the additions at each stage. A194697 is twice A194695.
The two structures below grow independently by the rule of A194270.
The conjecture concerns each fixed column of the triangle in A194443.

The wedge convention follows the drawings linked in https://oeis.org/A194442
and the model of @sturdy4days in statements/oeis-a194443.lean.
For the single corner of https://oeis.org/A194694 use the right corner as
origin. In the large triangle this is the tip (m,m/2) at stage m = 2^k,
with horizontal incoming edge. Translating gives the same side x ≤ 2y.
The old front x+y = 3m/2 becomes x+y = 0. The tip starts the growth, and
subsequent branching takes place strictly beyond the old front. A segment
may finish outside the active region. The incoming edge belongs to the old
triangle and contributes nothing to the new count. This convention gives
all 19 published terms of https://oeis.org/A194695, starting at n = 1.
-/

namespace OMA.S_oeis_a194697

abbrev Point := ℤ × ℤ
abbrev Segment := Point × Point

/-- Store each segment just once, with its lexicographically first endpoint first. -/
def segment (p q : Point) : Segment :=
  if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then (p, q) else (q, p)

/-- Two 135 degree angles with the incoming segment p--q. -/
def fork (p q : Point) : Finset Segment :=
  let x := q.1 - p.1
  let y := q.2 - p.2
  let go := fun a b => segment q (q.1 + a, q.2 + b)
  if x = 0 then {go 1 y, go (-1) y}
  else if y = 0 then {go x 1, go x (-1)}
  else {go x 0, go 0 y}

/-- Only the opposite diagonal of the same unit square can cross the interior. -/
def crosses (s : Finset Segment) (e : Segment) : Bool :=
  let (p, q) := e
  p.1 != q.1 && p.2 != q.2 && decide (segment (p.1, q.2) (q.1, p.2) ∈ s)

/-- All exposed eligible tips branch simultaneously. First reject overlaps
and crossings with old segments, then both members of a new crossing pair. -/
def additions (active : Point → Bool) (s : Finset Segment) : Finset Segment :=
  let tips := s.biUnion fun e => ({e.1, e.2} : Finset Point)
  let proposed := tips.biUnion fun v =>
    let incident := s.filter fun e => e.1 = v ∨ e.2 = v
    if active v && incident.card == 1 then
      incident.biUnion fun e => fork (if e.1 = v then e.2 else e.1) v
    else ∅
  let clear := proposed.filter fun e => e ∉ s ∧ crosses s e = false
  clear.filter fun e => crosses clear e = false

/-- Grow for n further stages after the given initial configuration. -/
def grow (active : Point → Bool) (seed : Segment) : ℕ → Finset Segment
  | 0 => {seed}
  | n + 1 =>
    let old := grow active seed n
    old ∪ additions active old

def wedge (v : Point) : Bool :=
  decide (v ≠ (0, 0) ∧ v.1 ≤ 2 * v.2 ∧ v.2 ≤ 2 * v.1)

def corner (v : Point) : Bool :=
  decide (v = (0, 0) ∨ (0 < v.1 + v.2 ∧ v.1 ≤ 2 * v.2))

/-- https://oeis.org/A194443 has an empty stage 0 and a single diagonal at stage 1. -/
def triangleCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (additions wedge (grow wedge ((0, 0), (1, 1)) n)).card

/-- https://oeis.org/A194695 counts the growth of a single corner from stage 1. -/
def cornerCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (additions corner (grow corner ((-1, 0), (0, 0)) n)).card

def a (n : ℕ) : ℕ := 2 * cornerCount n

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ k : ℕ in Filter.atTop, triangleCount (2 ^ k + n) = a n := by
  sorry

end OMA.S_oeis_a194697
