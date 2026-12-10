import Std

/-! Finite certificate for extending the specified rank-24 seven-qubit code.
A graph label is a seven-bit integer with qubit 0 in the least significant bit.
All arithmetic in the checks is natural-number or integer arithmetic. -/

namespace SevenQubitExtension

def labels : List Nat := List.range 128

def seedLabel (x : Nat) : Nat :=
  (x % 32) ^^^ ([0, 1, 18, 19] : List Nat)[x / 32]!

def code (x : Nat) : Bool :=
  ([0, 11, 13, 21, 22, 26] : List Nat).contains (seedLabel x)

def critical (x : Nat) : Bool :=
  ([1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 17, 19, 23, 24, 25, 27, 28, 29, 30] :
    List Nat).contains (seedLabel x)

/-- The shift of a graph label and the optional bit giving its sign.
For Y, a constant phase can be omitted in a zero-expectation test. -/
def errors : List (Nat × Option Nat) :=
  (List.range 7).flatMap fun j =>
    let e := 2 ^ j
    let n := ([18, 5, 10, 20, 9, 64, 32] : List Nat)[j]!
    [(e, none), (n, some j), (e ^^^ n, some j)]

def hits (count x : Nat) : Nat :=
  ((errors.take count).filter fun err => code (x ^^^ err.1)).length

def bit (x j : Nat) : Nat := x / 2 ^ j % 2

def amplitude (x : Nat) : Int :=
  if critical x then
    let phase := bit x 0 * bit x 1 + bit x 0 * bit x 3 +
      bit x 2 * bit x 5 + bit x 4 * bit x 6
    if phase % 2 == 0 then 1 else -1
  else 0

/-- Real Walsh character of a seven-bit graph label. -/
def character (mask x : Nat) : Int :=
  let inner := ((List.range 7).map (fun j => bit mask j * bit x j)).sum
  if inner % 2 == 0 then 1 else -1

def charMasks : List Nat := [0, 5, 97, 100]
def nontrivialMasks : List Nat := [5, 97, 100]

def twistedExpectation (mask : Nat) (err : Nat × Option Nat) : Int :=
  (labels.map fun x =>
    let sign : Int := match err.2 with
      | none => 1
      | some j => if bit x j == 0 then 1 else -1
    sign * amplitude x * amplitude (x ^^^ err.1) * character mask x).sum

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem code_dimension : (labels.filter code).length = 24 := by decide

theorem pure : (labels.filter code).all (fun x => hits 21 x == 0) = true := by decide

theorem first_five_frame :
    labels.all (fun x => hits 15 x == (if code x then 0 else if critical x then 3 else 5)) = true := by
  decide

theorem trial_size : (labels.filter critical).length = 80 := by decide

theorem trial_outside : (labels.filter critical).all (fun x => !(code x)) = true := by decide

theorem trial_hits : errors.all (fun err =>
    ((labels.filter critical).filter (fun x => code (x ^^^ err.1))).length == 16) = true := by
  decide

theorem trial_moments : errors.all (fun err => twistedExpectation 0 err == 0) = true := by decide

theorem character_differences : charMasks.all (fun a =>
    charMasks.all (fun b => a == b || nontrivialMasks.contains (a ^^^ b))) = true := by decide

theorem trials_orthogonal : nontrivialMasks.all (fun k =>
    ((labels.filter critical).map (character k)).sum == 0) = true := by decide

theorem projected_columns_orthogonal : nontrivialMasks.all (fun k =>
    errors.all (fun err => (((labels.filter critical).filter
      (fun x => code (x ^^^ err.1))).map (character k)).sum == 0)) = true := by decide

theorem trials_mutually_detect : nontrivialMasks.all (fun k =>
    errors.all (fun err => twistedExpectation k err == 0)) = true := by decide

#print axioms code_dimension
#print axioms pure
#print axioms first_five_frame
#print axioms trial_size
#print axioms trial_outside
#print axioms trial_hits
#print axioms trial_moments
#print axioms character_differences
#print axioms trials_orthogonal
#print axioms projected_columns_orthogonal
#print axioms trials_mutually_detect

end SevenQubitExtension
