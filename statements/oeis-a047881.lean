import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Sum of knight distances from the corner of a quarter-plane

Clark Kimberling's A047881 sums A049604 over 0 ≤ x,y ≤ n. Every intermediate
square of a knight's walk belongs to the board with corner (0,0), unbounded
in both positive coordinate directions. In particular the corner convention
gives T(1,1) = 4, as in A049604 and in the term a(1) = 10.

Source: https://oeis.org/A047881 and https://oeis.org/A049604
Conjecture: Chai Wah Wu, May 25, 2016.
Credit: @wtho704
-/

namespace OMA.S_oeis_a047881

def offset (k x u : ℕ) : Prop := u = x+k ∨ x = u+k

def knight (x y u v : ℕ) : Prop :=
  (offset 1 x u ∧ offset 2 y v) ∨ (offset 2 x u ∧ offset 1 y v)

/-- An exact-length walk from the corner. Natural coordinates keep every
intermediate square on the board. -/
inductive Reach : ℕ → ℕ → ℕ → Prop where
  | origin : Reach 0 0 0
  | step {m x y u v : ℕ} : Reach m x y → knight x y u v → Reach (m+1) u v

noncomputable def distance (x y : ℕ) : ℕ := sInf {m : ℕ | Reach m x y}

noncomputable def a (n : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (n+1), ∑ y ∈ Finset.range (n+1), (distance x y : ℤ)

theorem main : ∀ n : ℕ, 11 < n →
    a n = a (n-1) + a (n-2) - 2*a (n-5) + a (n-8) + a (n-9) - a (n-10) := by
  sorry

end OMA.S_oeis_a047881
