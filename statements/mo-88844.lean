import Mathlib

/-!
# Extension of boundary homeomorphisms over a cobordism

Source: knot, MathOverflow 88844 (CC BY-SA)
https://mathoverflow.net/questions/88844
Credit: @wtho704

When do the two given markings extend to a homeomorphism of the
cylinder onto M? Here is a necessary and sufficient condition using
only finite configurations and a common scale function. Choose any
compatible metrics on the compact surface S and compact cobordism M.
Use a and b for the markings composed with the two boundary inclusions.
The criterion works for general compact metric spaces and arbitrary
markings, so it also covers both prescribed orientation conventions.

A label requests a partner for a point in either space, or prescribes
one of the marked pairs at the bottom or top. A test compares two such
pairs at scale ε. Closeness within r(ε) on either side must imply
closeness within ε on the other side. A single positive scale function
must work for every finite list of tests. Partner choices can be made
afresh for each list. They are stored as arbitrary functions for ease
of indexing, of which only finitely many values are tested. They need
not be continuous, injective, or mutually inverse.
-/

namespace OMA.S_mo_88844

abbrev Cyl (S : Type*) := S × unitInterval
abbrev Label (S M : Type*) := Cyl S ⊕ M ⊕ S ⊕ S
abbrev Partners (S M : Type*) := (Cyl S → M) × (M → Cyl S)
abbrev Scale := {ε : ℝ // 0 < ε}
abbrev Test (S M : Type*) := Label S M × Label S M × Scale

variable {S M : Type*}

def sourcePt (p : Partners S M) : Label S M → Cyl S
  | .inl x => x
  | .inr (.inl y) => p.2 y
  | .inr (.inr (.inl z)) => (z, 0)
  | .inr (.inr (.inr z)) => (z, 1)

def targetPt (a b : S → M) (p : Partners S M) : Label S M → M
  | .inl x => p.1 x
  | .inr (.inl y) => y
  | .inr (.inr (.inl z)) => a z
  | .inr (.inr (.inr z)) => b z

variable [MetricSpace S] [MetricSpace M]

def Pass (a b : S → M) (r : Scale → ℝ) (p : Partners S M) (t : Test S M) : Prop :=
  let d := dist (sourcePt p t.1) (sourcePt p t.2.1)
  let e := dist (targetPt a b p t.1) (targetPt a b p t.2.1)
  (r t.2.2 ≤ d ∨ e ≤ t.2.2.val) ∧ (r t.2.2 ≤ e ∨ d ≤ t.2.2.val)

def FiniteMatching (a b : S → M) : Prop :=
  ∃ r : Scale → ℝ, (∀ ε, 0 < r ε) ∧
    ∀ D : Finset (Test S M), ∃ p : Partners S M, ∀ t ∈ D, Pass a b r p t

theorem main : ∀ {S M : Type*} [MetricSpace S] [MetricSpace M] [CompactSpace S]
    [CompactSpace M] (a b : S → M),
    (∃ H : Cyl S ≃ₜ M, ∀ z : S, H (z, 0) = a z ∧ H (z, 1) = b z) ↔
    FiniteMatching a b := by
  sorry

end OMA.S_mo_88844
