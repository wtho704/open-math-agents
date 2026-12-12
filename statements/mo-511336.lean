import Mathlib

/-!
# Isometry algebra dimension gap

Source: phenolphthalein, MathOverflow 511336 (CC BY-SA)
https://mathoverflow.net/questions/511336
Credit: @wtho704

We ask for the two gaps singled out in the question, for the Lie algebra
of Killing fields on a connected spacetime (which can itself be a
connected open neighborhood). Fields need not be complete. Independence
is over the real numbers, as fields on that domain. The same gap for
germs follows by restricting finitely many representatives to a common
connected neighborhood.

Use a proper smooth Whitney embedding of the domain in a Euclidean space.
The image is a closed regular submanifold. The metric on tangent vectors
and the vector fields can be smoothly extended to the ambient space by
tubular neighborhoods and cutoffs. The Lie derivative formula below is
the derivative of the pullback along the local flow, tested on tangent
vectors. Only the restrictions on the submanifold enter this derivative.
-/

namespace OMA.S_mo_511336

open Filter Set
open scoped ContDiff Topology InnerProductSpace

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Form (m : ℕ) := E m →L[ℝ] E m →L[ℝ] ℝ

variable {m : ℕ}

def Tangent (M : Set (E m)) (p v : E m) : Prop :=
  ∃ c : ℝ → E m, c 0 = p ∧ (∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ M) ∧ HasDerivAt c v 0

/-- One negative and k positive directions. -/
def Spacetime (k : ℕ) (M : Set (E m)) (g : E m → Form m) : Prop :=
  k + 1 ≤ m ∧ IsClosed M ∧ IsConnected M ∧ ContDiff ℝ ∞ g ∧
    ∀ p ∈ M,
      (∃ f : E m → E (m - (k + 1)), ContDiff ℝ ∞ f ∧
        Function.Surjective (fderiv ℝ f p) ∧ (∀ᶠ x in 𝓝 p, x ∈ M ↔ f x = 0)) ∧
      ∃ e : E (k + 1) →ₗ[ℝ] E m, Function.Injective e ∧
        (∀ v, Tangent M p v ↔ v ∈ range e) ∧
        ∀ a b, g p (e a) (e b) = ⟪a, b⟫_ℝ - 2 * a 0 * b 0

def Killing (M : Set (E m)) (g : E m → Form m) (X : E m → E m) : Prop :=
  ContDiff ℝ ∞ X ∧ ∀ p ∈ M, Tangent M p (X p) ∧
    ∀ u v, Tangent M p u → Tangent M p v →
      fderiv ℝ (fun y => g y u v) p (X p) +
        g p (fderiv ℝ X p u) v + g p u (fderiv ℝ X p v) = 0

def DimensionAtLeast (M : Set (E m)) (g : E m → Form m) (d : ℕ) : Prop :=
  ∃ X : Fin d → E m → E m, (∀ i, Killing M g (X i)) ∧
    LinearIndependent ℝ (fun i (x : M) => X i x)

theorem main : ∀ (m : ℕ) (M : Set (E m)) (g : E m → Form m),
    (Spacetime 2 M g → DimensionAtLeast M g 5 → DimensionAtLeast M g 6) ∧
    (Spacetime 3 M g → DimensionAtLeast M g 8 → DimensionAtLeast M g 10) := by
  sorry

end OMA.S_mo_511336
