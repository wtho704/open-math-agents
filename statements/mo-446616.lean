import Mathlib

/-!
# Size of the space of global solutions of an eikonal Hamilton–Jacobi equation

Source: Aidan Backus, MathOverflow 446616 (CC BY-SA)
https://mathoverflow.net/questions/446616
Credit: @wtho704

The question asks for sufficient hypotheses on the general Hamiltonian
and an explicit dimension bound. Take classical C¹ solutions on all of
ℝᵈ. The solution set need not be a vector space. We give a bound in
terms of affine lines, as well as an infinite-dimensional criterion.

At x consider the allowed radial values p(x) as p ranges over the zero
fibre H(x,p) = 0. Suppose on a dense connected set U these values are
locally separated, and at one point of U there are at most k of them.
The full solution space then consists of at most k parallel affine lines,
parametrized by the additive constant. In particular its linear span
has dimension at most k + 1. This allows positive-dimensional fibres,
e.g. H(x,p) = p(x)² - ‖x‖⁴ for d ≥ 2 with U the punctured space.
Here the two signs are both attained by ±‖x‖²/2.

In the other direction a field of allowed lines spanned by an exact
one-form with potential of infinite range gives a whole copy of the
polynomial space inside the solution set. For instance this applies
to transport along a fixed direction in dimension at least two.
These are criteria for the general scalar question. They do not aim
to classify all unit cosphere Hamiltonians.
-/

namespace OMA.S_mo_446616

open Set Topology Filter
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Ham (d : ℕ) := E d → (E d →L[ℝ] ℝ) → ℝ
variable {d : ℕ}

def Solution (H : Ham d) (u : E d → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ∀ x, H x (fderiv ℝ u x) = 0

def Normalized (H : Ham d) := {u : E d → ℝ // Solution H u ∧ u 0 = 0}

def Separated (H : Ham d) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝[U] x,
    ∀ p q : E d →L[ℝ] ℝ, H y p = 0 → H y q = 0 → p y = q y ∨ δ ≤ |p y - q y|

theorem main : ∀ (d : ℕ) (H : Ham d),
    (∀ (U : Set (E d)), Dense U → IsPreconnected U → Separated H U →
      ∀ a ∈ U, ∀ (k : ℕ) (b : Fin k → ℝ),
        (∀ p, H a p = 0 → ∃ i, p a = b i) →
        Nonempty (Normalized H ↪ Fin k) ∧
          ∀ u, Solution H u ↔ ∃ v : Normalized H, ∃ c : ℝ, ∀ x, u x = v.val x + c) ∧
    (∀ w : E d → ℝ, ContDiff ℝ 1 w → (Set.range w).Infinite →
      (∀ x, ∀ t : ℝ, H x (t • fderiv ℝ w x) = 0) →
      ∃ T : Polynomial ℝ →ₗ[ℝ] (E d → ℝ), Function.Injective T ∧
        ∀ p, Solution H (T p)) := by
  sorry

end OMA.S_mo_446616
