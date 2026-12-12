import Mathlib

/-!
# Topological restrictions from a bound on the mean curvature ratio

Source: user142700, MathOverflow 182884 (CC BY-SA)
https://mathoverflow.net/questions/182884
Credit: @wtho704

Does making max |∇τ| / min |τ| small impose a topological restriction?
We compare the topological types on which the displayed quotient is
defined with those on which it can be made smaller than a prescribed
positive ε. The denominator must be positive. This separates the effect
of the size bound from the requirement that mean curvature never vanish.
No diameter or area normalization occurs in the question.

M is the underlying compact topological space. The local parameters
supply the smooth structure via the embedded image. A chart from all of
Euclidean space can always be obtained by reparametrizing a chart ball.
A is the derivative of the unit normal along the hypersurface extended by
zero on the normal line. Its trace divided by n is the signed mean
curvature in this sign convention. G is its intrinsic gradient, viewed as
a tangent vector in the ambient Euclidean space.
-/

namespace OMA.S_mo_182884

open Topology
open scoped ContDiff InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Geometry {M : Type} [TopologicalSpace M] (n : ℕ)
    (F N : M → E (n+1)) (H : M → ℝ) (G : M → E (n+1)) : Prop :=
  IsEmbedding F ∧ Continuous H ∧ Continuous G ∧
  ∀ p : M, ∃ φ : E n → M, IsOpenEmbedding φ ∧ φ 0 = p ∧
    ContDiff ℝ ∞ (F ∘ φ) ∧ ContDiff ℝ ∞ (N ∘ φ) ∧ ContDiff ℝ ∞ (H ∘ φ) ∧
    let D := fderiv ℝ (F ∘ φ) 0
    Function.Injective D ∧ ‖N p‖ = 1 ∧ (∀ v, ⟪N p, D v⟫_ℝ = 0) ∧
    (∃ A : E (n+1) →ₗ[ℝ] E (n+1), A (N p) = 0 ∧
      (∀ v, A (D v) = fderiv ℝ (N ∘ φ) 0 v) ∧
      LinearMap.trace ℝ _ A = (n : ℝ) * H p) ∧
    ⟪G p, N p⟫_ℝ = 0 ∧ (∀ v, ⟪G p, D v⟫_ℝ = fderiv ℝ (H ∘ φ) 0 v)

/-- The all-pairs inequality compares the maximum of the numerator
with the minimum of the denominator, attained by compactness. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (M : Type) [TopologicalSpace M]
    [CompactSpace M] [Nonempty M], ∀ ε : ℝ, 0 < ε →
    ((∃ F N H G, Geometry (M := M) n F N H G ∧ ∀ p, H p ≠ 0) ↔
     ∃ F N H G, Geometry (M := M) n F N H G ∧ ∀ p q, ‖G p‖ < ε * |H q|) := by
  sorry

end OMA.S_mo_182884
