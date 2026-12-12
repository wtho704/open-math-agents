import Mathlib

/-!
# Positive bottom of the spectrum and finite index

Source: user34154, MathOverflow 132523 (CC BY-SA)
https://mathoverflow.net/questions/132523
Credit: @wtho704

The question asks for existence, including in dimension two, and defines
λ₁ by compactly supported test functions. There is no completeness
hypothesis in the post. We give examples in all positive dimensions under
those assumptions. These examples are incomplete. The question with
an additional completeness hypothesis is separate.

The example sought here is the open unit ball in a horizontal hyperplane
of ℝⁿ × ℝ, written as a graph with zero slope. Its metric in the graph
coordinates is Euclidean. At zero slope the Hessian is the second
fundamental form. We require this whole form to vanish, so in particular
the mean curvature vanishes and the surface is stable on the whole domain
(index zero). This implies the stated stability inequality outside any
compact subdomain.

Tests are extended by zero to ℝⁿ. The norm of their scalar Fréchet
derivative equals the length of the gradient. The integrals over all
space thus give exactly the two integrals in the posted quotient.
-/

namespace OMA.S_mo_132523

open Set MeasureTheory
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def FlatGraph {n : ℕ} (u : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ x ∈ Metric.ball (0 : E n) 1,
    fderiv ℝ u x = 0 ∧ fderiv ℝ (fderiv ℝ u) x = 0

def Test {n : ℕ} (f : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0 : E n) 1

def Quotients (n : ℕ) : Set ℝ :=
  {r | ∃ f : E n → ℝ, Test f ∧ 0 < (∫ x, (f x)^2) ∧
    r = (∫ x, ‖fderiv ℝ f x‖^2) / (∫ x, (f x)^2)}

theorem main : ∀ n : ℕ, 0 < n → ∃ u : E n → ℝ,
    FlatGraph u ∧ (Quotients n).Nonempty ∧ 0 < sInf (Quotients n) := by
  sorry

end OMA.S_mo_132523
