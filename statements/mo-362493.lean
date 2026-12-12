import Mathlib

/-!
# Homeomorphisms between a Sobolev space and a probability L² space

Source: AB_IM, MathOverflow 362493 (CC BY-SA)
https://mathoverflow.net/questions/362493
Credit: @wtho704

The question asks what is possible for a Borel probability measure,
with particular interest in bi-Lipschitz homeomorphisms. We state two
negative answers to existence in this generality. Take n = k = p = 1,
so the base and the values of the functions are both real. Write W for
W¹,¹(ℝ) in its completion model, the closed linear span of the graphs
(f,f') of smooth test functions inside L¹ × L¹. We use the max product
norm, equivalent to the sum norm.

A probability measure can have finite support. For the unit point mass
at zero there is no continuous injection, hence no homeomorphism of any
kind. This case falls outside Anderson–Kadec. The second assertion
concerns even measures giving an infinite-dimensional Hilbert space.
There is no bi-Lipschitz embedding for any of the stated measures.
It leaves the ordinary homeomorphism in the infinite-dimensional case
untouched.
-/

namespace OMA.S_mo_362493

open MeasureTheory
open scoped ContDiff

noncomputable abbrev L := Lp ℝ 1 (volume : Measure ℝ)
abbrev H (μ : Measure ℝ) := Lp ℝ 2 μ

def testGraph : Set (L × L) :=
  {v | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (v.1 : ℝ → ℝ) =ᵐ[volume] f ∧ (v.2 : ℝ → ℝ) =ᵐ[volume] deriv f}

noncomputable def graph : Submodule ℝ (L × L) :=
  (Submodule.span ℝ testGraph).topologicalClosure

abbrev W := ↥graph

theorem main : (¬∃ f : W → H (Measure.dirac 0), Continuous f ∧ Function.Injective f) ∧
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      ¬∃ (f : W → H μ) (a b : ℝ), 0 < a ∧ 0 < b ∧
        ∀ x y, a * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ b * ‖x - y‖ := by
  sorry

end OMA.S_mo_362493
