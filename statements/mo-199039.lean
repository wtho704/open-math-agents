import Mathlib

/-!
# A support estimate for random tempered distributions from Lᵖ continuity

Source: Goulifet, MathOverflow 199039 (CC BY-SA)
https://mathoverflow.net/questions/199039
Credit: @wtho704

Take real Schwartz tests and real tempered distributions, with randomness
on an arbitrary probability space. The question's law on the dual itself
is the special case of the identity random distribution with that law.
LpContinuous asks only for continuity at zero of the characteristic
functional in the indicated norm.

For 1 ≤ p < 2 and a > 1/p - 1/2 we prove that ⟨x⟩^(-a) u has L²-continuous
characteristic functional, where ⟨x⟩ = (1+|x|²)^(1/2). The second conclusion
transfers any L² support estimate to u itself. We use the L² support
principle cited in the question (Hida and Si Si, An Innovation Approach
to Random Fields, Theorem A.2) as an input, in its test norm formulation.
Here N can be any test norm for which that principle gives almost sure
boundedness of the samples. In particular, take N(f) to be the H^s norm
of ⟨x⟩^b f with s,b > 1/2, as in the question. The resulting bound is
for the H^s norm of ⟨x⟩^(b+a) f. Equivalently ⟨x⟩^(-b-a) u belongs to
H^(-s) almost surely. Thus the regularity can be any order below -1/2
and the spatial exponent any order below -1/p. No moment hypothesis
on the law is imposed.
-/

namespace OMA.S_mo_199039

open MeasureTheory
open scoped ENNReal SchwartzMap

abbrev Test := 𝓢(ℝ, ℝ)
abbrev Distribution := Test →L[ℝ] ℝ

noncomputable def weight (a x : ℝ) := (1 + ‖x‖ ^ 2) ^ (a/2)
noncomputable def mult (a : ℝ) : Test →L[ℝ] Test :=
  SchwartzMap.smulLeftCLM ℝ (weight a)

variable {Ω : Type*} [MeasurableSpace Ω]

def RandomField (u : Ω → Distribution) : Prop :=
  ∀ f : Test, Measurable (fun ω => u ω f)

noncomputable def characteristic (μ : Measure Ω) (u : Ω → Distribution) (f : Test) :=
  ∫ ω, Complex.exp (Complex.I * (u ω f : ℂ)) ∂μ

def LpContinuous (μ : Measure Ω) (u : Ω → Distribution) (p : ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : Test,
    (eLpNorm (⇑f) p volume).toReal < δ → ‖characteristic μ u f - 1‖ < ε

def Supported (μ : Measure Ω) (u : Ω → Distribution) (N : Test → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test, |u ω f| ≤ C * N f

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → Distribution), RandomField u → ∀ p a : ℝ, 1 ≤ p → p < 2 → 1/p - 1/2 < a →
    LpContinuous μ u (ENNReal.ofReal p) →
    LpContinuous μ (fun ω => (u ω).comp (mult (-a))) 2 ∧
    ∀ N : Test → ℝ, (∀ v : Ω → Distribution, RandomField v → LpContinuous μ v 2 →
      Supported μ v N) → Supported μ u (fun f => N (mult a f)) := by
  sorry

end OMA.S_mo_199039
