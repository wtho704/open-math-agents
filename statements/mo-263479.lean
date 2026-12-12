import Mathlib

/-!
# Sharp Lp bounds for a given sequence of mollifiers on a closed manifold

Source: S.Z., MathOverflow 263479 (CC BY-SA)
https://mathoverflow.net/questions/263479
Credit: @wtho704

In the questioner's comment on scaling, the desired bound is a number
depending on n times the Sobolev norm, for a *specified* family of
mollifiers. Reindexing changes the growth rate. We give the optimal such
number for each n and also a simpler upper estimate without a supremum.

Use spectral coordinates, in any dimension. Take μ to be Riemannian
volume, λᵢ the nonnegative Laplace eigenvalues with multiplicities and
K n i = Jₙ eᵢ for an orthonormal eigenbasis eᵢ. The isometric coordinates
of φ in H^s are aᵢ = (1+λᵢ)^(s/2) φ̂ᵢ. They range over *all* square
summable sequences. Thus Jₙ φ is the synthesis of a against the images
of the H^s-normalized modes below. No commutation with Δ is assumed.

We work directly with these data. For a smooth kernel on a closed
manifold the displayed square summability holds at each n by rapid
spectral decay (apply any power of 1+Δ in the input variable and use
Weyl growth). The bound works for arbitrary data satisfying just this
summability. This includes nonuniform smoothing scales. Dimension enters
through the spectrum, its multiplicities, the modes and the volume.

The sharp formula tests only finite lists of the known images, against
unit-ball functionals of the output Lp space. This works also at p = ∞.
-/

namespace OMA.S_mo_263479

open MeasureTheory
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure M}

noncomputable def modes (s : ℝ) (lam : ℕ → ℝ) (K : ℕ → Lp ℂ p μ)
    (i : ℕ) : Lp ℂ p μ :=
  (((1 + lam i) ^ (-s / 2) : ℝ) : ℂ) • K i

def Bounds (v : ℕ → Lp ℂ p μ) : Set ℝ :=
  {B | 0 ≤ B ∧ ∀ a : ℕ → ℂ, Summable (fun i => ‖a i‖ ^ 2) →
      Summable (fun i => a i • v i) ∧
      ‖∑' i, a i • v i‖ ≤ B * Real.sqrt (∑' i, ‖a i‖ ^ 2)}

noncomputable def tests (v : ℕ → Lp ℂ p μ) : Set ℝ :=
  {r | ∃ F : StrongDual ℂ (Lp ℂ p μ), ‖F‖ ≤ 1 ∧ ∃ S : Finset ℕ,
     r = Real.sqrt (∑ i ∈ S, ‖F (v i)‖ ^ 2)}

theorem main : ∀ (M : Type*) [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], s < 0 → 2 ≤ p →
    ∀ lam : ℕ → ℝ, (∀ i, 0 ≤ lam i) →
    ∀ K : ℝ → ℕ → Lp ℂ p μ,
    (∀ n, Summable (fun i => ‖modes s lam (K n) i‖ ^ 2)) →
    ∀ n : ℝ, let v := modes s lam (K n)
    IsLeast (Bounds v) (sSup (tests v)) ∧
      sSup (tests v) ≤ Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
  sorry

end OMA.S_mo_263479
