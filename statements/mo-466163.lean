import Mathlib

/-!
# Smoothness of the Fréchet function

Source: Yueqi, MathOverflow question 466163 (CC BY-SA)
https://mathoverflow.net/questions/466163
Credit: @wtho704

We state the specific question whether the Fréchet function is necessarily
twice differentiable. The further request for conditions implying smoothness
does not propose particular conditions. Twice differentiability is pointwise
in smooth coordinates, with no extra continuity condition on the Hessian.

We use the induced length distance, so the manifold is connected. The
n-dimensional Hausdorff measure for this distance is Riemannian volume
up to a positive dimension-dependent normalization, absorbed in the density.
-/

namespace OMA.S_mo_466163

open Bundle MeasureTheory
open scoped Bundle ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Twice (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (f : M → ℝ) : Prop :=
  ∀ x : M, let c := chartAt (E n) x
           let g : E n → ℝ := f ∘ c.symm
           DifferentiableAt ℝ g (c x) ∧ DifferentiableAt ℝ (fderiv ℝ g) (c x)

theorem main : ∀ (n : ℕ) (M : Type*) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E n) ∞ (E n)
      (fun x : M => TangentSpace 𝓘(ℝ, E n) x)]
    [IsRiemannianManifold 𝓘(ℝ, E n) M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ],
    (∃ ρ : M → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      μ = (Measure.hausdorffMeasure (n : ℝ)).withDensity (fun y => ENNReal.ofReal (ρ y))) →
    Twice n (fun x : M => ∫ y, dist x y ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_466163
