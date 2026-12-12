import Mathlib

/-!
# Why rapid spectral decay gives Sobolev convergence

Source: geometricK, MathOverflow 470186 (CC BY-SA)
https://mathoverflow.net/questions/470186
Credit: @wtho704

The question asks for the convergence step in the displayed proof of
Roe's Proposition 5.29. Use the given orthogonal spectral decomposition.
Index by distinct eigenvalues l i of D and write b i for the L² norm
of the corresponding section component. GraphFinite means exactly that
each series in the question's squared graph norms converges, since the
j-th series has summands |l i|^(2j) b(i)². Boundedness for all powers
of 1+|l i| is rapid decay including the low modes.

There is no need for a Weyl asymptotic. Use one standard geometric
input, bounded point evaluation in a sufficiently high graph norm
(elliptic estimate followed by Sobolev embedding on the closed
manifold). Choose a unit L² eigensection u i for each eigenvalue.
Use a measurable orthonormal frame of the rank-r bundle, for instance
by partitioning into pieces of trivializing neighborhoods. On finite
linear combinations the squared evaluation estimate takes the form
below by orthogonality, since the sum of the first m+1 squared powers
is bounded by (m+1)(1+|l i|)^(2m). The constant absorbs this factor.
We state the analytic implication for any such system on a finite
measure space. In particular we derive the required summable inverse
power, including a bound for its sum, from evaluation alone.
-/

namespace OMA.S_mo_470186

open MeasureTheory

variable {ι X : Type} {r : ℕ}

noncomputable def w (l : ι → ℝ) (i : ι) := 1 + |l i|

def Rapid (l b : ι → ℝ) : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i, w l i ^ k * |b i| ≤ B

def GraphFinite (l b : ι → ℝ) : Prop :=
  ∀ j : ℕ, Summable (fun i => (|l i| ^ j * |b i|) ^ 2)

def EvalBound (l : ι → ℝ) (u : ι → X → Fin r → ℂ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ (x : X) (j : Fin r) (s : Finset ι) (a : ι → ℂ),
    ‖∑ i ∈ s, a i * u i x j‖ ^ 2 ≤ C * ∑ i ∈ s, (w l i ^ m * ‖a i‖) ^ 2

theorem main :
    ∀ (ι X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (r m : ℕ) (C : ℝ) (l : ι → ℝ) (u : ι → X → Fin r → ℂ), 0 ≤ C →
      (∀ i j, Integrable (fun x => ‖u i x j‖ ^ 2) μ) →
      (∀ i, ∑ j, (∫ x, ‖u i x j‖ ^ 2 ∂μ) = 1) →
      EvalBound l u m C →
      Summable (fun i => ((w l i ^ m) ^ 2)⁻¹) ∧
      (∑' i, ((w l i ^ m) ^ 2)⁻¹) ≤ (r : ℝ) * (μ.real Set.univ * C) ∧
      ∀ b : ι → ℝ, (Rapid l b ↔ GraphFinite l b) ∧
        (Rapid l b → ∀ k : ℕ, Summable (fun i => w l i ^ k * |b i|)) := by
  sorry

end OMA.S_mo_470186
