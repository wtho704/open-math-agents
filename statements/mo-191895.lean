import Mathlib

/-!
# Maximal ergodic inequality for a positive power-bounded operator

Source: Alan, MathOverflow 191895 (CC BY-SA)
https://mathoverflow.net/questions/191895
Credit: @wtho704

The question cites Akcoglu's inequality for positive contractions
and asks about the power-bounded extension in Krengel's notes.
We take the extension to mean boundedness of the maximal operator
for each fixed positive power-bounded T. The constant can depend on
T and p. Keeping just the conjugate exponent independently of the
power bound would fail already on two atoms. For p=2 the operator
(x,y) ↦ (6y,0) squares to zero, but the second average of (0,1)
has first component 3.

We use the real Lᵖ lattice. The input to every average is |f|,
so this also covers the usual formulation for complex f. Existence
of g majorizing the countably many nonnegative averages with the
indicated norm bound is equivalent to the same estimate for their
pointwise supremum. This avoids assuming in advance that it is in Lᵖ.
Index n corresponds to A_{n+1} in the source.
-/

namespace OMA.S_mo_191895

open MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def average (T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (f : Lp ℝ p μ) (n : ℕ) :=
  (1 / ((n : ℝ) + 1)) • ∑ j ∈ Finset.range (n + 1), (T ^ j) |f|

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)],
      1 < p → p < ⊤ → ∀ T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      (∀ f, 0 ≤ f → 0 ≤ T f) → (∃ M : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ M) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℝ p μ, ∃ g : Lp ℝ p μ,
        (∀ n, average T f n ≤ g) ∧ ‖g‖ ≤ C * ‖f‖ := by
  sorry

end OMA.S_mo_191895
