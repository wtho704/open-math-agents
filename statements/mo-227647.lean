import Mathlib

/-!
# Sharp periodic Sobolev embedding constants

Source: guacho, MathOverflow 227647 (CC BY-SA)
https://mathoverflow.net/questions/227647
Credit: @wtho704

The request is for the optimal constant, with no proposed value or
specified dimension, period or exponents. We give a dual series formula
and explicit spectral formulas at 1 ≤ q ≤ 2 and at infinity. The
criterion for each candidate constant K also covers failure of the
embedding when the sharp value is infinite.

Use the standard complex Fourier model in d dimensions with normalized
Haar measure and common period L, identifying x with x/L in the unit
torus. The coefficient at k is a(k) times the reciprocal Sobolev weight.
Thus the squared Sobolev norm is ∑ ‖a(k)‖². Omitting k=0 enforces zero
mean. The flag full chooses the inhomogeneous (true) or homogeneous
(false) norm. We use unconditional sums in Lᵠ, and the continuous
representative with the uniform norm for the infinity formula. The
latter is equivalent to the L∞ estimate on trigonometric polynomials
by full support of Haar measure, followed by completion.

The dual formula involves only scalar Fourier coefficients of functionals
in the dual unit ball of Lᵠ. It applies also when 2 < q < ∞.
-/

namespace OMA.S_mo_227647

open MeasureTheory UnitAddTorus
open scoped ENNReal

abbrev Freq (d : ℕ) := {k : Fin d → ℤ // k ≠ 0}

variable {d : ℕ} {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def weight (full : Bool) (L s : ℝ) (k : Freq d) : ℝ :=
  ((if full then (1 : ℝ) else 0) +
    (2 * Real.pi / L) ^ 2 * ∑ j, ((k.val j : ℝ) ^ 2)) ^ (-s / 2)

noncomputable def modes (q : ℝ≥0∞) [Fact (1 ≤ q)] (w : Freq d → ℝ) (k : Freq d) :=
  (w k : ℂ) • mFourierLp q k.val

noncomputable def waves (w : Freq d → ℝ) (k : Freq d) :=
  (w k : ℂ) • mFourier k.val

def Embeds (b : ι → E) (K : ℝ) : Prop :=
  ∀ a : ι → ℂ, Summable (fun k => ‖a k‖ ^ 2) →
    ∃ f : E, HasSum (fun k => a k • b k) f ∧ ‖f‖ ^ 2 ≤ K ^ 2 * ∑' k, ‖a k‖ ^ 2

noncomputable def dualSeries (b : ι → E) : ℝ≥0∞ :=
  ⨆ ℓ : E →L[ℂ] ℂ, ⨆ _ : ‖ℓ‖ ≤ 1, ∑' k, ENNReal.ofReal (‖ℓ (b k)‖ ^ 2)

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (L : ℝ), 0 < L → ∀ (s : ℝ) (full : Bool) (K : ℝ), 0 ≤ K →
    let w : Freq d → ℝ := weight full L s
    (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)],
      (Embeds (modes q w) K ↔ dualSeries (modes q w) ≤ ENNReal.ofReal (K ^ 2)) ∧
      (q ≤ 2 → (Embeds (modes q w) K ↔ ∀ k, w k ^ 2 ≤ K ^ 2))) ∧
    (Embeds (waves w) K ↔ (∑' k, ENNReal.ofReal (w k ^ 2)) ≤ ENNReal.ofReal (K ^ 2)) := by
  sorry

end OMA.S_mo_227647
