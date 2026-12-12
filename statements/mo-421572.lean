import Mathlib

/-!
# Besov space norms at smoothness one

Source: Paul Pfeiffer, MathOverflow question 421572 (CC BY-SA)
https://mathoverflow.net/questions/421572
Credit: @wtho704

We state the explicit conjecture in the final paragraph, equivalence of
the second-difference and gradient-difference norms for p = ∞ and every
finite q. The broader request for a classification gives no conjectured
range of pairs. A positive-dimensional real finite-dimensional inner
product space represents ℝᵈ in any orthonormal coordinates. Scaling
Lebesgue measure has no effect on either essential supremum.

Bound expresses that the norm is at most R. A bounds the L∞ norm and B
bounds the L^q(dh/h) part. We allow any nonnegative majorant m of the
normalized modulus at each scale. Equivalently one can take the least one,
since the unnormalized modulus is nondecreasing, hence measurable. The
exceptional null set for a translation may depend on the translation.
-/

namespace OMA.S_mo_421572

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

def Bound (q : ℝ) (f : E → ℝ) (osc : ℝ → ℝ → Prop) (R : ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B ≤ R ∧ (∀ᵐ x, |f x| ≤ A) ∧
    ∃ m : ℝ → ℝ, (∀ h ∈ Ioc 0 1, 0 ≤ m h ∧ osc h (m h)) ∧
      IntegrableOn (fun h => m h ^ q / h) (Ioc 0 1) ∧
      (∫ h in Ioc (0:ℝ) 1, m h ^ q / h) ≤ B ^ q

def Besov (q : ℝ) (f : E → ℝ) (R : ℝ) : Prop :=
  Bound q f (fun h b => ∀ v : E, ‖v‖ ≤ h →
    ∀ᵐ x, |2 * f x - f (x + v) - f (x - v)| ≤ h * b) R

def WithGradient (q : ℝ) (f : E → ℝ) (g : E → E) (R : ℝ) : Prop :=
  Bound q f (fun h b => ∀ v : E, ‖v‖ ≤ h →
    ∀ᵐ x, ‖g (x + v) - g x‖ ≤ b) R

def WeakGradient (f : E → ℝ) (g : E → E) : Prop :=
  LocallyIntegrable g volume ∧
  ∀ v : E, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x v) = -∫ x, ⟪g x, v⟫_ℝ * φ x

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)], ∀ q : ℝ, 1 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℝ) (R : ℝ),
      (Besov q f R → (∃ g, WeakGradient f g) ∧
        ∀ g, WeakGradient f g → WithGradient q f g (C * R)) ∧
      (∀ g, WeakGradient f g → WithGradient q f g R → Besov q f (C * R)) := by
  sorry

end OMA.S_mo_421572
