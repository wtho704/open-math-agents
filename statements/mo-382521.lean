import Mathlib

/-!
# Domains in a Duhamel expansion for the Schrödinger equation

Source: Cabbage, MathOverflow 382521 (CC BY-SA)
https://mathoverflow.net/questions/382521
Credit: @wtho704

We state the negative answers in the operator sense of the question.
The algebraic sum acts on the intersection by definition. The first
question explicitly asks about the self-adjoint extension, so we seek
a self-adjoint closure with strictly larger domain.

For the remaining questions we require the algebraic sum itself to be
self-adjoint. We ask for an example where a test function in its domain
leaves D(V) under free evolution. This rules out both choices of X in
the question, since already the first product exp(i s₀ Δ) V exp(i s₁ Δ)
is undefined there. We also ask whether even a nonzero common space can
be guaranteed for all products and times. We state the obstruction at
the same first step, allowing the bad time to depend on the vector.
All times used for this obstruction are strictly positive.

Graphs avoid applying unbounded operators outside their domains.
The normalization of the L² Fourier transform in Mathlib gives symbol
4π²|ξ|² for -Δ. The question concerns existence of separate operator
products, independently of any possible weaker meaning of the integrals.
-/

namespace OMA.S_mo_382521

open MeasureTheory
open scoped ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (E d))

variable {d : ℕ}

noncomputable def ft (f : H d) : H d := Lp.fourierTransformₗᵢ (E d) ℂ f

noncomputable def symbol (ξ : E d) : ℂ := Complex.ofReal ((2 * Real.pi * ‖ξ‖) ^ 2)

def NegLap (f g : H d) : Prop :=
  ∀ᵐ ξ ∂volume, ft g ξ = symbol ξ * ft f ξ

def Mult (V : E d → ℝ) (f g : H d) : Prop :=
  ∀ᵐ x ∂volume, g x = (V x : ℂ) * f x

def sumGraph (V : E d → ℝ) : Set (H d × H d) :=
  {p | ∃ g h, NegLap p.1 g ∧ Mult V p.1 h ∧ p.2 = g + h}

def Free (s : ℝ) (f g : H d) : Prop :=
  ∀ᵐ ξ ∂volume, ft g ξ = Complex.exp (-Complex.I * s * symbol ξ) * ft f ξ

def Obstructed (V : E d → ℝ) (f : H d) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∃ g, Free s f g ∧ ¬∃ h, Mult V g h

def Test (f : H d) : Prop :=
  ∃ φ : E d → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (f : E d → ℂ) =ᵐ[volume] φ

theorem main :
    (∃ (d : ℕ) (_ : 0 < d) (V : E d → ℝ) (A : H d →ₗ.[ℂ] H d),
      Measurable V ∧ IsSelfAdjoint A ∧ (A.graph : Set (H d × H d)) = closure (sumGraph V) ∧
      ∃ f ∈ A.domain, ¬((∃ g, NegLap f g) ∧ (∃ h, Mult V f h))) ∧
    (∃ (d : ℕ) (_ : 0 < d) (V : E d → ℝ) (A : H d →ₗ.[ℂ] H d),
      Measurable V ∧ IsSelfAdjoint A ∧ (A.graph : Set (H d × H d)) = sumGraph V ∧
      (∃ f ∈ A.domain, Test f ∧ Obstructed V f) ∧
      ∀ f : H d, f ≠ 0 → Obstructed V f) := by
  sorry

end OMA.S_mo_382521
