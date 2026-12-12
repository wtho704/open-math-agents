import Mathlib

/-!
# Compatibility between the source and boundary data for a Helmholtz equation

Source: Capublanca, MathOverflow 359135 (CC BY-SA)
https://mathoverflow.net/questions/359135
Credit: @wtho704

We state (i)–(iii) of the original question. The constant is independent
of the datum, with the bounded convex domain and the spectral parameter fixed.

On a possibly nonsmooth boundary, use the H² trace space interpretation of
H^{3/2}(∂Ω), with the quotient norm from global H² extensions. This specifies
the convention at the endpoint where boundary chart definitions can differ.
In dimension three every H² function has a continuous representative.
The forcing vanishes almost everywhere on Ω, equivalently one can choose
a representative vanishing there. In Mathlib's Fourier convention the
symbol of the negative Laplacian is 4π²‖ξ‖².
-/

namespace OMA.S_mo_359135

open MeasureTheory FourierTransform

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev L2 := Lp (α := Space) ℂ 2

def symbol (ξ : Space) : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

def weighted (u : L2) (ξ : Space) : ℂ :=
  (1 + symbol ξ : ℝ) * (𝓕 u) ξ

def ExtendsH2 (Ω : Set Space) (φ : ↥(frontier Ω) → ℂ) (u : L2) : Prop :=
  MemLp (weighted u) 2 volume ∧
    ∃ v : Space → ℂ, Continuous v ∧ v =ᵐ[volume] ⇑u ∧ ∀ x : ↥(frontier Ω), v x = φ x

def traceNorm (Ω : Set Space) (φ : ↥(frontier Ω) → ℂ) : ℝ :=
  sInf {a : ℝ | ∃ u : L2, ExtendsH2 Ω φ u ∧ a = (eLpNorm (weighted u) 2 volume).toReal}

theorem main : ∀ Ω : Set Space, Ω.Nonempty → IsOpen Ω → Convex ℝ Ω →
    Bornology.IsBounded Ω → ∀ z : ℂ, z.im ≠ 0 →
    ∃ C : ℝ, 0 < C ∧ ∀ φ : ↥(frontier Ω) → ℂ, (∃ w : L2, ExtendsH2 Ω φ w) →
      ∃ f u : L2, (∀ᵐ x ∂volume.restrict Ω, f x = 0) ∧
        ‖f‖ ≤ C * traceNorm Ω φ ∧ ExtendsH2 Ω φ u ∧
        ∀ᵐ ξ ∂volume, ((symbol ξ : ℂ) - z) * (𝓕 u) ξ = (𝓕 f) ξ := by
  sorry

end
end OMA.S_mo_359135
