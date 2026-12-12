import Mathlib

/-!
# A Landau level obstruction to a magnetic Kato–Seiler–Simon inequality

Source: garserdt216, MathOverflow 435883 (CC BY-SA)
https://mathoverflow.net/questions/435883
Credit: @wtho704

Magnetic momenta need not commute. Take the standard radial interpretation
of the proposed extension. For g(ξ) = G(|ξ|²), take the multiplier to be
G(H) for H = (-i∇+A)². We show the displayed type of bound is impossible
already for p = 2 in dimension two, even allowing the constant to depend
on the field, with smooth bounded radial symbols.

Identify the Euclidean plane with ℂ. Fix A(x,y) = (-y/2,x/2), smooth
and locally in every finite Lᵖ. LandauOne is the real and imaginary
parts of Hψ = ψ for real ψ. We use a Schwartz Gaussian, so this is a
classical eigenfunction in the operator domain. Spectral calculus gives
G(H)ψ = G(1)ψ. Set the position multiplier f equal to ψ as well.

The test below is the necessary inequality on this single eigenvector.
Indeed the Hilbert-Schmidt norm dominates the operator norm. A bound
‖f G(H)‖₂ ≤ K ‖f‖₂ ‖g‖₂ would therefore imply
   G(1)² ∫ ψ⁴ ≤ K² (∫ ψ²) (∫ g²) (∫ ψ²).
We exhibit a violation for every C = K². This concerns arbitrary symbols,
and leaves open estimates restricted to particular families such as
monotone functions of the energy.
-/

namespace OMA.S_mo_435883

open MeasureTheory
open scoped ContDiff

noncomputable def X (f : ℂ → ℝ) (z : ℂ) := deriv (fun x => f ⟨x,z.im⟩) z.re
noncomputable def Y (f : ℂ → ℝ) (z : ℂ) := deriv (fun y => f ⟨z.re,y⟩) z.im

def LandauOne (f : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, -X (X f) z - Y (Y f) z + ‖z‖ ^ 2 / 4 * f z = f z ∧
    z.im * X f z - z.re * Y f z = 0

noncomputable def ψ (z : ℂ) := Real.exp (-(‖z‖ ^ 2)/4)
noncomputable def radial (G : ℝ → ℝ) (z : ℂ) := G (‖z‖ ^ 2)
noncomputable def mass (f : ℂ → ℝ) := ∫ z : ℂ, f z ^ 2

theorem main : LandauOne ψ ∧ Integrable (fun z => ψ z ^ 2) ∧
    Integrable (fun z => ψ z ^ 4) ∧
    ∀ C : ℝ, 0 ≤ C → ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ s, 0 ≤ G s ∧ G s ≤ 1) ∧
      G 1 = 1 ∧ Integrable (fun z => radial G z ^ 2) ∧
      C * mass ψ * mass (radial G) * mass ψ < G 1 ^ 2 * ∫ z : ℂ, ψ z ^ 4 := by
  sorry

end OMA.S_mo_435883
