import Mathlib

/-!
# Integrability of the Hessian of an infinity-harmonic function

Source: Tommi, MathOverflow 162046 (CC BY-SA)
https://mathoverflow.net/questions/162046
Credit: @wtho704

The two questions in "In particular" concern interior regularity. No boundary
data or boundary regularity are given, so we use the local Sobolev and Radon
classes on arbitrary open sets. Work with locally Lipschitz representatives
of W^{1,∞}_loc, hence first derivatives are already locally integrable.
The unnormalized infinity Laplacian is the first of the author's two
equivalent conventions. We impose the viscosity inequalities on C² tests.

The Hessian is distributional, entry by entry. A signed Radon measure on
the open set is represented as a difference of two positive Borel measures
finite on compact subsets there, extended by zero to the ambient space.
This permits infinite total variation near the boundary or at infinity.
-/

namespace OMA.S_mo_162046

open Set MeasureTheory Filter
open scoped ContDiff Topology

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

noncomputable def infinityLap (f : V n → ℝ) (x : V n) : ℝ :=
  let v := gradient f x
  fderiv ℝ (fderiv ℝ f) x v v

def InfinityHarmonic (Ω : Set (V n)) (u : V n → ℝ) : Prop :=
  (∀ x ∈ Ω, ∃ U ∈ 𝓝 x, U ⊆ Ω ∧ ∃ C, LipschitzOnWith C u U) ∧
    ∀ x ∈ Ω, ∀ f : V n → ℝ, ContDiffAt ℝ 2 f x → f x = u x →
      ((∀ᶠ y in 𝓝 x, u y ≤ f y) → 0 ≤ infinityLap f x) ∧
      ((∀ᶠ y in 𝓝 x, f y ≤ u y) → infinityLap f x ≤ 0)

def Test (Ω : Set (V n)) (f : V n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω

noncomputable def entry (Ω : Set (V n)) (u : V n → ℝ)
    (i j : Fin n) (f : V n → ℝ) : ℝ :=
  ∫ x in Ω, u x * fderiv ℝ (fderiv ℝ f) x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def RadonOn (Ω : Set (V n)) (μ : Measure (V n)) : Prop :=
  μ Ωᶜ = 0 ∧ ∀ K ⊆ Ω, IsCompact K → μ K < ⊤

def MeasureHessian (Ω : Set (V n)) (u : V n → ℝ) : Prop :=
  ∀ i j : Fin n, ∃ μ ν : Measure (V n), RadonOn Ω μ ∧ RadonOn Ω ν ∧
    ∀ f, Test Ω f → entry Ω u i j f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν

def IntegrableHessian (Ω : Set (V n)) (u : V n → ℝ) : Prop :=
  ∀ i j : Fin n, ∃ g : V n → ℝ, LocallyIntegrableOn g Ω volume ∧
    ∀ f, Test Ω f → entry Ω u i j f = ∫ x in Ω, g x * f x

theorem main : ∀ n : ℕ, 0 < n → ∀ Ω : Set (V n), IsOpen Ω →
    ∀ u : V n → ℝ, InfinityHarmonic Ω u →
      MeasureHessian Ω u ∧ IntegrableHessian Ω u := by
  sorry

end OMA.S_mo_162046
