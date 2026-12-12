import Mathlib

/-!
# Orthogonality for a Dirichlet problem with arbitrary bounded data

Source: Craig, MathOverflow 133996 (CC BY-SA)
https://mathoverflow.net/questions/133996
Credit: @wtho704

We state the question in the last paragraph, with λ fixed. The issue is
whether the equation as printed (no additional projection term) can be
solved for every bounded datum subject to the stated orthogonality to a
nonzero v. For fixed λ the weights are bounded above and away from zero.
No uniform estimate or specified dependence on λ is needed for this question.

Use real weak Dirichlet solutions, with the Dirichlet inner product on H¹₀.
The zero boundary condition uses the closure of the gradient graph on
compactly supported smooth functions. We give the weak equation in the
symmetric form, recording also its distributional form on smooth tests.
The potential term in the weak form must be integrable.

For v in H¹₀, nonvanishing can be detected by some pairing with -Δψ,
ψ smooth and compactly supported: these are the Dirichlet inner products
against a dense set, and the Dirichlet norm is a norm on a bounded domain.
-/

namespace OMA.S_mo_133996

open MeasureTheory Filter Set Laplacian
open scoped ContDiff Topology InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def Test (Ω : Set (E n)) (ψ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

def H10 (Ω : Set (E n)) (v : E n → ℝ) (V : E n → E n) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ MemLp V 2 (volume.restrict Ω) ∧
  ∃ ψ : ℕ → E n → ℝ, (∀ k, Test Ω (ψ k)) ∧
    Tendsto (fun k => eLpNorm (ψ k - v) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (gradient (ψ k) - V) 2 (volume.restrict Ω)) atTop (𝓝 0)

noncomputable def L (C ψ : E n → ℝ) (x : E n) : ℝ := -(Δ ψ) x - C x * ψ x

def Solves (Ω : Set (E n)) (C f u : E n → ℝ) (U : E n → E n) : Prop :=
  H10 Ω u U ∧ MemLp u ⊤ (volume.restrict Ω) ∧
  (∀ ψ, Test Ω ψ → (∫ x in Ω, f x * ψ x) = ∫ x in Ω, L C ψ x * u x) ∧
  ∀ w W, H10 Ω w W →
    IntegrableOn (fun x => C x * (u x * w x)) Ω ∧
    (∫ x in Ω, f x * w x) =
      (∫ x in Ω, ⟪U x, W x⟫_ℝ) - ∫ x in Ω, C x * (u x * w x)

theorem main : ∀ (n : ℕ), 0 < n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
    Bornology.IsBounded Ω → (0 : E n) ∈ Ω →
    ∀ C v : E n → ℝ, ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, 0 < C x) →
    ContDiffOn ℝ ∞ v Ω → ∀ V, H10 Ω v V →
    (∃ ψ, Test Ω ψ ∧ (∫ x in Ω, -(Δ ψ) x * v x) ≠ 0) →
    ¬ ∀ f : E n → ℝ, MemLp f ⊤ (volume.restrict Ω) →
        ∃ u U, Solves Ω C f u U ∧ (∫ x in Ω, ⟪U x, V x⟫_ℝ) = 0 := by
  sorry

end OMA.S_mo_133996
