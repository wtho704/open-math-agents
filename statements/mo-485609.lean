import Mathlib

/-!
# Weighted Sobolev smoothing estimates in the Nash–Moser theorem

Source: Max Payne, MathOverflow 485609 (CC BY-SA)
https://mathoverflow.net/questions/485609
Credit: @wtho704

Do the proposed estimates hold for the given weights on general bounded
domains? The question gives no regularity condition on the boundary.
We test precisely that generality. In particular, the properties of a
decreasing scale have to be checked for the proposed spaces.

Use the integer levels of the sequence in the question, where the given
derivative sums define the norms, and smoothing parameters θ ≥ 1.
Failure already at these levels precludes a family on a real interpolation
scale. Constants may depend on the domain and on both levels.

Inside Ω the distance weight is positive locally, so the weak derivatives
are locally integrable functions. We realize them by ambient functions,
testing only in Ω. The distance to the complement equals distance to the
boundary there. Using the coordinate max norm for distance and the maximum
of finitely many weighted L² norms gives equivalent norms in each fixed
dimension and level. Bound is a norm upper bound. Weak derivatives are
listed recursively in all coordinate directions, including mixed ones.
The last estimate includes differentiability in the target norm.
-/

namespace OMA.S_mo_485609

open MeasureTheory Set Filter
open scoped ContDiff Topology

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Fn (n : ℕ) := E n → ℝ
variable {n : ℕ}

def Weak (Ω : Set (E n)) (i : Fin n) (f g : Fn n) : Prop :=
  ∀ φ : Fn n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, f x * fderiv ℝ φ x (Pi.single i 1)) = -∫ x, g x * φ x

def Weighted (Ω : Set (E n)) (a : ℕ) (f : Fn n) (R : ℝ) : Prop :=
  let w := fun x => (Metric.infDist x Ωᶜ ^ a * f x) ^ 2
  AEStronglyMeasurable f (volume.restrict Ω) ∧ IntegrableOn w Ω ∧ (∫ x in Ω, w x) ≤ R ^ 2

def Levels (Ω : Set (E n)) (a : ℕ) (R : ℝ) : ℕ → Fn n → Prop
  | 0, f => Weighted Ω a f R
  | k + 1, f => Weighted Ω a f R ∧ ∀ i, ∃ g, Weak Ω i f g ∧ Levels Ω a R k g

def Bound (Ω : Set (E n)) (a : ℕ) (f : Fn n) (R : ℝ) : Prop :=
  0 ≤ R ∧ Levels Ω a R (2 * a) f

def Smoothing (Ω : Set (E n)) (S : ℝ → Fn n → Fn n) : Prop :=
  ∀ a b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 1 ≤ θ → ∀ u R, Bound Ω a u R →
    Bound Ω b (S θ u) (C * θ ^ (b - a) * R) ∧
    (b ≤ a → Bound Ω b (S θ u - u) (C * θ ^ ((b : ℝ) - a) * R)) ∧
    ∃ v : Fn n, Bound Ω b v (C * θ ^ ((b : ℝ) - a - 1) * R) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        1 ≤ θ + h → Bound Ω b (h⁻¹ • (S (θ + h) u - S θ u) - v) ε

theorem main : ¬ (∀ n : ℕ, 0 < n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
    Bornology.IsBounded Ω → ∃ S, Smoothing Ω S) := by
  sorry

end OMA.S_mo_485609
