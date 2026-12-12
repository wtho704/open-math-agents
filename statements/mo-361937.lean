import Mathlib

/-!
# Can a degenerate weighted Lp bound control a Monge–Ampère potential?

Source: Chris, MathOverflow 361937 (CC BY-SA)
https://mathoverflow.net/questions/361937
Credit: @wtho704

We answer the question for the generality of weights in the post. The
potential is normalized by sup φ = 0 as usual. No integrability of a
negative power of the weight, or other control on the degeneracy, is
assumed. A counterexample on one fixed compact Kähler manifold with
one fixed weight disproves such an estimate.

Use CP¹ with ω₀ = i∂∂̄ log(1+|z|²). A radial function is given by two
profiles in s = |z|² and s = |1/z|², agreeing under s ↦ 1/s. Both profiles
must extend smoothly through s = 0. For the full local potential U the
coefficient of i dz ∧ d z̄ is U'(s) + s U''(s). For ω₀ it is (1+s)⁻².
Thus the equation below is exactly the complex Monge–Ampère equation
in dimension one, including positivity by the exponential on the right.

Write w = exp g, so g = log w off the zero set and g = -∞ at the one
exceptional point z = 0. In the radial variable t = s/(1+s), the normalized
Fubini–Study volume pushes forward to dt on (0,1), since dt = ds/(1+s)².
Normalizing volume changes the norms by fixed factors. We also require
the pointwise bound, even at both poles.
-/

namespace OMA.S_mo_361937

open MeasureTheory Set
open scoped ContDiff ENNReal

abbrev Pair := (ℝ → ℝ) × (ℝ → ℝ)

def SmoothPair (v : Pair) : Prop :=
  (∀ s : ℝ, 0 < s → v.1 s = v.2 (1/s)) ∧
  ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ ∞ v.1 s ∧ ContDiffAt ℝ ∞ v.2 s

def ChartEquation (φ f : ℝ → ℝ) : Prop :=
  let U := fun s => φ s + Real.log (1+s)
  ∀ s : ℝ, 0 ≤ s → (1+s)^2 * (deriv U s + s * deriv (deriv U) s) = Real.exp (f s)

def Solution (φ f : Pair) : Prop :=
  SmoothPair φ ∧ SmoothPair f ∧ ChartEquation φ.1 f.1 ∧ ChartEquation φ.2 f.2 ∧
  φ.2 0 = 0 ∧ ∀ s : ℝ, 0 ≤ s → φ.1 s ≤ 0 ∧ φ.2 s ≤ 0

def Controlled (w f : Pair) : Prop :=
  (∀ s : ℝ, 0 ≤ s → Real.exp (f.1 s) * w.1 s ≤ 1 ∧ Real.exp (f.2 s) * w.2 s ≤ 1) ∧
  ∀ p : ℝ≥0∞, 1 < p →
    eLpNorm (fun t : ℝ => Real.exp (f.1 (t/(1-t))) * w.1 (t/(1-t))) p
      (volume.restrict (Ioo 0 1)) ≤ 1

theorem main : ∃ w : Pair, SmoothPair w ∧ w.1 0 = 0 ∧
    (∀ s : ℝ, 0 < s → 0 < w.1 s) ∧ (∀ s : ℝ, 0 ≤ s → 0 < w.2 s) ∧
    ∀ C : ℝ, ∃ φ f : Pair, Solution φ f ∧ Controlled w f ∧ C < |φ.1 0| := by
  sorry

end OMA.S_mo_361937
