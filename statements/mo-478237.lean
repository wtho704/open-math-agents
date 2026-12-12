import Mathlib

/-!
# Stability of the first Laplace–Beltrami eigenfunction in spherical caps

Source: Clara Torres-Latorre, MathOverflow question 478237 (CC BY-SA)
https://mathoverflow.net/questions/478237
Credit: @wtho704

Use the axial symmetry and the polar equation given in the post. The
first Dirichlet eigenfunction is simple and we choose its positive sign.
Thus it is invariant under all orthogonal transformations fixing the pole.
Conversely a strictly positive regular Dirichlet eigenprofile selects the
first eigenvalue. At the pole the derivative of a smooth radial function
vanishes. The angular radius solves cos θ = L sin θ with 0 < θ < π.

We absorb the square root of the area of the unit (n-2)-sphere into
the radial profile, so integrating its square against sin^(n-2) gives
exactly the full squared L² norm. For comparisons, both profiles are
extended by zero. We state the requested local Lipschitz estimate.
-/

namespace OMA.S_mo_478237

open Real Set MeasureTheory

noncomputable def radius (L : ℝ) := π / 2 - arctan L

noncomputable def mass (n : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ θ in Icc 0 π, u θ ^ 2 * sin θ ^ (n - 2)

def First (n : ℕ) (L : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 (radius L)) ∧
  derivWithin u (Icc 0 (radius L)) 0 = 0 ∧
  (∀ θ ∈ Ico 0 (radius L), 0 < u θ) ∧
  (∀ θ ∈ Icc (radius L) π, u θ = 0) ∧
  mass n u = 1 ∧
  ∃ eig : ℝ, 0 < eig ∧ ∀ θ ∈ Ioo 0 (radius L),
    deriv (deriv u) θ + ((n : ℝ) - 2) * (cos θ / sin θ) * deriv u θ + eig * u θ = 0

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ L₁ L₂ : ℝ, |L₁| < δ → |L₂| < δ → ∀ u v : ℝ → ℝ,
    First n L₁ u → First n L₂ v → Real.sqrt (mass n (u - v)) ≤ C * |L₁ - L₂| := by
  sorry

end OMA.S_mo_478237
