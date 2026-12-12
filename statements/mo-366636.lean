import Mathlib

/-!
# A curvature obstruction to completing a Kähler metric on ℂ²

Source: Robbixmaths, MathOverflow 366636 (CC BY-SA)
https://mathoverflow.net/questions/366636
Credit: @wtho704

The question already gives the complete, dense Fubini–Study chart in ℂP²
at μ = 1. We address the conjecture that no other parameter works. In fact
we obstruct any complete ambient metric space satisfying the two necessary
conditions below, without needing density.

Write the given radial potential as F(x,y), x = |z|², y = |w|². On the real
ray (0,t) the length element is √(F_y + y F_yy) dt. Thus the distance of
two image points in an extension is at most the length of the axis segment.
In the z direction at (0,t) the holomorphic sectional curvature is
-2 F_xx / F_x². Indeed g_{z z̄} = F_x + x F_xx, and both ∂_z g_{z k̄}
vanish at z = 0 (the mixed coefficient is z̄ w F_xy). Hence the quadratic
term in the Kähler curvature formula vanishes, and
-∂_z ∂_z̄ g_{z z̄} = -2 F_xx. We use the complex curvature convention.

In any smooth Kähler extension, the norm of its curvature tensor (up to
a universal factor for conventions) is a continuous bound for the absolute
value of this sectional curvature. The theorem gives the exact parameter
for which even such a continuous bound on the completion is possible.
It computes both invariants by differentiating the original potential.
-/

namespace OMA.S_mo_366636

noncomputable section

def potential (μ x y : ℝ) := Real.log ((1 + x) ^ μ + y)

def speed (μ t : ℝ) : ℝ :=
  let f := potential μ 0
  Real.sqrt (deriv f (t ^ 2) + t ^ 2 * deriv (deriv f) (t ^ 2))

def sectional (μ t : ℝ) : ℝ :=
  let f := fun x => potential μ x (t ^ 2);
  -2 * deriv (deriv f) 0 / (deriv f 0) ^ 2

def axis (t : ℝ) : ℂ × ℂ := (0, (t : ℂ))

theorem main :
    ∀ μ : ℝ, 0 < μ →
      (∀ t : ℝ, speed μ t = 1 / (1 + t ^ 2) ∧
        sectional μ t = 2 + 2 * (1 - μ) / μ * (1 + t ^ 2)) ∧
      ∀ (M : Type) [MetricSpace M] [CompleteSpace M] (ι : ℂ × ℂ → M),
        (∀ s t : ℝ, dist (ι (axis s)) (ι (axis t)) ≤ |∫ u in s..t, speed μ u|) →
        ((∃ B : M → ℝ, Continuous B ∧ ∀ t : ℝ, |sectional μ t| ≤ B (ι (axis t))) ↔
          μ = 1) := by
  sorry

end
end OMA.S_mo_366636
