import Mathlib

/-!
# Principal eigenvalue of the Laplacian under volume-preserving mean curvature flow

Source: Enhao Lan, MathOverflow 265511 (CC BY-SA)
https://mathoverflow.net/questions/265511
Credit: @wtho704

Use smooth moving defining functions, negative in the bounded region V(t)
and regular at level zero. This is the level set description of the
smooth embedded flow. Boundedness over compact time intervals excludes
extra components entering from infinity. Differentiating ρ(t,F(t,x)) = 0 gives the normal
speed -∂ₜρ/‖∇ρ‖, independent of the tangential parametrization.
Mean curvature is the sum of principal curvatures, positive on a round
sphere with outward normal. The divergence of the normalized gradient
agrees on the boundary with the tangential trace since the field is unit.
The principal Dirichlet eigenvalue is taken in its Rayleigh characterization.
-/

namespace OMA.S_mo_265511

open Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

variable {n : ℕ}

def region (u : E n → ℝ) : Set (E n) := {x | u x < 0}

def normal (u : E n → ℝ) (x : E n) : E n :=
  ‖gradient u x‖⁻¹ • gradient u x

def H (u : E n → ℝ) (x : E n) : ℝ :=
  LinearMap.trace ℝ (E n) (fderiv ℝ (normal u) x).toLinearMap

def averageH (u : E n → ℝ) : ℝ :=
  (∫ x in frontier (region u), H u x ∂μHE[n]) /
    (μHE[n] (frontier (region u))).toReal

def UniformlyConvex (u : E n → ℝ) : Prop :=
  Convex ℝ (region u) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ frontier (region u), ∀ v, ⟪normal u x, v⟫_ℝ = 0 →
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (normal u) x v, v⟫_ℝ

def Flow (ρ : ℝ → E n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × E n => ρ z.1 z.2) (Ici 0 ×ˢ univ) ∧
  UniformlyConvex (ρ 0) ∧
  (∀ T : ℝ, 0 ≤ T → ∃ R : ℝ, ∀ t ∈ Icc 0 T, region (ρ t) ⊆ Metric.ball 0 R) ∧
  ∀ t ∈ Ici (0 : ℝ), (region (ρ t)).Nonempty ∧ Bornology.IsBounded (region (ρ t)) ∧
    frontier (region (ρ t)) = {x | ρ t x = 0} ∧
    ∀ x ∈ frontier (region (ρ t)), gradient (ρ t) x ≠ 0 ∧
      HasDerivWithinAt (fun s => ρ s x)
        ((H (ρ t) x - averageH (ρ t)) * ‖gradient (ρ t) x‖) (Ici 0) t

def firstEigenvalue (V : Set (E n)) : ℝ :=
  sInf {a : ℝ | ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ V ∧ (∫ x, f x ^ 2) = 1 ∧ a = ∫ x, ‖gradient f x‖ ^ 2}

theorem main : ∀ n : ℕ, 0 < n → ∀ ρ : ℝ → E n → ℝ, Flow ρ →
    ∀ᶠ t in atTop, ∃ a : ℝ, a ≤ 0 ∧
      HasDerivAt (fun s => firstEigenvalue (region (ρ s))) a t := by
  sorry

end
end OMA.S_mo_265511
