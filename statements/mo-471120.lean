import Mathlib

/-!
# Are there isospectrally equivalent exotic spheres?

Source: discretephenom, MathOverflow question 471120 (CC BY-SA)
https://mathoverflow.net/questions/471120
Credit: @wtho704

We take "different exotic spheres" to mean nondiffeomorphic smooth
manifolds, each homeomorphic but not diffeomorphic to the standard sphere.
We ask for the existence of a pair, as in the last sentence of the post.

On a closed smooth Riemannian manifold use the positive scalar Laplacian.
Its eigenspaces are the smooth solutions of the weak eigenvalue equation
below. Polarizing the squared operator norm of the real-valued differential
gives the cotangent inner product. The intrinsic Hausdorff measure differs
from Riemannian volume by a constant which cancels in this equation.
The spectrum is discrete. For each real eigenvalue parameter we compare
all finite lower bounds on the dimension of the real eigenspace, thereby
including multiplicities.
-/

namespace OMA.S_mo_471120

open Bundle MeasureTheory
open scoped Bundle ContDiff Manifold

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev StdSphere (n : ℕ) := ↥(Metric.sphere (0 : E (n+1)) 1)

def Exotic (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] : Prop :=
  Nonempty (X ≃ₜ StdSphere n) ∧
    ¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) X (StdSphere n) ∞)

section
variable (n : ℕ) {X : Type} [MetricSpace X] [ChartedSpace (E n) X]
  [IsManifold (𝓡 n) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]

noncomputable def energyDensity (u : X → ℝ) (x : X) : ℝ :=
  ‖mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x‖ ^ 2

variable [MeasurableSpace X] [BorelSpace X]

def Eigen (a : ℝ) (u : X → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
  ∀ v : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
    (∫ x, (energyDensity n (u+v) x - energyDensity n (u-v) x) / 4
        ∂Measure.hausdorffMeasure (n : ℝ)) =
      a * ∫ x, u x * v x ∂Measure.hausdorffMeasure (n : ℝ)

def MultiplicityAtLeast (a : ℝ) (k : ℕ) : Prop :=
  ∃ f : Fin k → X → ℝ, LinearIndependent ℝ f ∧ ∀ i, Eigen n a (f i)

end

theorem main : ∃ (n : ℕ) (X Y : Type)
    (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (_ : ChartedSpace (E n) X) (_ : IsManifold (𝓡 n) ∞ X)
    (_ : RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x))
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (E n) (fun x : X => TangentSpace (𝓡 n) x))
    (_ : IsRiemannianManifold (𝓡 n) X)
    (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
    (_ : ChartedSpace (E n) Y) (_ : IsManifold (𝓡 n) ∞ Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace (𝓡 n) y))
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (E n) (fun y : Y => TangentSpace (𝓡 n) y))
    (_ : IsRiemannianManifold (𝓡 n) Y),
  Exotic n X ∧ Exotic n Y ∧ ¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) X Y ∞) ∧
    ∀ (a : ℝ) (k : ℕ),
      MultiplicityAtLeast n (X := X) a k ↔ MultiplicityAtLeast n (X := Y) a k := by
  sorry

end OMA.S_mo_471120
