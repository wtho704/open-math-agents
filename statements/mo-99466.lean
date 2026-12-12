import Mathlib

/-!
# Metric structure and differentiable structure on spheres

Source: J. GE, MathOverflow 99466 (CC BY-SA)
https://mathoverflow.net/questions/99466
Credit: @wtho704

We state the explicit second question about extending an isometry.
Use the standard unit sphere in real n-space. Present a smooth Riemannian
metric by the pullback of the Euclidean metric under a smooth embedding F.
This allows every smooth metric by Nash's isometric embedding theorem.
Smooth maps on the sphere or closed disk have smooth ambient extensions
(as vector-valued maps, by local extension and a partition of unity).
No constraint on their values outside the indicated sets is intended.

At x a great circle of initial velocity u has acceleration -‖u‖² x.
The normal component of its image acceleration is II(u,u). The bilinear
second fundamental form is obtained by polarization. The Gauss equation
computes the sectional curvature on each orthonormal pair in the
pullback metric. For the isometry we use smoothness, bijectivity and
preservation of tangent lengths.
-/

namespace OMA.S_mo_99466

open Set Metric
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def S (n : ℕ) := sphere (0 : E n) 1
def D (n : ℕ) := closedBall (0 : E n) 1

variable {n m : ℕ}

def SphereEmbedding (F : E n → E m) : Prop :=
  ContDiff ℝ ∞ F ∧ InjOn F (S n) ∧
    ∀ x ∈ S n, ∀ u, ⟪x, u⟫_ℝ = 0 → fderiv ℝ F x u = 0 → u = 0

def acceleration (F : E n → E m) (x u : E n) : E m :=
  fderiv ℝ (fun y => fderiv ℝ F y u) x u - ‖u‖ ^ 2 • fderiv ℝ F x x

def SectionalGEOne (F : E n → E m) : Prop :=
  ∀ x ∈ S n, ∃ Q : E n → E m,
    (∀ u, ⟪x, u⟫_ℝ = 0 →
      (∃ w, ⟪x, w⟫_ℝ = 0 ∧ acceleration F x u = Q u + fderiv ℝ F x w) ∧
      (∀ v, ⟪x, v⟫_ℝ = 0 → ⟪Q u, fderiv ℝ F x v⟫_ℝ = 0)) ∧
    ∀ u v, ⟪x, u⟫_ℝ = 0 → ⟪x, v⟫_ℝ = 0 →
      ‖fderiv ℝ F x u‖ = 1 → ‖fderiv ℝ F x v‖ = 1 →
      ⟪fderiv ℝ F x u, fderiv ℝ F x v⟫_ℝ = 0 →
      1 ≤ ⟪Q u, Q v⟫_ℝ - ‖Q (u + v) - Q u - Q v‖ ^ 2 / 4

def SphereIsometry (F : E n → E m) (f : E n → E n) : Prop :=
  ContDiff ℝ ∞ f ∧ BijOn f (S n) (S n) ∧
    ∀ x ∈ S n, ∀ u, ⟪x, u⟫_ℝ = 0 →
      ‖fderiv ℝ F (f x) (fderiv ℝ f x u)‖ = ‖fderiv ℝ F x u‖

def Extends (f : E n → E n) : Prop :=
  ∃ g h : E n → E n, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
    MapsTo g (D n) (D n) ∧ MapsTo h (D n) (D n) ∧
    LeftInvOn h g (D n) ∧ LeftInvOn g h (D n) ∧ EqOn g f (S n)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ (m : ℕ) (F : E n → E m),
    SphereEmbedding F → SectionalGEOne F →
    ∀ f : E n → E n, SphereIsometry F f → Extends f := by
  sorry

end
end OMA.S_mo_99466
