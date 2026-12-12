import Mathlib

/-!
# From nonnegative sectional curvature to positive sectional curvature

Source: Jialong Deng, MathOverflow 264083 (CC BY-SA)
https://mathoverflow.net/questions/264083
Credit: @wtho704

Take path components for the usual smooth topology on the space of
metrics of the standard sphere. By Nash, each metric separately can be
represented by a smooth isometric embedding into a Euclidean space.
The embedding extends smoothly as a vector-valued map off the sphere.
The Gauss equation computes sectional curvature on orthonormal pairs
from the normal component Q of the image acceleration of a great circle.

Metric coefficients are evaluated on projections of ambient vectors.
Extend them to an annulus by radial retraction. On the compact sphere
continuity in the smooth topology amounts to joint continuity in time and
position of every spatial derivative of these extended coefficients.
The embeddings can vary arbitrarily with time. Only the metrics must
form a continuous path, with no quotient by diffeomorphisms.
-/

namespace OMA.S_mo_264083

open Set Metric
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def S (n : ℕ) := sphere (0 : E n) 1


variable {n m : ℕ}

def SphereEmbedding (F : E n → E m) : Prop :=
  ContDiff ℝ ∞ F ∧ InjOn F (S n) ∧
    ∀ x ∈ S n, ∀ u, ⟪x, u⟫_ℝ = 0 → fderiv ℝ F x u = 0 → u = 0

def acceleration (F : E n → E m) (x u : E n) : E m :=
  fderiv ℝ (fun y => fderiv ℝ F y u) x u - ‖u‖ ^ 2 • fderiv ℝ F x x

def Sectional (P : ℝ → Prop) (F : E n → E m) : Prop :=
  ∀ x ∈ S n, ∃ Q : E n → E m,
    (∀ u, ⟪x, u⟫_ℝ = 0 →
      (∃ w, ⟪x, w⟫_ℝ = 0 ∧ acceleration F x u = Q u + fderiv ℝ F x w) ∧
      (∀ v, ⟪x, v⟫_ℝ = 0 → ⟪Q u, fderiv ℝ F x v⟫_ℝ = 0)) ∧
    ∀ u v, ⟪x, u⟫_ℝ = 0 → ⟪x, v⟫_ℝ = 0 →
      ‖fderiv ℝ F x u‖ = 1 → ‖fderiv ℝ F x v‖ = 1 →
      ⟪fderiv ℝ F x u, fderiv ℝ F x v⟫_ℝ = 0 →
      P (⟪Q u, Q v⟫_ℝ - ‖Q (u + v) - Q u - Q v‖ ^ 2 / 4)

abbrev Coefficients (n : ℕ) := E n → E n → E n → ℝ

def proj (x u : E n) := u - ⟪x, u⟫_ℝ • x

def MetricWith (P : ℝ → Prop) (g : Coefficients n) : Prop :=
  ∃ (m : ℕ) (F : E n → E m), SphereEmbedding F ∧ Sectional P F ∧
    ∀ x ∈ S n, ∀ u v, g x u v =
      ⟪fderiv ℝ F x (proj x u), fderiv ℝ F x (proj x v)⟫_ℝ

def ContinuousFamily (g : ℝ → Coefficients n) : Prop :=
  ∀ (u v : E n) (j : ℕ),
    ContinuousOn (fun z : ℝ × E n =>
      iteratedFDeriv ℝ j (fun y : E n => g z.1 (‖y‖⁻¹ • y) u v) z.2)
      (Icc (0 : ℝ) 1 ×ˢ S n)

theorem main : ∀ d : ℕ, 7 ≤ d → ∀ g₀ : Coefficients (d + 1),
    MetricWith (0 ≤ ·) g₀ → ∃ g : ℝ → Coefficients (d + 1),
      ContinuousFamily g ∧ EqOn (g 0) g₀ (S (d + 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MetricWith (0 ≤ ·) (g t)) ∧
      MetricWith (0 < ·) (g 1) := by
  sorry

end
end OMA.S_mo_264083
