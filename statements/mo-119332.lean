import Mathlib

/-!
# Extending a simple disk metric to a Zoll sphere

Source: alvarezpaiva, MathOverflow 119332 (CC BY-SA)
https://mathoverflow.net/questions/119332
Credit: @wtho704

Take the closed unit n-disk and the unit n-sphere, including the original
n = 2 question. Smooth tensors and maps are given by ambient extensions.
On the sphere extend a tangent metric by giving the normal unit length
orthogonally. Only the tangent restriction enters the geodesic equation.

The residual is twice the metric pairing of covariant acceleration with
a test vector, by the Koszul formula. On the sphere test tangentially.
In disk coordinates the linearization of the geodesic equation is the
Jacobi equation. Strict boundary convexity uses the second derivative of
the defining function (|x|² - 1)/2 along a tangent geodesic.
-/

namespace OMA.S_mo_119332

open Set
open scoped ContDiff InnerProductSpace

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Tensor (n : ℕ) := V n → V n →L[ℝ] V n →L[ℝ] ℝ

variable {n : ℕ}

def MetricOn (g : Tensor n) (A : Set (V n)) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ x ∈ A, (∀ u v, g x u v = g x v u) ∧
    ∀ u, u ≠ 0 → 0 < g x u u

noncomputable def residual (g : Tensor n) (x v a w : V n) : ℝ :=
  2 * g x a w + 2 * fderiv ℝ g x v v w - fderiv ℝ g x w v v

def StrictBoundary (g : Tensor n) : Prop :=
  ∀ x v a : V n, ‖x‖ = 1 → ⟪x, v⟫_ℝ = 0 → v ≠ 0 →
    (∀ w, residual g x v a w = 0) → 0 < ⟪v, v⟫_ℝ + ⟪x, a⟫_ℝ

def NoConjugate (g : Tensor n) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ c J : ℝ → V n, ContDiff ℝ 2 c → ContDiff ℝ 2 J →
    (∀ t ∈ Icc 0 L, ‖c t‖ ≤ 1 ∧ g (c t) (deriv c t) (deriv c t) = 1 ∧
      ∀ w, residual g (c t) (deriv c t) (deriv (deriv c) t) w = 0) →
    (∀ t ∈ Icc 0 L, ∀ w, deriv (fun s : ℝ =>
      residual g (c t + s • J t) (deriv c t + s • deriv J t)
        (deriv (deriv c) t + s • deriv (deriv J) t) w) 0 = 0) →
    J 0 = 0 → J L = 0 → ∀ t ∈ Icc 0 L, J t = 0

def SphereGeodesic (h : Tensor n) (c : ℝ → V n) : Prop :=
  ContDiff ℝ 2 c ∧ ∀ t, ‖c t‖ = 1 ∧ h (c t) (deriv c t) (deriv c t) = 1 ∧
    ∀ w, ⟪c t, w⟫_ℝ = 0 →
      residual h (c t) (deriv c t) (deriv (deriv c) t) w = 0

def Zoll (h : Tensor n) : Prop :=
  MetricOn h {x | ‖x‖ = 1} ∧ ∃ L : ℝ, 0 < L ∧
    ∀ c : ℝ → V n, SphereGeodesic h c → Function.Periodic c L ∧ InjOn c (Ico 0 L)

def Embeds (g : Tensor n) (h : Tensor (n+1)) : Prop :=
  ∃ F : V n → V (n+1), ContDiff ℝ ∞ F ∧ InjOn F {x | ‖x‖ ≤ 1} ∧
    ∀ x, ‖x‖ ≤ 1 → ‖F x‖ = 1 ∧
      ∀ u v, h (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) = g x u v

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ g : Tensor n, MetricOn g {x | ‖x‖ ≤ 1} →
    NoConjugate g → StrictBoundary g →
    ∃ h : Tensor (n+1), Zoll h ∧ Embeds g h := by
  sorry

end OMA.S_mo_119332
