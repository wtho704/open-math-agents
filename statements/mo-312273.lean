import Mathlib

/-!
# An L∞ estimate for the gradient in the no-slip problem

Source: Bourne, MathOverflow 312273 (CC BY-SA)
https://mathoverflow.net/questions/312273
Credit: @wtho704

The question asks how to estimate the velocity gradient, without
specifying the norms on the right. We give two spatial a priori bounds
at any classical time, in the maximum norm over entries. The constants
are independent of the bounded planar domain. Only interior derivatives
are used, and the velocity is represented by its continuous zero extension.

Write U for a componentwise velocity bound. The first inequality uses
a bound A for the pure second derivatives. The second needs only mixed
second derivatives (bound B) and the residual u_t + ∇p - f (bound R).
It uses both the divergence and momentum equations. This gives a bound
without the full Hessian or boundary vorticity. The finiteness of the
gradient supremum is assumed for the absorption step, as for classical
solutions smooth up to the boundary. Its numerical value is not used
in the right hand side.
-/

namespace OMA.S_mo_312273

open Set
abbrev I := Fin 2
abbrev E := I → ℝ
abbrev Scalar := E → ℝ
abbrev Field := I → ℝ → Scalar

noncomputable def D (i : I) (g : Scalar) (x : E) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

noncomputable def residual (u f : Field) (p : ℝ → Scalar) (t : ℝ) (i : I) (x : E) : ℝ :=
  deriv (fun s => u i s x) t + D i (p t) x - f i t x

def Values (Ω : Set E) (u : Field) (t : ℝ) : Set ℝ :=
  {a | ∃ i j : I, ∃ x ∈ Ω, a = |D j (u i t) x|}

def Flow (Ω : Set E) (u f : Field) (p : ℝ → Scalar) (t : ℝ) : Prop :=
  (∀ i, Continuous (u i t) ∧ ∀ x ∉ Ω, u i t x = 0) ∧
  (∀ x ∈ Ω, ∀ i, DifferentiableAt ℝ (u i t) x ∧
    (∀ j, DifferentiableAt ℝ (D j (u i t)) x) ∧
    DifferentiableAt ℝ (fun s => u i s x) t ∧ DifferentiableAt ℝ (p t) x) ∧
  (∀ x ∈ Ω, D 0 (u 0 t) x + D 1 (u 1 t) x = 0) ∧
  (∀ x ∈ Ω, ∀ i, D 0 (D 0 (u i t)) x + D 1 (D 1 (u i t)) x =
    residual u f p t i x + u 0 t x * D 0 (u i t) x + u 1 t x * D 1 (u i t) x)

theorem main : ∀ (Ω : Set E), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    ∀ (u f : Field) (p : ℝ → Scalar) (t : ℝ), Flow Ω u f p t →
    ∀ U : ℝ, 0 ≤ U → (∀ i, ∀ x ∈ Ω, |u i t x| ≤ U) →
    (∀ A : ℝ, 0 < A → (∀ i j, ∀ x ∈ Ω, |D j (D j (u i t)) x| ≤ A) →
      ∀ a ∈ Values Ω u t, a ^ 2 ≤ 2 * U * A) ∧
    (BddAbove (Values Ω u t) → ∀ B R : ℝ, 0 < B → 0 ≤ R →
      (∀ i j k, j ≠ k → ∀ x ∈ Ω, |D j (D k (u i t)) x| ≤ B) →
      (∀ i, ∀ x ∈ Ω, |residual u f p t i x| ≤ R) →
      sSup (Values Ω u t) ≤ 2 * U ^ 2 + Real.sqrt (4 * U ^ 4 + 2 * U * (B + R))) := by
  sorry

end OMA.S_mo_312273
