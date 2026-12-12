import Mathlib

/-!
# An additional hypothesis for a reverse elliptic energy estimate

Source: Luis Yanka Annalisc, MathOverflow 409443 (CC BY-SA)
https://mathoverflow.net/questions/409443
Credit: @wtho704

The last paragraph asks for additional assumptions under which the L²
mass on the larger ball is controlled by that on the smaller ball.
Here is one answer in every dimension. Assume a C¹ representative on
the closed unit ball (given by a C¹ extension), and control the L² norm
of the radial derivative x · ∇u by M times the L² norm of u on each
intermediate ball. This compares two quantities on the same ball.
For instance it follows from the scale invariant Rayleigh bound
s² ∫_{B_s} |∇u|² ≤ M² ∫_{B_s} |u|². No lower bound on |u| is needed.

Use the usual quadratic ellipticity convention, correcting the missing
square in the post. The C¹ assumption on this bounded ball gives H¹
membership. WeakEq is the displayed test identity, with integrability
specified. The implication from the extra hypotheses is purely analytic
and works independently of the coefficients.
-/

namespace OMA.S_mo_409443

open MeasureTheory Metric Set
open scoped ContDiff

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

noncomputable def B (d : ℕ) (s : ℝ) := ball (0 : V d) s

noncomputable def mass (u : V d → ℝ) (s : ℝ) : ℝ := ∫ x in B d s, u x ^ 2

noncomputable def radial (u : V d → ℝ) (x : V d) := fderiv ℝ u x x

def WeakEq (A : V d → V d →L[ℝ] V d) (c u : V d → ℝ) : Prop :=
  (∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ B d 1, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A x v) v) ∧
  (∃ C : ℝ, ∀ x ∈ B d 1, 0 < c x ∧ c x ≤ C) ∧
  ∀ φ : V d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B d 1 →
    let a := fun x => inner ℝ (A x (gradient u x)) (gradient φ x)
    let b := fun x => c x * u x * φ x
    IntegrableOn a (B d 1) ∧ IntegrableOn b (B d 1) ∧
      (∫ x in B d 1, a x) + (∫ x in B d 1, b x) = 0

theorem main : ∀ (d : ℕ) (A : V d → V d →L[ℝ] V d) (c u : V d → ℝ),
    WeakEq A c u → ContDiff ℝ 1 u →
    ∀ r R M : ℝ, 0 < r → r < R → R ≤ 1 → 0 < M →
      (∀ s ∈ Icc r R, mass (radial u) s ≤ M^2 * mass u s) →
      mass u R ≤ (R/r)^((d : ℝ) + 2*M) * mass u r := by
  sorry

end OMA.S_mo_409443
