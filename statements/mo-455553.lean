import Mathlib

/-!
# When does the second Chern integral equal the curvature energy?

Source: Mathew George, MathOverflow 455553 (CC BY-SA)
https://mathoverflow.net/questions/455553
Credit: @wtho704

Use the usual integral Chern classes with the i/(2π) normalization
and the complex component norm of curvature in a unitary frame. We
give a necessary and sufficient integrated condition. We retain a
parameter a to allow other normalizations, since the question does not
specify them. In particular a = 8π² tests the displayed formula literally
and a = 1 tests it with 8π² absorbed into the second Chern form.

Here R i j is the (i,j) curvature entry, itself a matrix of (1,1)-form
coefficients. Use ω = i ∑ dzₖ ∧ d̄zₖ at the point. For two such forms
with coefficient matrices A,B (with the factor i understood), wedgePair
is the coefficient of their wedge times n(n-1)ω^(n-2) relative to ω^n.
Thus numerator is the density of 8π² n(n-1) c₂ ∧ ω^(n-2) by the
Chern–Weil polynomial (tr R)² - tr(R ∧ R) with these conventions.
The measure μ below is ω^n. The two stated unitary-frame symmetries
are the only curvature symmetries needed for the contraction. All
quantities integrated are scalar contractions, so a global frame
is unnecessary.

For the necessity and sufficiency of the Einstein hypothesis use
products of constant-curvature complex curves. In a product unitary
frame only Rᵢᵢᵢᵢ = κᵢ is nonzero. Positive curvatures are realized by
rescaling the Fubini–Study metrics on projective lines. A zero is
realized by a flat elliptic curve. The densities are constant, so
pointwise equality is equivalent to the integral identity. In the
usual normalization we compare two metrics on the very same product
of 80 projective lines. In the rescaled convention we include a
three-dimensional non-Einstein example.
-/

namespace OMA.S_mo_455553

open MeasureTheory
open scoped ComplexConjugate

abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ
abbrev Curv (n : ℕ) := Fin n → Fin n → Mat n

variable {n : ℕ}

noncomputable def tr (A : Mat n) := ∑ i, A i i

noncomputable def wedgePair (A B : Mat n) :=
  tr A * tr B - ∑ i, ∑ j, A i j * B j i

def Symmetry (R : Curv n) : Prop :=
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R j i l k = conj (R i j k l)

noncomputable def ric (R : Curv n) : Mat n := fun i j => tr (R i j)
noncomputable def rmSq (R : Curv n) := ∑ i, ∑ j, ∑ k, ∑ l, ‖R i j k l‖ ^ 2
noncomputable def ricSq (R : Curv n) := ∑ i, ∑ j, ‖ric R i j‖ ^ 2
noncomputable def scalSq (R : Curv n) := ‖tr (ric R)‖ ^ 2

noncomputable def numerator (R : Curv n) : ℝ :=
  (wedgePair (ric R) (ric R) - ∑ i, ∑ j, wedgePair (R i j) (R j i)).re

def Einstein (R : Curv n) : Prop :=
  ∃ c : ℝ, ∀ i j, ric R i j = if i = j then (c : ℂ) else 0

noncomputable def productR (κ : Fin n → ℝ) : Curv n := fun i j k l =>
  if i = j then if i = k then if i = l then (κ i : ℂ) else 0 else 0 else 0

noncomputable def family (m : ℕ) (t : ℝ) : Curv (m+1) :=
  productR (Fin.cons t (fun _ : Fin m => (1 : ℝ)))

theorem main :
    (∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (R : X → Curv n) (a : ℝ), (∀ᵐ x ∂μ, Symmetry (R x)) →
      Integrable (fun x => rmSq (R x)) μ → Integrable (fun x => ricSq (R x)) μ →
      Integrable (fun x => scalSq (R x)) μ →
      ((∫ x, numerator (R x) ∂μ) = a * (∫ x, rmSq (R x) ∂μ) ↔
       (∫ x, scalSq (R x) - 2 * ricSq (R x) ∂μ) =
         (a - 1) * (∫ x, rmSq (R x) ∂μ))) ∧
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ ¬Einstein (family 79 t) ∧
      numerator (family 79 t) = 8 * Real.pi ^ 2 * rmSq (family 79 t)) ∧
    (Einstein (family 79 1) ∧
      numerator (family 79 1) ≠ 8 * Real.pi ^ 2 * rmSq (family 79 1)) ∧
    (¬Einstein (family 2 0) ∧ numerator (family 2 0) = rmSq (family 2 0)) := by
  sorry

end OMA.S_mo_455553
