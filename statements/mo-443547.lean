import Mathlib

/-!
# Characterizing the zero-trace horizontal Sobolev space

Source: Houa, MathOverflow 443547 (CC BY-SA)
https://mathoverflow.net/questions/443547
Credit: @wtho704

Use exactly the Lie group hypotheses in the body of the question. On ℝⁿ
we specify a smooth group law with identity 0 and the given generating
left-invariant vector fields. Generation is tested at 0 because evaluation
there identifies the Lie algebra of left-invariant fields with ℝⁿ.
The boundary is locally a continuous graph after a Euclidean rotation.

We use representatives modulo null sets and coordinate Lebesgue measure
(as in exponential coordinates on a Carnot group). The weak derivative
uses the full formal adjoint, so no divergence-free assumption is hidden.
For a general smooth group law the Haar density is smooth and positive.
The support and approximation tests only involve functions supported in
the closure of a bounded domain, on which this change of density gives
equivalent norms. The approximation condition uses the finitely many
component norms separately, equivalently the product Hilbert norm.

Support for an L² class means essential support. Containment in the closed
set Ω̄ is expressed by vanishing almost everywhere on its open complement.
-/

namespace OMA.S_mo_443547

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {m n : ℕ}

noncomputable def axis (i : Fin n) : E n := EuclideanSpace.single i 1

def LieData (op : E n → E n → E n) (inv : E n → E n) (ι : Fin m → Fin n)
    (X : Fin m → E n → E n) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry op) ∧ ContDiff ℝ ∞ inv ∧
  (∀ x y z, op (op x y) z = op x (op y z)) ∧
  (∀ x, op 0 x = x ∧ op x 0 = x ∧ op (inv x) x = 0 ∧ op x (inv x) = 0) ∧
  (∀ j, (ι j).val = j.val ∧ ContDiff ℝ ∞ (X j) ∧ X j 0 = axis (ι j) ∧
    ∀ x y, X j (op x y) = fderiv ℝ (op x) y (X j y)) ∧
  ∀ L : Submodule ℝ (E n → E n), (∀ j, X j ∈ L) →
    (∀ V ∈ L, ∀ W ∈ L, VectorField.lieBracket ℝ V W ∈ L) →
    ∀ v : E n, ∃ V ∈ L, V 0 = v

def ContinuousBoundary (Ω : Set (E n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ v : E n, ‖v‖ = 1 ∧ ∃ g : E n → ℝ,
    Continuous g ∧ g 0 = 0 ∧ ∃ r : ℝ, 0 < r ∧ ∀ y, ‖y-x‖ < r →
      (y ∈ Ω ↔ g ((y-x) - ⟪y-x,v⟫ • v) < ⟪y-x,v⟫)

def Horizontal (X : Fin m → E n → E n) (u : E n → ℝ)
    (D : Fin m → E n → ℝ) : Prop :=
  MemLp u 2 volume ∧ ∀ j, MemLp (D j) 2 volume ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, D j x * φ x) =
        -(∫ x, u x * ∑ i : Fin n,
          fderiv ℝ (fun y => φ y * X j y i) x (axis i))

def ZeroTrace (X : Fin m → E n → E n) (Ω : Set (E n))
    (u : E n → ℝ) (D : Fin m → E n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : E n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ Ω ∧ eLpNorm (u - φ) 2 volume < ENNReal.ofReal ε ∧
      ∀ j, eLpNorm (fun x => D j x - fderiv ℝ φ x (X j x)) 2 volume < ENNReal.ofReal ε

def VanishesOutside (u : E n → ℝ) (S : Set (E n)) : Prop :=
  ∀ᵐ x ∂(volume : Measure (E n)), x ∉ S → u x = 0

theorem main : ∀ {m n : ℕ}, 0 < m → m ≤ n → ∀ (op : E n → E n → E n)
    (inv : E n → E n) (ι : Fin m → Fin n) (X : Fin m → E n → E n),
    LieData op inv ι X → ∀ Ω : Set (E n), IsOpen Ω → Bornology.IsBounded Ω →
    ContinuousBoundary Ω → ∀ (u : E n → ℝ) (D : Fin m → E n → ℝ), Horizontal X u D →
      (ZeroTrace X Ω u D ↔ VanishesOutside u Ω) ∧
      (VanishesOutside u Ω ↔ VanishesOutside u (closure Ω)) := by
  sorry

end OMA.S_mo_443547
