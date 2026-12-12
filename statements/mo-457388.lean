import Mathlib

/-!
# Can ordinary elliptic regularity be used on a Sobolev graph closure?

Source: user259525, MathOverflow 457388 (CC BY-SA)
https://mathoverflow.net/questions/457388
Credit: @wtho704

The issue raised in the post is whether the output of the closed
operator really is the distributional Df, despite the different inner
product in H^s. We prove this identification for every real order s,
even negative. The maximal extension need not coincide with the minimal
one for this argument. We use the graph closure as clarified by the OP.

Write H^s in isometric L² coordinates via the Bessel potential J^s.
The distribution represented by a coordinate vector F is J^(-s) F.
We include the equivalence with Mathlib's Sobolev membership predicate.
A test is a compactly supported Schwartz function. On these tests use
D and its distributional transpose A, characterized by the bilinear
pairing (no complex conjugation). The transpose identity is all we
need about D for the identification, so it applies also to nonelliptic
operators.

The final implication takes ordinary distributional elliptic regularity
as input, as the question asks whether one may apply it. Smooth means
represented by a smooth function on all compactly supported tests.
-/

namespace OMA.S_mo_457388

open MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev DistSpace (d : ℕ) := 𝓢'(E d, ℂ)
abbrev Test (d : ℕ) := {φ : 𝓢(E d, ℂ) // HasCompactSupport φ}
noncomputable abbrev Coord (d : ℕ) := Lp ℂ 2 (volume : Measure (E d))

variable {d : ℕ}

noncomputable def rep (s : ℝ) : Coord d →L[ℂ] DistSpace d :=
  (besselPotential (E d) ℂ (-s)).comp (Lp.toTemperedDistributionCLM ℂ volume 2)

def Core (D : Test d → Test d) (s : ℝ) : Set (Coord d × Coord d) :=
  {z | ∃ φ : Test d, rep s z.1 = (φ.val : DistSpace d) ∧
    rep s z.2 = ((D φ).val : DistSpace d)}

def Transpose (D A : Test d → Test d) : Prop :=
  ∀ φ ψ, (((D φ).val : DistSpace d) ψ.val) = (φ.val : DistSpace d) (A ψ).val

def Weak (A : Test d → Test d) (u v : DistSpace d) : Prop :=
  ∀ ψ : Test d, v ψ.val = u (A ψ).val

def Smooth (u : DistSpace d) : Prop :=
  ∃ f : E d → ℂ, ContDiff ℝ ∞ f ∧
    ∀ ψ : Test d, u ψ.val = ∫ x, ψ.val x * f x

def Regular (A : Test d → Test d) : Prop :=
  ∀ u v : DistSpace d, Weak A u v → Smooth v → Smooth u

theorem main : ∀ (d : ℕ) (s : ℝ),
    (∀ u : DistSpace d, MemSobolev s 2 u ↔ ∃ F : Coord d, rep s F = u) ∧
    ∀ D A : Test d → Test d, Transpose D A → ∀ z ∈ closure (Core D s),
      Weak A (rep s z.1) (rep s z.2) ∧
      (Regular A → Smooth (rep s z.2) → Smooth (rep s z.1)) := by
  sorry

end OMA.S_mo_457388
