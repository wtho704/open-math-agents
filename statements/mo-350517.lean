import Mathlib

/-!
# Filtered restriction of a primitive to a compact Kähler fiber

Source: AG practitioner, MathOverflow 350517 (CC BY-SA)
https://mathoverflow.net/questions/350517
Credit: @wtho704

Use the smooth complex-valued de Rham complexes of X and X₀. We give the
cochain statement in generality so it works without a Kähler hypothesis
on X. In the application A.piece i j is the space of smooth (i,j)-forms
and d = ∂ + ∂̄. F^p in degree k sums the pieces with i ≥ p and i+j=k.

Two standard geometric inputs are made explicit.
* A smooth family of compact Kähler manifolds is taken in the usual sense
  of a proper holomorphic submersion. By Ehresmann's theorem and smooth
  triviality over the contractible disk it admits a smooth retraction
  r onto X₀. Restriction i* preserves bidegrees and has the cochain
  section r*. The section need only preserve total degree.
* The compact Kähler ∂∂̄ lemma on X₀ in the formulation recalled in the
  question writes an exact pure form there as ∂̄∂σ.

The question asks for membership in F^p only after restriction to X₀.
We also state the freedom to prescribe that restriction among primitives
on X₀, including when p or q is zero.
-/

namespace OMA.S_mo_350517

noncomputable section

variable (E : Type) [AddCommGroup E] [Module ℂ E]

structure Forms where
  piece : ℤ → ℤ → Submodule ℂ E
  negative : ∀ i j, i < 0 ∨ j < 0 → piece i j = ⊥
  hol : E →ₗ[ℂ] E
  anti : E →ₗ[ℂ] E
  holType : ∀ i j u, u ∈ piece i j → hol u ∈ piece (i + 1) j
  antiType : ∀ i j u, u ∈ piece i j → anti u ∈ piece i (j + 1)
  holSq : ∀ u, hol (hol u) = 0
  antiSq : ∀ u, anti (anti u) = 0
  mixed : ∀ u, hol (anti u) + anti (hol u) = 0

variable {E} {F : Type} [AddCommGroup F] [Module ℂ F]

def Forms.d (A : Forms E) : E →ₗ[ℂ] E := A.hol + A.anti

def degree (A : Forms E) (k : ℤ) : Submodule ℂ E :=
  ⨆ i : ℤ, A.piece i (k - i)

def filtration (A : Forms E) (p k : ℤ) : Submodule ℂ E :=
  ⨆ i : ℤ, ⨆ (_ : p ≤ i), A.piece i (k - i)

def DDbar (B : Forms F) : Prop :=
  ∀ (p q : ℕ) (u : F), u ∈ B.piece p q → (∃ v, B.d v = u) →
    ∃ σ ∈ B.piece (p - 1 : ℤ) (q - 1 : ℤ), B.anti (B.hol σ) = u

structure Pullbacks (A : Forms E) (B : Forms F) where
  restrict : E →ₗ[ℂ] F
  extend : F →ₗ[ℂ] E
  pure : ∀ i j u, u ∈ A.piece i j → restrict u ∈ B.piece i j
  restrictDegree : ∀ k u, u ∈ degree A k → restrict u ∈ degree B k
  extendDegree : ∀ k u, u ∈ degree B k → extend u ∈ degree A k
  restrictD : ∀ u, B.d (restrict u) = restrict (A.d u)
  extendD : ∀ u, A.d (extend u) = extend (B.d u)
  sectionLaw : ∀ u, restrict (extend u) = u

theorem main :
    ∀ (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
      (A : Forms E) (B : Forms F) (P : Pullbacks A B), DDbar B →
    ∀ (p q : ℕ) (ω : E), ω ∈ A.piece p q →
      let k : ℤ := (p : ℤ) + q - 1
      (∃ u ∈ degree A k, A.d u = ω) →
      (∃ η ∈ degree A k, A.d η = ω ∧ P.restrict η ∈ filtration B p k) ∧
      (∀ β ∈ degree B k, B.d β = P.restrict ω →
        ∃ η ∈ degree A k, A.d η = ω ∧ P.restrict η = β) := by
  sorry

end
end OMA.S_mo_350517
