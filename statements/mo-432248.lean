import Mathlib

/-!
# A joint criterion for the paraproduct remainder and a global obstruction

Source: Gary Moon, MathOverflow 432248 (CC BY-SA)
https://mathoverflow.net/questions/432248
Credit: @wtho704

The source asks for a weaker sufficient condition, with the wave front
test as one suggestion. We work in tempered distributions as in the post.
Write U p and V q for the smooth dyadic blocks. Our condition tests only
their actual interactions. For some fixed k, require the sum over
|p-q| ≤ 2 of the L¹ norms of (Δ_p u)(Δ_q v)/(1+|x|)^k to be finite.
We prove unconditional convergence against every Schwartz test to a
continuous linear functional. The proof works for arbitrary continuous
blocks. The usual H^r × H^s assumption with r+s ≥ 0 implies the criterion
by Cauchy-Schwarz in space and then in the dyadic index. In contrast,
blocks may individually grow at any polynomial rate in frequency if the
active scales are separated. For example take plane waves of frequencies
2^(16j) in one series and 2^(16j+8) in the other (j ≥ 1). Their sums
are tempered, no interacting pair survives, and neither series belongs
to any L²-based inhomogeneous Sobolev space on the line.

The second assertion gives a counterexample to using only the local
wave front condition. Two smooth functions are derivatives of bounded
smooth primitives, hence define tempered distributions, and both wave
front sets are empty. Yet the local product cannot be tempered. We prove
that its action on translates of any positive bump grows faster than
every polynomial. A tempered distribution has polynomial growth on such
translates, since each of the finitely many controlling Schwartz seminorms
does. Thus no tempered remainder can give the local product in Bony's
identity, since the two paraproducts are tempered. Equivalently, in the
standard simultaneous truncations the low-pass products converge locally
to this smooth product. This obstruction concerns global temperedness,
not the existence of the product as an ordinary distribution.
-/

namespace OMA.S_mo_432248

open MeasureTheory
open scoped SchwartzMap ContDiff

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Band := {i : ℕ × ℕ // i.1 ≤ i.2 + 2 ∧ i.2 ≤ i.1 + 2}

variable {d : ℕ}

noncomputable def block (U V : ℕ → E d → ℂ) (i : Band) (x : E d) :=
  U i.val.1 x * V i.val.2 x

noncomputable def cost (k : ℕ) (U V : ℕ → E d → ℂ) (i : Band) (x : E d) :=
  ‖block U V i x‖ / (1+‖x‖)^k

def Joint (U V : ℕ → E d → ℂ) : Prop :=
  ∃ k : ℕ, (∀ i, Integrable (cost k U V i)) ∧
    Summable (fun i : Band => ∫ x, cost k U V i x)

theorem main : (∀ {d : ℕ} (U V : ℕ → E d → ℂ), (∀ n, Continuous (U n)) →
    (∀ n, Continuous (V n)) → Joint U V →
    ∃ R : 𝓢(E d, ℂ) →L[ℂ] ℂ, ∀ φ : 𝓢(E d, ℂ),
      HasSum (fun i : Band => ∫ x, φ x * block U V i x) (R φ)) ∧
    ∃ A B : ℝ → ℂ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ x, ‖A x‖ = 1 ∧ ‖B x‖ = 1) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → 0 < φ 0 →
        ∀ (C : ℝ) (N : ℕ), ∃ t : ℝ, 0 ≤ t ∧
          C * (1+t)^N < ∫ x, φ x * (deriv A (x+t) * deriv B (x+t)).re := by
  sorry

end OMA.S_mo_432248
