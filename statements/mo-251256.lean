import Mathlib

/-!
# Nonreal double poles for a commutative spectral triple

Source: Adam Wegert, MathOverflow 251256 (CC BY-SA)
https://mathoverflow.net/questions/251256
Credit: @wtho704

Use the diagonal model on ℓ²(I) for I = ℕ × ℕ. The unital commutative
star algebra of eventually constant sequences (constants plus finite
support) acts faithfully by multiplication. D is the maximal real
multiplication operator with eigenvalues d i, hence self-adjoint. The
action preserves its domain and the commutators vanish. For positive d,
compact resolvent says exactly that each sublevel set is finite, by
truncating the resolvent on the coordinate basis. This describes the
triple by its eigenvalue data, with multiplicities counted by the index.
The same trace is possible with nonzero commutators by conjugating the
representation by a rotation in a plane of two unequal eigenvalues.
This affects commutators only on that finite-dimensional subspace.

TraceZeta records the ordinary diagonal trace on its initial half-plane
and its meromorphic continuation. We use exp(-s log d) for d^(-s).
The example realizes both of the first two phenomena simultaneously.
For the last two questions the obstruction holds for any such continuation,
regardless of the particular spectral triple. In fact the real parts of
all poles are bounded above and every point has a punctured neighborhood
free of poles.
-/

namespace OMA.S_mo_251256

open Filter
open scoped Topology

abbrev Idx := ℕ × ℕ

def Diagonal (d : Idx → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧ ∀ R : ℝ, {i | d i ≤ R}.Finite

def TraceZeta (d : Idx → ℝ) (Z : ℂ → ℂ) (a : ℝ) : Prop :=
  Meromorphic Z ∧ ∀ s : ℂ, a < s.re → AnalyticAt ℂ Z s ∧
    HasSum (fun i => Complex.exp (-s * (Real.log (d i) : ℂ))) (Z s)

theorem main : (∃ d : Idx → ℝ, Diagonal d ∧ ∃ Z : ℂ → ℂ, TraceZeta d Z 0 ∧
      ∃ z : ℂ, z.im ≠ 0 ∧ meromorphicOrderAt Z z = -2) ∧
    ∀ (Z : ℂ → ℂ) (a : ℝ), Meromorphic Z → (∀ s : ℂ, a < s.re → AnalyticAt ℂ Z s) →
      (∀ s, meromorphicOrderAt Z s < 0 → s.re ≤ a) ∧
      (∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, 0 ≤ meromorphicOrderAt Z s) := by
  sorry

end OMA.S_mo_251256
