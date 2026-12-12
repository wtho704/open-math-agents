import Mathlib

/-!
# Partial sums of L(1/2 + it, χ)

Source: U Ser, MathOverflow 267200 (CC BY-SA)
https://mathoverflow.net/questions/267200
Credit: @wtho704

The author's comment asks for a nontrivial upper bound in all three
parameters q, X, t. The tentative expression in the question vanishes
at t = 0 even for the one-term sum. Here is an explicit hybrid bound,
valid also at t = 0. Its long-sum term has order
q^(1/4) (1 + log q)^(1/2) (1 + |t|)^(1/2). No optimality is asserted.
-/

namespace OMA.S_mo_267200

noncomputable def partialSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 N, χ n * (n : ℂ) ^ (-(1 / 2 : ℂ) - t * Complex.I)

theorem main : ∀ q : ℕ, 1 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ X t : ℝ, 0 ≤ X →
    ‖partialSum χ t ⌊X⌋₊‖ ≤ min (2 * Real.sqrt X)
      (4 * Real.sqrt ((1 + |t|) * (Real.sqrt q * (1 + Real.log q)))) := by
  sorry

end OMA.S_mo_267200
