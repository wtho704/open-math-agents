import Mathlib

/-!
# Groups with maximal density of the set of orders of elements

Source: Wolfgang, MathOverflow question 275054 (CC BY-SA)
https://mathoverflow.net/questions/275054
Credit: @wtho704

We state the limit question. The follow-ups ask for possible rates
and examples, without proposing any particular bound.

For n > 8 the admissible family contains the trivial group, and all
attained densities lie in the finite set {k/n | 1 ≤ k ≤ n}. Thus a
maximum exists. Its convergence to zero is equivalent to the uniform
epsilon bound below, with one threshold N for all finite groups.
-/

namespace OMA.S_mo_275054

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, 8 < n → N ≤ n →
    ∀ (G : Type) [Group G] [Finite G],
      (∀ g : G, orderOf g ∈ Set.Icc 1 n) →
      ((Set.range (orderOf : G → ℕ)).ncard : ℝ) / (n : ℝ) < ε := by
  sorry

end OMA.S_mo_275054
