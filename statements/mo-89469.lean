import Mathlib

/-!
# Possible homogeneity of infinite dimensional Sierpinski carpet analogues?

Source: David Feldman, MathOverflow 89469 (CC BY-SA)
https://mathoverflow.net/questions/89469
Credit: @wtho704

The title suggests the one-orbit conjecture. We state exactly that proposed
answer for each n > 1, including nonemptiness. All self-homeomorphisms of
the subspace are allowed.

Digits are indexed from zero, starting just after the ternary point. As in
the Cantor set and closed carpet examples in the question, a point survives
if it admits a compatible choice of expansions. This retains endpoints of
deleted open intervals. The same choice must work at every digit position.
-/

namespace OMA.S_mo_89469

abbrev Cube := ℕ → Set.Icc (0 : ℝ) 1

/-- Row i is an expansion of coordinate i. In each column strictly fewer
than n rows can use the middle third. -/
def S (n : ℕ) : Set Cube :=
  {x | ∃ d : ℕ → ℕ → Fin 3,
    (∀ i, HasSum (fun m : ℕ => ((d i m).val : ℝ) / 3 ^ (m + 1)) (x i : ℝ)) ∧
    ∀ m, {i | d i m = 1}.encard < (n : ENat)}

theorem main :
    ∀ n : ℕ, 1 < n → ∃ x : S n, ∀ y : S n, ∃ h : S n ≃ₜ S n, h x = y := by
  sorry

end OMA.S_mo_89469
