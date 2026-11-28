import OMAStatements.S_oeis_a005559
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a005559

/-- The factorial form of the Catalan numbers. -/
private def cat (k : ℕ) : ℚ :=
  (2 * k).factorial / ((k.factorial : ℚ) * (k + 1).factorial)

private lemma choose_ratio (n k r : ℕ) (h : n = k + r) :
    (n.choose k : ℚ) = n.factorial / ((k.factorial : ℚ) * r.factorial) := by
  have hden : (k.factorial : ℚ) * r.factorial ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero r)
  apply (eq_div_iff hden).2
  have e := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  rw [show n - k = r by omega, Nat.mul_assoc] at e
  exact_mod_cast e

private lemma lower_choose (k : ℕ) :
    ((2 * k + 2).choose k : ℚ) = (k + 1 : ℚ) * cat (k + 1) := by
  rw [choose_ratio _ _ (k + 2) (by omega), cat, show 2 * (k + 1) = 2 * k + 2 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero]

private lemma ballot_difference (k : ℕ) :
    ((2 * k + 3).choose (k + 1) : ℚ) - (2 * k + 3).choose k = cat (k + 2) := by
  rw [choose_ratio _ _ (k + 2) (by omega), choose_ratio _ _ (k + 3) (by omega),
    cat, show 2 * (k + 2) = 2 * k + 4 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero]
  ring

private lemma cat_succ (k : ℕ) : cat (k + 1) =
    2 * (2 * k + 1 : ℚ) / (k + 2 : ℚ) * cat k := by
  rw [cat, cat, show 2 * (k + 1) = 2 * k + 2 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero]
  ring

private lemma walk_even (k : ℕ) :
    a (2 * k + 2) = (k + 1 : ℚ) * cat (k + 1) * cat (k + 2) := by
  change _ * _ - _ * _ = _
  simp only [show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
    show 2 * k / 2 = k by omega]
  rw [← sub_mul, ballot_difference, lower_choose]
  ring

private lemma walk_odd (k : ℕ) :
    a (2 * k + 3) = (k + 2 : ℚ) * cat (k + 2) ^ 2 := by
  change _ * _ - _ * _ = _
  simp only [show (2 * k + 1 + 2) / 2 = k + 1 by omega,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rw [← mul_sub, ballot_difference, show 2 * k + 1 + 3 = 2 * (k + 1) + 2 by omega,
    lower_choose]
  push_cast
  ring

/-- Substitute the two Catalan products and clear the adjacent Catalan ratios. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a005559.main := by
  intro n hn
  by_cases h : n = 3
  · subst n
    norm_num [a, Nat.choose]
  obtain ⟨k, h | h⟩ : ∃ k : ℕ, n = 2 * k + 4 ∨ n = 2 * k + 5 :=
    ⟨(n - 4) / 2, by omega⟩
  · subst n
    rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega,
      show 2 * k + 4 - 2 = 2 * k + 2 by omega,
      show a (2 * k + 4) = a (2 * (k + 1) + 2) by congr 1,
      walk_even (k + 1), walk_odd k, walk_even k, cat_succ (k + 2), cat_succ (k + 1)]
    push_cast
    field_simp
    ring
  · subst n
    rw [show 2 * k + 5 - 1 = 2 * (k + 1) + 2 by omega,
      show 2 * k + 5 - 2 = 2 * k + 3 by omega,
      show a (2 * k + 5) = a (2 * (k + 1) + 3) by congr 1,
      walk_odd (k + 1), walk_even (k + 1), walk_odd k, cat_succ (k + 2)]
    push_cast
    field_simp
    ring
