import OMAStatements.S_oeis_a005562
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For column 4, the coefficient 2y² + 4y + 3 in the uniform recurrence
equals 51. The proof uses the factorial ratio of the two parity formulas.

Sources: https://oeis.org/A005562 and https://oeis.org/A052174
-/

open OMA.S_oeis_a005562

namespace OMA.WalkA005562

/-- The factorials common to both parities of a column. -/
private def factor (y k : ℕ) : ℚ :=
  (y + 2 * k).factorial / ((k.factorial : ℚ) * (y + k + 1).factorial)

private lemma choose_ratio (n k r : ℕ) (h : n = k + r) :
    (n.choose k : ℚ) = n.factorial / ((k.factorial : ℚ) * r.factorial) := by
  have hd : (k.factorial : ℚ) * r.factorial ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero r)
  apply (eq_div_iff hd).2
  have e := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  rw [show n - k = r by omega, Nat.mul_assoc] at e
  exact_mod_cast e

private lemma factor_succ (y k : ℕ) : factor y (k + 1) =
    ((y : ℚ) + 2 * k + 1) * (y + 2 * k + 2) /
    (((k : ℚ) + 1) * (y + k + 2)) * factor y k := by
  rw [factor, factor, show y + 2 * (k + 1) = y + 2 * k + 2 by omega]
  simp only [← Nat.add_assoc]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
  field_simp [Nat.factorial_ne_zero]
  ring

private lemma even_column (y k : ℕ) : column y (2 * k) =
    ((y : ℚ) + 2 * k + 1) * (y + 1) * factor y k ^ 2 := by
  cases k with
  | zero =>
    simp [column, factor, Nat.factorial_succ, Nat.cast_succ]
    field_simp [Nat.factorial_ne_zero]
  | succ k =>
    change column y (2 * k + 2) = _
    simp only [column, show (2 * k + 1 + 2) / 2 = k + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rw [choose_ratio _ _ (y + k + 2) (by omega),
      choose_ratio _ _ (y + k + 1) (by omega), choose_ratio _ _ (y + k + 2) (by omega),
      factor, show y + 2 * (k + 1) = y + 2 * k + 2 by omega]
    simp only [← Nat.add_assoc]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
    field_simp [Nat.factorial_ne_zero]
    ring

private lemma odd_column (y k : ℕ) : column y (2 * k + 1) =
    ((y : ℚ) + 2 * k + 1) * (y + 1) * factor y k * factor y (k + 1) := by
  simp only [column, show (2 * k + 2) / 2 = k + 1 by omega,
    show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
  rw [choose_ratio _ _ (y + k + 1) (by omega),
    choose_ratio _ _ (y + k + 1) (by omega), choose_ratio _ _ (y + k + 2) (by omega),
    factor, factor, show y + 2 * (k + 1) = y + 2 * k + 2 by omega]
  simp only [← Nat.add_assoc]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
  field_simp [Nat.factorial_ne_zero]
  ring

set_option maxHeartbeats 1600000 in
/-- The three-term recurrence throughout Guy's walk array. Here y is the
column and n = y + t + 2 is the absolute walk length. -/
theorem column_recurrence (y t : ℕ) :
    let n : ℚ := y + t + 2
    (n - y + 1) * (n - y) * (2 * n + 1) * (n + y + 3) * (n + y + 2) * column y (t + 2) -
    4 * n * (n + 1) * (2 * n ^ 2 + 4 * n + 2 * (y : ℚ) ^ 2 + 4 * y + 3) * column y (t + 1) -
    16 * n ^ 2 * (n - 1) * (2 * n + 3) * (n + 1) * column y t = 0 := by
  dsimp only
  obtain ⟨k, h | h⟩ : ∃ k : ℕ, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
  · subst t
    rw [show 2 * k + 2 = 2 * (k + 1) by omega,
      even_column y (k + 1), odd_column y k, even_column y k, factor_succ y k]
    push_cast
    field_simp
    ring
  · subst t
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      odd_column y (k + 1), even_column y (k + 1), odd_column y k,
      factor_succ y (k + 1), factor_succ y k]
    push_cast
    field_simp
    ring

end OMA.WalkA005562

theorem OMA.solution : type_of% @OMA.S_oeis_a005562.main := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 6 := ⟨n - 6, by omega⟩
  rw [show t + 6 - 1 = t + 5 by omega, show t + 6 - 2 = t + 4 by omega]
  simp only [a]
  have h := OMA.WalkA005562.column_recurrence 4 t
  push_cast at *
  linear_combination h
