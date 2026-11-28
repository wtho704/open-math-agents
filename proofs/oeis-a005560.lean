import OMAStatements.S_oeis_a005560
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A005560 is the second column of Guy's square-lattice walk array. We prove
the same recurrence with the column y left arbitrary. Substituting y = 3
or y = 4 also gives the recurrences printed in A005561 and A005562.
The integer 19 in A005560 is the value of 2y² + 4y + 3 at y = 2.

Sources: https://oeis.org/A052174 and https://oeis.org/A005560
-/

open OMA.S_oeis_a005560

namespace OMA.SquareLatticeWalk

/-- The two binomial formulas for T(n,y) in OEIS A052174. The coefficient
with lower index k - 1 is zero when k is zero. -/
theorem column_array_formula (y t : ℕ) :
    let k := t / 2
    let n := y + t
    let prev : ℚ := if k = 0 then 0 else n.choose (k - 1)
    column y t = if t % 2 = 0 then
      ((n + 1).choose k : ℚ) * ((n.choose k : ℚ) - prev)
    else ((n + 1).choose k : ℚ) * n.choose (k + 1) -
      ((n + 1).choose (k + 1) : ℚ) * prev := by
  cases t with
  | zero => simp [column]
  | succ t =>
    obtain ⟨k, he | he⟩ : ∃ k : ℕ, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
    · subst t
      simp only [column, show (2 * k + 2) / 2 = k + 1 by omega,
        show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega,
        show (2 * k + 1) % 2 ≠ 0 by omega, if_false]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
        let m := y + 2 * (k + 1) + 1
        change ((m + 1).choose (k + 2) : ℚ) * m.choose (k + 1) -
          ((m + 1).choose (k + 1) : ℚ) * m.choose (k + 1) =
          ((m + 1).choose (k + 1) : ℚ) * m.choose (k + 2) -
          ((m + 1).choose (k + 2) : ℚ) * m.choose k
        rw [Nat.choose_succ_succ' m k, Nat.choose_succ_succ' m (k + 1)]
        push_cast
        have pascal (u v w : ℚ) : (v + w) * v - (u + v) * v =
            (u + v) * w - (v + w) * u := by ring
        exact pascal (m.choose k) (m.choose (k + 1)) (m.choose (k + 2))
    · subst t
      simp only [column, show (2 * k + 1 + 2) / 2 = k + 1 by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) % 2 = 0 by omega,
        if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact (mul_sub _ _ _).symm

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

end OMA.SquareLatticeWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a005560.main := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 4 := ⟨n - 4, by omega⟩
  rw [show t + 4 - 1 = t + 3 by omega, show t + 4 - 2 = t + 2 by omega]
  simp only [a]
  have h := OMA.SquareLatticeWalk.column_recurrence 2 t
  push_cast at *
  linear_combination h
