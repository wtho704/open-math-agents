import OMAStatements.S_oeis_a246460
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Odd quotients from the binomial sum in OEIS A246460

Zhi-Wei Sun proved the integrality recorded in OEIS A246460 (arXiv:1408.5381).
The adjacent binomial coefficients satisfy a single identity that makes the
weighted sum telescope. The proof below also determines its residue modulo
twice the square of n for every positive even exponent.
-/

namespace A246460

open Finset

/-- Product of the two binomial factors in the OEIS numerator. -/
def B (n k : ℕ) : ℤ := ((n - 1).choose k : ℤ) * ((n + k).choose k : ℤ)

/-- Alternating signs turn the adjacent sum of coefficients into a difference. -/
def signed (n k : ℕ) : ℤ := (-1) ^ k * B n k

lemma kernel_step {n k : ℕ} (hk : k < n) :
    ((k : ℤ) + 1) ^ 2 * (B n k + B n (k + 1)) = (n : ℤ) ^ 2 * B n k := by
  have left := Nat.choose_succ_right_eq (n - 1) k
  have right := Nat.add_one_mul_choose_eq (n + k) k
  zify [show k ≤ n - 1 by omega, show 1 ≤ n by omega] at left right
  unfold B
  rw [← Nat.add_assoc n k 1]
  have h := congrArg₂ (fun x y : ℤ => x * y) left right.symm
  linear_combination h

/-- The square of n divides the weighted sum for every function preserving integer congruences. -/
theorem weighted_dvd (n : ℕ) (f : ℤ → ℤ) (hf : ∀ x y, x - y ∣ f x - f y) :
    (n : ℤ) ^ 2 ∣ ∑ k ∈ range n, (2 * (k : ℤ) + 1) * f (signed n k) := by
  have step {k : ℕ} (hk : k < n) :
      (n : ℤ) ^ 2 ∣ ((k : ℤ) + 1) ^ 2 * (f (signed n k) - f (signed n (k + 1))) := by
    obtain ⟨d, hd⟩ := hf (signed n k) (signed n (k + 1))
    refine ⟨(-1) ^ k * B n k * d, ?_⟩
    rw [hd]
    simp only [signed, pow_succ (-1 : ℤ) k]
    linear_combination (-1 : ℤ) ^ k * d * kernel_step hk
  -- Summation by parts leaves one boundary term at each partial sum.
  have partial_sum (m : ℕ) (hm : m ≤ n) :
      (n : ℤ) ^ 2 ∣ (∑ k ∈ range m, (2 * (k : ℤ) + 1) * f (signed n k)) -
        (m : ℤ) ^ 2 * f (signed n m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hd := Int.dvd_add (ih (by omega)) (step (by omega : m < n))
      rw [sum_range_succ, Nat.cast_succ]
      convert hd using 2
      ring
  exact (dvd_sub_left (dvd_mul_right ((n : ℤ) ^ 2) (f (signed n n)))).mp (partial_sum n le_rfl)

theorem polynomial_dvd (n : ℕ) (p : Polynomial ℤ) :
    (n : ℤ) ^ 2 ∣ ∑ k ∈ range n, (2 * (k : ℤ) + 1) * p.eval (signed n k) :=
  weighted_dvd n p.eval fun x y => Polynomial.sub_dvd_eval_sub x y p

lemma signed_sq (n k : ℕ) : signed n k ^ 2 = B n k ^ 2 := by
  rw [signed, mul_pow, pow_right_comm (-1 : ℤ) k 2]
  norm_num

lemma B_last {n : ℕ} (hn : 0 < n) : B n n = 0 := by
  simp [B, Nat.choose_eq_zero_of_lt (show n - 1 < n by omega)]

/-- Summation by parts gives an explicit integer quotient. -/
theorem quotient_identity {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ range n, (2 * (k : ℤ) + 1) * B n k ^ 2) =
      (n : ℤ) ^ 2 * ∑ k ∈ range n, B n k * (B n k - B n (k + 1)) := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (∑ k ∈ range m, (2 * (k : ℤ) + 1) * B n k ^ 2) =
        (m : ℤ) ^ 2 * B n m ^ 2 + (n : ℤ) ^ 2 * ∑ k ∈ range m, B n k * (B n k - B n (k + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih (by omega), Nat.cast_succ]
      linear_combination (B n m - B n (m + 1)) * kernel_step (by omega : m < n)
  simpa [B_last hn] using aux n le_rfl

/-- Twice the quotient is one plus the sum of the squares of consecutive differences. -/
theorem squares_identity {n : ℕ} (hn : 0 < n) :
    2 * (∑ k ∈ range n, (2 * (k : ℤ) + 1) * B n k ^ 2) =
      (n : ℤ) ^ 2 * (1 + ∑ k ∈ range n, (B n k - B n (k + 1)) ^ 2) := by
  have energy (m : ℕ) :
      2 * (∑ k ∈ range m, B n k * (B n k - B n (k + 1))) =
        1 - B n m ^ 2 + ∑ k ∈ range m, (B n k - B n (k + 1)) ^ 2 := by
    induction m with
    | zero => simp [B]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      ring
  rw [quotient_identity hn, mul_left_comm, energy, B_last hn]
  ring

/-- These are the same coefficients, in the naturals for Lucas' theorem. -/
private def coeffNat (n k : ℕ) := (n - 1).choose k * (n + k).choose k

private lemma coeff_double {m : ℕ} (hm : 0 < m) (k : ℕ) :
    coeffNat (2 * m) k ≡ coeffNat m (k / 2) [MOD 2] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * m - 1) (k := k)
  have j := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * m + k) (k := k)
  have c : (1 : ℕ).choose (k % 2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [e]
  simpa only [coeffNat, show (2 * m - 1) % 2 = 1 by omega, show (2 * m - 1) / 2 = m - 1 by omega,
    show (2 * m + k) % 2 = k % 2 by omega, show (2 * m + k) / 2 = m + k / 2 by omega,
    c, Nat.choose_self, one_mul] using h.mul j

private lemma coeff_odd_base {n k : ℕ} (hn : n % 2 = 1) (hk : 0 < k) :
    coeffNat n k ≡ 0 [MOD 2] := by
  have h := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  have c := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  rw [show n + k - k = n by omega, show 2 * k - k = k by omega] at c
  have e : n * coeffNat n k = ((n - k) * (n + k).choose (2 * k)) * (2 * k).choose k := by
    calc
      _ = ((n - 1).choose k * n) * (n + k).choose k := by unfold coeffNat; ring
      _ = (n - k) * ((n + k).choose k * n.choose k) := by rw [h]; ring
      _ = _ := by rw [← c]; ring
  have even : 2 ∣ (2 * k).choose k := Nat.two_dvd_centralBinom_of_one_le hk
  have hd : 2 ∣ n * coeffNat n k := e ▸ dvd_mul_of_dvd_right even _
  exact Nat.modEq_zero_iff_dvd.mpr ((Nat.prime_two.dvd_mul.mp hd).resolve_left (by omega))

/-- The odd coefficients form a single initial interval. -/
private lemma parity_prefix (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ ∀ k : ℕ, coeffNat n k ≡ (if k < t then 1 else 0) [MOD 2] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · obtain ⟨t, ht, bound, pattern⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨2 * t, by omega, by omega, fun k => ?_⟩
      have r := coeff_double (m := n / 2) (by omega) k
      rw [show 2 * (n / 2) = n by omega] at r
      simpa only [show (k / 2 < t) ↔ k < 2 * t by omega] using r.trans (pattern (k / 2))
    · refine ⟨1, by decide, hn, fun k => ?_⟩
      cases k with
      | zero => simp [coeffNat, Nat.ModEq]
      | succ k => simpa using coeff_odd_base ho (Nat.succ_pos k)

theorem certificate_odd {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ range n, B n k * (B n k - B n (k + 1))) ≡ 1 [ZMOD 2] := by
  obtain ⟨t, ht, htn, pattern⟩ := parity_prefix n hn
  have hb (k : ℕ) : B n k ≡ (if k < t then 1 else 0) [ZMOD 2] := by
    by_cases hk : k < t <;>
      simpa [hk, coeffNat, B] using Int.natCast_modEq_iff.mpr (pattern k)
  have term (k : ℕ) :
      B n k * (B n k - B n (k + 1)) ≡ (if k = t - 1 then 1 else 0) [ZMOD 2] := by
    have d := (hb k).mul ((hb k).sub (hb (k + 1)))
    rcases lt_trichotomy k (t - 1) with h | h | h
    · simpa [show k < t by omega, show k + 1 < t by omega, h.ne] using d
    · simpa only [if_pos (show k < t by omega), if_neg (show ¬ k + 1 < t by omega),
        if_pos h, sub_zero, mul_one] using d
    · simpa [show ¬ k < t by omega, show ¬ k + 1 < t by omega, h.ne'] using d
  have mem : t - 1 ∈ range n := mem_range.mpr (by omega)
  simpa [mem] using Int.ModEq.sum (s := range n) (fun k _ => term k)

/-- The quotient in OEIS A246460 is always an odd integer. -/
theorem odd_value {n : ℕ} (hn : 0 < n) :
    ∃ z : ℤ, (∑ k ∈ range n, (2 * (k : ℤ) + 1) * B n k ^ 2) = (n : ℤ) ^ 2 * (2 * z + 1) := by
  let Q := ∑ k ∈ range n, B n k * (B n k - B n (k + 1))
  have odd := certificate_odd hn
  change Q % 2 = 1 % 2 at odd
  refine ⟨Q / 2, ?_⟩
  rw [show 2 * (Q / 2) + 1 = Q by omega]
  exact quotient_identity hn

/-- Half of x⁴−x² takes integer values and preserves every congruence. -/
private def halfQuartic (x : ℤ) := (x ^ 4 - x ^ 2) / 2

private lemma twice_half (x : ℤ) : 2 * halfQuartic x = x ^ 4 - x ^ 2 := by
  apply Int.mul_ediv_cancel_of_dvd
  rw [show x ^ 4 - x ^ 2 = x ^ 2 * (x ^ 2 - 1) by ring]
  exact even_iff_two_dvd.mp (Int.even_mul_pred_self _)

private lemma half_preserves (x y : ℤ) : x - y ∣ halfQuartic x - halfQuartic y := by
  obtain ⟨a, h⟩ := even_iff_two_dvd.mp (Int.even_mul_pred_self (x + y))
  let d := a * (x + y + 1) - x * y * (x + y)
  have hd : (x + y) * (x ^ 2 + y ^ 2 - 1) = 2 * d := by
    dsimp [d]
    linear_combination (x + y + 1) * h
  refine ⟨d, ?_⟩
  have eq : 2 * (halfQuartic x - halfQuartic y) = 2 * ((x - y) * d) := by
    linear_combination twice_half x - twice_half y + (x - y) * hd
  linarith only [eq]

/-- Weighted sum of the even powers of the signed coefficients. -/
def moment (n r : ℕ) : ℤ :=
  ∑ k ∈ range n, (2 * (k : ℤ) + 1) * (signed n k ^ 2) ^ r

/-- Increasing the moment index by one changes the sum by a multiple of 2n². -/
private lemma moment_step (n r : ℕ) :
    2 * (n : ℤ) ^ 2 ∣ moment n (r + 2) - moment n (r + 1) := by
  let f (x : ℤ) := halfQuartic x * (x ^ 2) ^ r
  have preserves (x y : ℤ) : x - y ∣ f x - f y := by
    obtain ⟨u, hu⟩ := half_preserves x y
    obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow x y (2 * r)
    rw [pow_mul, pow_mul] at hv
    refine ⟨u * (x ^ 2) ^ r + halfQuartic y * v, ?_⟩
    dsimp [f]
    linear_combination (x ^ 2) ^ r * hu + halfQuartic y * hv
  obtain ⟨d, hd⟩ := weighted_dvd n f preserves
  refine ⟨d, ?_⟩
  calc
    _ = 2 * ∑ k ∈ range n, (2 * (k : ℤ) + 1) * f (signed n k) := by
      unfold moment
      rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro k _
      let x := signed n k
      change (2 * (k : ℤ) + 1) * (x ^ 2) ^ (r + 2) - (2 * (k : ℤ) + 1) * (x ^ 2) ^ (r + 1) =
        2 * ((2 * (k : ℤ) + 1) * (halfQuartic x * (x ^ 2) ^ r))
      rw [pow_succ (x ^ 2) (r + 1), pow_succ (x ^ 2) r]
      linear_combination -(2 * (k : ℤ) + 1) * (x ^ 2) ^ r * twice_half x
    _ = _ := by rw [hd]; ring

/-- Every positive even power gives an odd quotient after division by n². -/
theorem all_even_powers_odd {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∃ z : ℤ, (∑ k ∈ range n, (2 * (k : ℤ) + 1) * (B n k) ^ (2 * (r + 1))) =
      (n : ℤ) ^ 2 * (2 * z + 1) := by
  have all_moments (s : ℕ) : ∃ z : ℤ, moment n (s + 1) = (n : ℤ) ^ 2 * (2 * z + 1) := by
    induction s with
    | zero => simpa [moment, signed_sq] using odd_value hn
    | succ s ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨d, hd⟩ := moment_step n s
      exact ⟨d + z, by linear_combination hd + hz⟩
  simpa only [moment, signed_sq, pow_mul] using all_moments r

/-- The weighted sum for an even exponent is n² modulo 2n². -/
theorem even_power_congruence {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (∑ k ∈ range n,
      (2 * k + 1) * ((n - 1).choose k) ^ (2 * (r + 1)) * ((n + k).choose k) ^ (2 * (r + 1))) ≡
      n ^ 2 [MOD 2 * n ^ 2] := by
  obtain ⟨z, h⟩ := all_even_powers_odd hn r
  apply Int.natCast_modEq_iff.mp
  push_cast
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-z, ?_⟩
  simp only [B, mul_pow, ← mul_assoc] at h
  linear_combination -h

end A246460

theorem OMA.solution : type_of% @OMA.S_oeis_a246460.main := by
  intro n _
  have h := A246460.weighted_dvd n (fun x => x ^ 2)
    (fun x y => ⟨x + y, by ring⟩)
  simp only [A246460.signed_sq, A246460.B, mul_pow, ← mul_assoc] at h
  exact_mod_cast h
