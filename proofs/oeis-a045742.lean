import OMAStatements.S_oeis_a045742
import Mathlib

/-!
Mathar's recurrence for the total number of interior faces in noncrossing connected graphs.

The binomial simplification is the one used in the public proof by kolinhuang0427.
https://github.com/kolinhuang0427/open-math-results/tree/main/targets/oeis-A045742

After the reindexing, the four shifted summands have a common factorial factor.
The polynomial certificate below turns their weighted sum into a telescoping difference.
-/

namespace OMA.NoncrossingFaces

open Finset OMA.S_oeis_a045742

private def fact (n : ℕ) : ℚ := n.factorial

private lemma fact_ne_zero (n : ℕ) : fact n ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private def falling (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | d + 1 => (x - d) * falling x d

private lemma falling_nat (m d : ℕ) :
    falling (m : ℚ) d = (m.descFactorial d : ℚ) := by
  induction d with
  | zero => simp [falling]
  | succ d ih =>
    rw [falling, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : d ≤ m
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_of_lt (by omega : m < d)]
      simp

private lemma fact_split {m r b : ℕ} {x : ℚ} (hr : r ≤ m)
    (hb : m - r = b) (hx : (m : ℚ) = x) :
    fact m = fact b * falling x r := by
  rw [← hb, ← hx, falling_nat]
  simp only [fact]
  exact_mod_cast (Nat.factorial_mul_descFactorial hr).symm

/-- Reindexed summand, extended by zero outside its range. -/
private def term (n k : ℕ) : ℚ :=
  if k + 3 ≤ n then
    ((n + k - 1).choose k : ℚ) * ((3 * n - 3).choose (n - 3 - k) : ℚ)
  else 0

private lemma sum_terms {n m : ℕ} (hn : 2 ≤ n) (h : n ≤ m) :
    ∑ k ∈ range (m - 2), term n k = a n := by
  have hsub : range (n - 2) ⊆ range (m - 2) := range_subset_range.mpr (by omega)
  calc
    _ = ∑ k ∈ range (n - 2), term n k := by
      symm
      apply sum_subset hsub
      intro k _ hk
      simp only [mem_range, not_lt] at hk
      simp [term, show ¬ k + 3 ≤ n by omega]
    _ = _ := by
      rw [a, sum_Ico_eq_sum_range, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro k hk
      have hkn : k + 3 ≤ n := by
        have hk' := mem_range.mp hk
        omega
      rw [term, if_pos hkn,
        show n + (1 + k) - 2 = n + k - 1 by omega,
        show n - 2 - (1 + k) = n - 3 - k by omega]
      have hchoose := Nat.choose_succ_right_eq (n + k - 1) k
      rw [show n + k - 1 - k = n - 1 by omega] at hchoose
      have hcast : ((n + k - 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
          ((n + k - 1).choose k : ℚ) * ((n : ℚ) - 1) := by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (show 1 ≤ n by omega)] using
          congrArg (fun t : ℕ => (t : ℚ)) hchoose
      have hne : (n : ℚ) - 1 ≠ 0 := by
        have : (2 : ℚ) ≤ n := by exact_mod_cast hn
        linarith
      rw [show 1 + k = k + 1 by omega, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
      apply (eq_div_iff hne).2
      linear_combination -((3 * n - 3).choose (n - 3 - k) : ℚ) * hcast

private lemma term_factorial {n k : ℕ} (hk : k + 3 ≤ n) :
    term n k = fact (n + k - 1) * fact (3 * n - 3) /
      (fact k * fact (n - 1) * fact (n - 3 - k) * fact (2 * n + k)) := by
  rw [term, if_pos hk, Nat.cast_choose ℚ (show k ≤ n + k - 1 by omega),
    Nat.cast_choose ℚ (show n - 3 - k ≤ 3 * n - 3 by omega),
    show n + k - 1 - k = n - 1 by omega,
    show 3 * n - 3 - (n - 3 - k) = 2 * n + k by omega]
  change fact _ / (fact _ * fact _) * (fact _ / (fact _ * fact _)) = _
  field_simp [fact_ne_zero]

/-- Common factorial factor for the four adjacent summands. -/
private def base (n k : ℕ) : ℚ :=
  if k + 3 ≤ n then
    fact (n + k - 4) * fact (3 * n - 12) /
      (fact k * fact (n - 1) * fact (n - 3 - k) * fact (2 * n + k))
  else 0

private def shiftWeight (x y : ℚ) (j : ℕ) : ℚ :=
  falling (x + y - 1 - j) (3 - j) *
    falling (3 * x - 3 - 3 * j) (9 - 3 * j) *
    falling (x - 1) j * falling (x - 3 - y) j * falling (2 * x + y) (2 * j)

private lemma term_shift {n : ℕ} (hn : 5 ≤ n) (k j : ℕ) (hj : j ≤ 3) :
    term (n - j) k = base n k * shiftWeight n k j := by
  by_cases hk : k + 3 ≤ n
  · by_cases hjk : k + 3 ≤ n - j
    · rw [term_factorial hjk, base, if_pos hk, shiftWeight]
      have h1 : fact (n - j + k - 1) =
          fact (n + k - 4) * falling ((n : ℚ) + k - 1 - j) (3 - j) := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show j ≤ n by omega),
          Nat.cast_sub (show 1 ≤ n - j + k by omega)]
        ring
      have h2 : fact (3 * (n - j) - 3) =
          fact (3 * n - 12) * falling (3 * (n : ℚ) - 3 - 3 * j) (9 - 3 * j) := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show j ≤ n by omega),
          Nat.cast_sub (show 3 ≤ 3 * (n - j) by omega)]
        ring
      have h3 : fact (n - 1) = fact (n - j - 1) * falling ((n : ℚ) - 1) j := by
        apply fact_split (by omega) (by omega)
        rw [Nat.cast_sub (by omega)]
        norm_num
      have h4 : fact (n - 3 - k) = fact (n - j - 3 - k) * falling ((n : ℚ) - 3 - k) j := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show 3 ≤ n by omega),
          Nat.cast_sub (show k ≤ n - 3 by omega)]
        ring
      have h5 : fact (2 * n + k) = fact (2 * (n - j) + k) * falling (2 * (n : ℚ) + k) (2 * j) := by
        apply fact_split (by omega) (by omega)
        push_cast
        ring
      field_simp [fact_ne_zero]
      rw [h1, h2, h3, h4, h5]
      ring
    · have hz : falling ((n : ℚ) - 3 - k) j = 0 := by
        have hc : ((n - 3 - k : ℕ) : ℚ) = (n : ℚ) - 3 - k := by
          push_cast [Nat.cast_sub (show 3 ≤ n by omega),
            Nat.cast_sub (show k ≤ n - 3 by omega)]
          ring
        rw [← hc, falling_nat, Nat.descFactorial_of_lt (by omega : n - 3 - k < j), Nat.cast_zero]
      simp [term, hjk, shiftWeight, hz]
  · simp [term, base, hk, show ¬ k + 3 ≤ n - j by omega]

private def stepNum (x y : ℚ) : ℚ :=
  (x + y - 3) * (x - 3 - y)

private def previousDen (x y : ℚ) : ℚ := (2 * x + y) * y

private lemma base_step {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    stepNum n k * base n k = previousDen n ((k : ℚ) + 1) * base n (k + 1) := by
  by_cases hk : k + 3 ≤ n
  · by_cases hs : k + 1 + 3 ≤ n
    · rw [base, if_pos hk, base, if_pos hs, stepNum, previousDen]
      have h1 : fact (n + (k + 1) - 4) =
          fact (n + k - 4) * falling ((n : ℚ) + k - 3) 1 := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show 4 ≤ n + (k + 1) by omega)]
        ring
      have h2 : fact (n - 3 - k) =
          fact (n - 3 - (k + 1)) * falling ((n : ℚ) - 3 - k) 1 := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show 3 ≤ n by omega),
          Nat.cast_sub (show k ≤ n - 3 by omega)]
        ring
      have h3 : fact (2 * n + (k + 1)) = fact (2 * n + k) * falling (2 * (n : ℚ) + k + 1) 1 := by
        apply fact_split (by omega) (by omega)
        push_cast
        ring
      have h4 : fact (k + 1) = fact k * falling ((k : ℚ) + 1) 1 := by
        apply fact_split (by omega) (by omega)
        push_cast
        rfl
      field_simp [fact_ne_zero]
      rw [h1, h2, h3, h4]
      norm_num [falling]
      ring
    · rw [show base n (k + 1) = 0 by simp [base, hs], mul_zero, stepNum,
        show (n : ℚ) = (k : ℚ) + 3 by exact_mod_cast (show n = k + 3 by omega)]
      ring
  · simp [base, hk, show ¬ k + 1 + 3 ≤ n by omega]

private def c0 (x : ℚ) : ℚ := x * (x - 1) * (523 * x - 1993)

private def c1 (x : ℚ) : ℚ := 6 * (x - 1) * (759 * x^2 - 6019 * x + 12790)

private def c2 (x : ℚ) : ℚ := 12 * (x - 2) * (4707 * x^2 - 17937 * x + 6260)

private def c3 (x : ℚ) : ℚ := 72 * (3 * x - 10) * (759 * x - 2224) * (3 * x - 11)

/-- Polynomial certificate for the difference in the summation index. -/
private def certificate (x y : ℚ) : ℚ :=
  9 * (x - 3) * (x - 2) * (x - 1) * (3 * x - 11) * (3 * x - 10) *
    (4 * (759 * x - 2224) * y^7 +
      2 * (16 * x - 13) * (759 * x - 2224) * y^6 +
      2 * (34308 * x^3 - 122436 * x^2 + 14227 * x + 140936) * y^5 +
      (54966 * x^4 + 186425 * x^3 - 2310164 * x^2 + 4517339 * x - 2287016) * y^4 +
      (-118533 * x^5 + 2024392 * x^4 - 9828880 * x^3 + 18486708 * x^2 -
        12707865 * x + 1479288) * y^3 +
      (-274923 * x^6 + 3175578 * x^5 - 12382538 * x^4 + 16851099 * x^3 +
        4548379 * x^2 - 26484059 * x + 14119704) * y^2 +
      (-146859 * x^7 + 832208 * x^6 + 3363587 * x^5 - 38410018 * x^4 +
        120821237 * x^3 - 176077802 * x^2 + 119990767 * x - 29660040) * y +
      (50505 * x^8 - 1313309 * x^7 + 12276935 * x^6 - 58083038 * x^5 +
        156155985 * x^4 - 245888883 * x^3 + 219496831 * x^2 - 98594690 * x + 16017264))

set_option maxHeartbeats 600000 in
private lemma certificate_identity (x y : ℚ) :
    c0 x * shiftWeight x y 0 - c1 x * shiftWeight x y 1 -
      c2 x * shiftWeight x y 2 + c3 x * shiftWeight x y 3 =
        stepNum x y * certificate x (y + 1) - previousDen x y * certificate x y := by
  norm_num [c0, c1, c2, c3, shiftWeight, falling, stepNum, previousDen, certificate]
  ring

private def boundary (n k : ℕ) : ℚ :=
  previousDen n k * base n k * certificate n k

private lemma summand_difference {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    c0 n * term n k - c1 n * term (n - 1) k -
      c2 n * term (n - 2) k + c3 n * term (n - 3) k =
        boundary n (k + 1) - boundary n k := by
  have h0 : term n k = base n k * shiftWeight n k 0 := term_shift hn k 0 (by decide)
  rw [h0, term_shift hn k 1 (by decide), term_shift hn k 2 (by decide),
    term_shift hn k 3 (by decide)]
  simp only [boundary, Nat.cast_add, Nat.cast_one]
  calc
    _ = base n k * (c0 n * shiftWeight n k 0 - c1 n * shiftWeight n k 1 -
        c2 n * shiftWeight n k 2 + c3 n * shiftWeight n k 3) := by ring
    _ = _ := by
      rw [certificate_identity]
      linear_combination certificate n ((k : ℚ) + 1) * base_step hn k

private lemma telescope (b : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ range m, (b (k + 1) - b k) = b m - b 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

private lemma recurrence (n : ℕ) (hn : 5 ≤ n) :
    c0 n * a n - c1 n * a (n - 1) - c2 n * a (n - 2) + c3 n * a (n - 3) = 0 := by
  calc
    _ = ∑ k ∈ range (n - 2),
        (c0 n * term n k - c1 n * term (n - 1) k -
          c2 n * term (n - 2) k + c3 n * term (n - 3) k) := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_terms (by omega : 2 ≤ n) le_rfl,
        sum_terms (by omega : 2 ≤ n - 1) (Nat.sub_le n 1),
        sum_terms (by omega : 2 ≤ n - 2) (Nat.sub_le n 2),
        sum_terms (by omega : 2 ≤ n - 3) (Nat.sub_le n 3)]
    _ = ∑ k ∈ range (n - 2), (boundary n (k + 1) - boundary n k) :=
      sum_congr rfl (fun k _ => summand_difference hn k)
    _ = boundary n (n - 2) - boundary n 0 := telescope _ _
    _ = 0 := by
      have hlast : base n (n - 2) = 0 := by
        simp [base, show ¬ n - 2 + 3 ≤ n by omega]
      have hfirst : previousDen n 0 = 0 := by simp [previousDen]
      simp [boundary, hlast, hfirst]

end OMA.NoncrossingFaces

open OMA.NoncrossingFaces in
theorem OMA.solution : type_of% @OMA.S_oeis_a045742.main := by
  intro n hn
  exact recurrence n hn
