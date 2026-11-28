import OMAStatements.S_oeis_a348410
import Mathlib

/-!
Mathar's recurrence for A348410, proved in Deepnil Ray's
A Proof of Kotesovec's and Mathar's 2021 Recurrence Conjectures for OEIS A348410
(https://doi.org/10.2139/ssrn.7187023). As in Ray's proof, the order-four
recurrence follows from three instances of Kotesovec's order-two recurrence.
Here we obtain the order-two recurrence by telescoping Bala's binomial sum.
-/

namespace OMA.Mathar348410

open Finset
open OMA.S_oeis_a348410

private def fact (n : ℕ) : ℚ := n.factorial

private lemma fact_ne_zero (n : ℕ) : fact n ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private def falling (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => (x - r) * falling x r

private lemma falling_nat (m r : ℕ) :
    falling (m : ℚ) r = (m.descFactorial r : ℚ) := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    rw [falling, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : r ≤ m
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_of_lt (by omega : m < r)]
      simp

private lemma fact_split {m r b : ℕ} {x : ℚ} (hr : r ≤ m)
    (hb : m - r = b) (hx : (m : ℚ) = x) :
    fact m = fact b * falling x r := by
  rw [← hb, ← hx, falling_nat]
  simp only [fact]
  exact_mod_cast (Nat.factorial_mul_descFactorial hr).symm

private def term (n k : ℕ) : ℚ :=
  if 2 * k ≤ n then
    ((2 * n - 2 * k - 1).choose (n - 2 * k) : ℚ) * ((n + k - 1).choose k : ℚ)
  else 0

private lemma term_factorial {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    term n k = fact (2 * n - 2 * k - 1) * fact (n + k - 1) /
      (fact (n - 2 * k) * fact (n - 1) ^ 2 * fact k) := by
  rw [term, if_pos hk, Nat.cast_choose ℚ (show n - 2 * k ≤ 2 * n - 2 * k - 1 by omega),
    Nat.cast_choose ℚ (show k ≤ n + k - 1 by omega),
    show 2 * n - 2 * k - 1 - (n - 2 * k) = n - 1 by omega,
    show n + k - 1 - k = n - 1 by omega]
  change fact _ / (fact _ * fact _) * (fact _ / (fact _ * fact _)) = _
  field_simp [fact_ne_zero]

/-- Common factorial factor for three consecutive summands. -/
private def base (n k : ℕ) : ℚ :=
  if 2 * k ≤ n then
    fact (2 * n - 2 * k - 5) * fact (n + k - 3) /
      (fact (n - 2 * k) * fact (n - 1) ^ 2 * fact k)
  else 0

private def shiftWeight (x y : ℚ) (j : ℕ) : ℚ :=
  falling (2*x - 2*y - 1 - 2*j) (4 - 2*j) *
    falling (x + y - 1 - j) (2 - j) * falling (x - 1) j ^ 2 * falling (x - 2*y) j

private lemma term_shift {n : ℕ} (hn : 5 ≤ n) (k j : ℕ) (hj : j ≤ 2) :
    term (n - j) k = base n k * shiftWeight n k j := by
  by_cases hk : 2 * k ≤ n
  · by_cases hjk : 2 * k ≤ n - j
    · rw [term_factorial (by omega) hjk, base, if_pos hk, shiftWeight]
      have h1 : fact (2 * (n - j) - 2*k - 1) =
          fact (2*n - 2*k - 5) * falling (2*(n:ℚ) - 2*k - 1 - 2*j) (4 - 2*j) := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show j ≤ n by omega),
          Nat.cast_sub (show 2*k ≤ 2*(n-j) by omega),
          Nat.cast_sub (show 1 ≤ 2*(n-j)-2*k by omega)]
        ring
      have h2 : fact (n - j + k - 1) =
          fact (n + k - 3) * falling ((n:ℚ) + k - 1 - j) (2 - j) := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show j ≤ n by omega),
          Nat.cast_sub (show 1 ≤ n-j+k by omega)]
        ring
      have h3 : fact (n - 1) = fact (n - j - 1) * falling ((n:ℚ) - 1) j := by
        apply fact_split (by omega) (by omega)
        rw [Nat.cast_sub (by omega)]
        norm_num
      have h4 : fact (n - 2*k) = fact (n - j - 2*k) * falling ((n:ℚ) - 2*k) j := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub hk]
        ring
      field_simp [fact_ne_zero]
      rw [h1, h2, h3, h4]
      ring
    · have hz : falling ((n:ℚ) - 2*k) j = 0 := by
        rw [← Nat.cast_ofNat (R := ℚ) (n := 2), ← Nat.cast_mul, ← Nat.cast_sub hk, falling_nat,
          Nat.descFactorial_of_lt (by omega : n - 2*k < j), Nat.cast_zero]
      simp [term, hjk, shiftWeight, hz]
  · simp [term, base, hk, show ¬ 2*k ≤ n-j by omega]

private def stepNum (x y : ℚ) : ℚ :=
  (x - 2*y) * (x - 2*y - 1) * (x + y - 2)

private def previousDen (x y : ℚ) : ℚ :=
  (2*x - 2*y - 3) * (2*x - 2*y - 4) * y

private lemma base_step {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    stepNum n k * base n k = previousDen n ((k : ℚ) + 1) * base n (k + 1) := by
  by_cases hk : 2*k ≤ n
  · by_cases hs : 2*(k+1) ≤ n
    · rw [base, if_pos hk, base, if_pos hs, stepNum, previousDen]
      have h1 : fact (2*n - 2*k - 5) =
          fact (2*n - 2*(k+1) - 5) * falling (2*(n:ℚ) - 2*k - 5) 2 := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show 2*k ≤ 2*n by omega),
          Nat.cast_sub (show 5 ≤ 2*n - 2*k by omega)]
        ring
      have h2 : fact (n + (k+1) - 3) =
          fact (n + k - 3) * falling ((n:ℚ) + k - 2) 1 := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub (show 3 ≤ n + (k+1) by omega)]
        ring
      have h3 : fact (n - 2*k) = fact (n - 2*(k+1)) * falling ((n:ℚ) - 2*k) 2 := by
        apply fact_split (by omega) (by omega)
        push_cast [Nat.cast_sub hk]
        ring
      have h4 : fact (k + 1) = fact k * falling ((k:ℚ) + 1) 1 := by
        apply fact_split (by omega) (by omega)
        push_cast
        rfl
      field_simp [fact_ne_zero]
      rw [h1, h2, h3, h4]
      norm_num [falling]
      ring
    · rw [show base n (k+1) = 0 by simp [base, hs], mul_zero, stepNum]
      have h : n = 2*k ∨ n = 2*k + 1 := by omega
      rcases h with h | h
      · simp [h]
      · rw [show (n : ℚ) = 2*(k : ℚ)+1 by exact_mod_cast h]
        ring
  · simp [base, hk, show ¬ 2*(k+1) ≤ n by omega]

private def q (x : ℚ) : ℚ := 51*x^2 - 162*x + 127

private def p0 (x : ℚ) : ℚ := 16*(x - 1)*x*(2*x - 1)*q x

private def p1 (x : ℚ) : ℚ :=
  -(x - 1)*(5457*x^4 - 22791*x^3 + 32144*x^2 - 17536*x + 3072)

private def p2 (x : ℚ) : ℚ :=
  -8*(2*x - 3)*(4*x - 7)*(4*x - 5)*q (x + 1)

/-- The polynomial for the telescoping difference in the summation index. -/
private def certificate (x y : ℚ) : ℚ :=
  2*(x - 1) *
    ((1632*x^3 - 5184*x^2 + 4064*x)*y^4 +
      (-1836*x^4 + 4200*x^3 + 612*x^2 - 4064*x)*y^3 +
      (-714*x^5 + 7266*x^4 - 19670*x^3 + 18166*x^2 - 3288*x - 1024)*y^2 +
      (2040*x^6 - 12345*x^5 + 27520*x^4 - 26697*x^3 + 9986*x^2 - 1048*x + 384)*y +
      (-4386*x^7 + 36015*x^6 - 124289*x^5 + 233247*x^4 - 256679*x^3 +
        165260*x^2 - 57296*x + 8128))

private lemma certificate_identity (x y : ℚ) :
    p0 x * shiftWeight x y 0 + p1 x * shiftWeight x y 1 + p2 x * shiftWeight x y 2 =
      stepNum x y * certificate x (y + 1) - previousDen x y * certificate x y := by
  norm_num [p0, p1, p2, q, shiftWeight, falling, stepNum, previousDen, certificate]
  ring

private def boundary (n k : ℕ) : ℚ :=
  previousDen n k * base n k * certificate n k

private lemma summand_difference {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    p0 n * term n k + p1 n * term (n - 1) k + p2 n * term (n - 2) k =
      boundary n (k + 1) - boundary n k := by
  have h0 : term n k = base n k * shiftWeight n k 0 := term_shift hn k 0 (by decide)
  rw [h0, term_shift hn k 1 (by decide), term_shift hn k 2 (by decide)]
  simp only [boundary, Nat.cast_add, Nat.cast_one]
  calc
    _ = base n k * (p0 n * shiftWeight n k 0 + p1 n * shiftWeight n k 1 +
        p2 n * shiftWeight n k 2) := by ring
    _ = _ := by
      rw [certificate_identity]
      linear_combination certificate n ((k : ℚ) + 1) * base_step hn k

/-- Extending the index range adds only zeros. -/
private lemma sum_terms {n m : ℕ} (h : n ≤ m) :
    ∑ k ∈ range (m / 2 + 1), term n k = (a n : ℚ) := by
  have hsub : range (n / 2 + 1) ⊆ range (m / 2 + 1) :=
    range_subset_range.mpr (by omega)
  calc
    _ = ∑ k ∈ range (n / 2 + 1), term n k := by
      symm
      apply sum_subset hsub
      intro k _ hk
      simp only [mem_range, not_lt] at hk
      simp [term, show ¬ 2*k ≤ n by omega]
    _ = _ := by
      simp only [a, Nat.cast_sum, Nat.cast_mul]
      apply sum_congr rfl
      intro k hk
      have hkn := mem_range.mp hk
      rw [term, if_pos (by omega : 2*k ≤ n)]

private lemma telescope (b : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ range m, (b (k + 1) - b k) = b m - b 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

private def orderTwo (x u v w : ℚ) : ℚ := p0 x * u + p1 x * v + p2 x * w

private lemma kotesovec (n : ℕ) (hn : 5 ≤ n) :
    orderTwo n (a n) (a (n - 1)) (a (n - 2)) = 0 := by
  calc
    _ = ∑ k ∈ range (n / 2 + 1),
        (p0 n * term n k + p1 n * term (n - 1) k + p2 n * term (n - 2) k) := by
      simp only [orderTwo, sum_add_distrib, ← mul_sum, sum_terms (le_refl n),
        sum_terms (Nat.sub_le n 1), sum_terms (Nat.sub_le n 2)]
    _ = ∑ k ∈ range (n / 2 + 1), (boundary n (k + 1) - boundary n k) := by
      exact sum_congr rfl (fun k _ => summand_difference hn k)
    _ = boundary n (n / 2 + 1) - boundary n 0 := telescope _ _
    _ = 0 := by
      have hlast : base n (n / 2 + 1) = 0 := by
        simp [base, show ¬ 2*(n / 2 + 1) ≤ n by omega]
      have hfirst : previousDen n 0 = 0 := by simp [previousDen]
      simp [boundary, hlast, hfirst]

private def orderFour (x u v w s t : ℚ) : ℚ :=
  7168*x*(2*x - 1)*(x - 1)*u -
    64*(x - 1)*(1759*x^2 - 5294*x + 5112)*v +
    12*(7561*x^3 - 75690*x^2 + 165271*x - 101070)*w +
    5*(110593*x^3 - 743946*x^2 + 1659971*x - 1232778)*s +
    2680*(4*x - 15)*(2*x - 7)*(4*x - 13)*t

/-- Ray's factorization, written after clearing the two polynomial denominators. -/
private lemma recurrence_factorization (x u v w s t : ℚ) :
    q x * q (x - 1) * orderFour x u v w s t =
      448 * q (x - 1) * orderTwo x u v w -
        20*(5151*x^2 - 21513*x + 20924) * orderTwo (x - 1) v w s -
        335 * q x * orderTwo (x - 2) w s t := by
  unfold orderFour orderTwo p0 p1 p2 q
  ring

private lemma q_pos {x : ℚ} (hx : 2 ≤ x) : 0 < q x := by
  have hq : q x = 51*(x - 2)^2 + 42*(x - 2) + 7 := by unfold q; ring
  rw [hq]
  have : 0 ≤ x - 2 := sub_nonneg.mpr hx
  positivity

private lemma mathar (n : ℕ) (hn : 7 ≤ n) :
    orderFour n (a n) (a (n - 1)) (a (n - 2)) (a (n - 3)) (a (n - 4)) = 0 := by
  have h0 := kotesovec n (by omega)
  have h1 : orderTwo ((n : ℚ) - 1) (a (n - 1)) (a (n - 2)) (a (n - 3)) = 0 := by
    simpa only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one,
      show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] using
      kotesovec (n - 1) (by omega)
  have h2 : orderTwo ((n : ℚ) - 2) (a (n - 2)) (a (n - 3)) (a (n - 4)) = 0 := by
    simpa only [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat,
      show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] using
      kotesovec (n - 2) (by omega)
  have he := recurrence_factorization n (a n) (a (n - 1)) (a (n - 2)) (a (n - 3)) (a (n - 4))
  rw [h0, h1, h2, mul_zero, mul_zero, mul_zero, sub_zero, sub_zero] at he
  have hx : (7 : ℚ) ≤ n := by exact_mod_cast hn
  exact (mul_eq_zero.mp he).resolve_left
    (mul_pos (q_pos (by linarith)) (q_pos (by linarith))).ne'

end OMA.Mathar348410

open OMA.Mathar348410 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348410.main := by
  intro n hn
  by_cases h : 7 ≤ n
  · have hh := mathar n h
    unfold orderFour at hh
    exact_mod_cast hh
  · interval_cases n <;> decide
