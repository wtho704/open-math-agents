import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact counts for the binary obstruction in Erdős problem 396

For n ≥ 18, the search asks that the product n(n−1)⋯(n−17) divide the central binomial
coefficient. This file counts the integers where the prime 2 alone prevents divisibility.
Theorems `bad_count` and `fibonacci_part` give the dyadic formula. The prefix recursions
also evaluate intervals with arbitrary binary endpoints. Desk note 198095 gives earlier
work on density zero for fixed finite sets of primes.
-/
namespace Erdos396Binary
open Finset

/-- The number of ones in the binary expansion. -/
def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

@[simp] theorem weight_zero : weight 0 = 0 := by decide
@[simp] theorem weight_one : weight 1 = 1 := by decide

theorem weight_join (b m r : ℕ) (hr : r < 2 ^ b) :
    weight (2 ^ b * m + r) = weight m + weight r := by
  by_cases hm : m = 0
  · simp [hm]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) r).2 hr
  have eq := Nat.digits_append_zeroes_append_digits
    (b := 2) (k := b - (Nat.digits 2 r).length) (m := m) (n := r)
    (by decide) (Nat.pos_of_ne_zero hm)
  rw [show (Nat.digits 2 r).length + (b - (Nat.digits 2 r).length) = b by omega] at eq
  simpa [weight, List.sum_append, Nat.add_comm] using (congrArg List.sum eq).symm

theorem factorial_weight (n : ℕ) : n.factorial.factorization 2 + weight n = n := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  have l := Nat.digit_sum_le 2 n
  simp only [Nat.reduceSub, one_mul] at h
  unfold weight
  omega

theorem weight_twice (n : ℕ) : weight (2*n) = weight n := by
  simpa using weight_join 1 n 0 (by decide)

theorem weight_odd (n : ℕ) : weight (2*n+1) = weight n + 1 := by
  simpa using weight_join 1 n 1 (by decide)

theorem central_valuation (n : ℕ) : n.centralBinom.factorization 2 = weight n := by
  have identity : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    simpa [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have h := congrArg (fun m : ℕ => m.factorization 2) identity
  have pos := n.centralBinom_pos
  simp only [Nat.factorization_mul (Nat.mul_ne_zero pos.ne' n.factorial_ne_zero) n.factorial_ne_zero,
    Nat.factorization_mul pos.ne' n.factorial_ne_zero, Finsupp.coe_add, Pi.add_apply] at h
  have hn := factorial_weight n
  have h2 := factorial_weight (2*n)
  rw [weight_twice] at h2
  omega

theorem difference_weight {n k : ℕ} (hk : k ≤ n) :
    (n.descFactorial k).factorization 2 + weight n = k + weight (n-k) := by
  have identity := Nat.factorial_mul_descFactorial hk
  have hd : n.descFactorial k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at identity
    exact n.factorial_ne_zero identity.symm
  have h := congrArg (fun m : ℕ => m.factorization 2) identity
  simp only [Nat.factorization_mul (n-k).factorial_ne_zero hd, Finsupp.coe_add, Pi.add_apply] at h
  have hn := factorial_weight n
  have hm := factorial_weight (n-k)
  omega

theorem predecessor_weight {m : ℕ} (hm : 0 < m) :
    weight (m-1) + 1 = weight m + m.factorization 2 := by
  have h := difference_weight (k := 1) hm
  simpa [Nat.descFactorial, Nat.add_comm] using h.symm

/-- Failure at the prime 2 only. -/
def Bad (n : ℕ) : Prop :=
  n.centralBinom.factorization 2 < (n.descFactorial 18).factorization 2

instance (n : ℕ) : Decidable (Bad n) :=
  Nat.decLt (n.centralBinom.factorization 2) ((n.descFactorial 18).factorization 2)

theorem bad_iff (n : ℕ) (hn : 18 ≤ n) :
    Bad n ↔ 2 * weight n < 18 + weight (n-18) := by
  unfold Bad
  rw [central_valuation]
  have h := difference_weight hn
  omega

theorem bad_low {m r : ℕ} (hm : 0 < m) (hr : r < 18) :
    Bad (32*m+r) ↔ weight m + 2 * weight r + 1 < 18 + weight (r+14) + m.factorization 2 := by
  rw [bad_iff _ (by omega), show 32*m+r-18 = 32*(m-1)+(r+14) by omega]
  rw [show (32:ℕ) = 2^5 by decide, weight_join _ _ _ (by omega), weight_join _ _ _ (by omega)]
  have := predecessor_weight hm
  omega

theorem bad_high {m r : ℕ} (hl : 18 ≤ r) (hr : r < 32) :
    Bad (32*m+r) ↔ weight m + 2 * weight r < 18 + weight (r-18) := by
  rw [bad_iff _ (by omega), show 32*m+r-18 = 32*m+(r-18) by omega]
  rw [show (32:ℕ) = 2^5 by decide, weight_join _ _ _ (by omega), weight_join _ _ _ (by omega)]
  omega


theorem weight_eq_zero (n : ℕ) : weight n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    have lt := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide : 1 < 2)
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have e : 2*(n/2) = n := by omega
      have w := weight_twice (n/2)
      rw [e] at w
      rw [w, ih _ lt]
      omega
    · have e : 2*(n/2)+1 = n := by omega
      have w := weight_odd (n/2)
      rw [e] at w
      omega

/-- The indicator for a positive upper block with digit weight at most its
trailing zero count plus a fixed allowance. -/
def term (c m : ℕ) : ℕ :=
  if 0 < m ∧ weight m ≤ 1 + m.factorization 2 + c then 1 else 0

def count (b c : ℕ) : ℕ := ∑ m ∈ range (2^b), term c m

@[simp] theorem term_zero (c : ℕ) : term c 0 = 0 := by simp [term]
@[simp] theorem count_zero (c : ℕ) : count 0 c = 0 := by simp [count]

theorem lower_bit_even (c m : ℕ) : term c (2*m) = term (c+1) m := by
  by_cases hz : m = 0
  · simp [hz]
  have hv : (2*m).factorization 2 = 1 + m.factorization 2 := by
    simp [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hz, Nat.prime_two.factorization_self]
  simp only [term, weight_twice, hv]
  congr 1
  apply propext
  omega

theorem lower_bit_odd (m : ℕ) : term 0 (2*m+1) = if m = 0 then 1 else 0 := by
  have hv : (2*m+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp [term, weight_odd, hv, weight_eq_zero]

theorem top_bit (b c m : ℕ) (h : m < 2^b) :
    term (c+1) (2^b+m) = term c m + (if m = 0 then 1 else 0) := by
  have big := Nat.two_pow_pos b
  have highWeight (x : ℕ) (hx : x < 2^b) : weight (2^b+x) = 1 + weight x := by
    simpa using weight_join b 1 x hx
  by_cases hz : m = 0
  · subst m
    have w := highWeight 0 big
    simp only [add_zero, weight_zero] at w
    simp [term, w, big]
  have hm := Nat.pos_of_ne_zero hz
  have ha := predecessor_weight hm
  have hb := predecessor_weight (show 0 < 2^b+m by omega)
  rw [show 2^b+m-1 = 2^b+(m-1) by omega, highWeight _ (by omega), highWeight _ h] at hb
  have hv : (2^b+m).factorization 2 = m.factorization 2 := by omega
  simp only [term, highWeight _ h, hv, if_neg hz, add_zero]
  congr 1
  apply propext
  omega

theorem sum_pairs (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    omega

theorem count_even_odd (b : ℕ) : count (b+1) 0 = count b 1 + 1 := by
  simp only [count, pow_succ', sum_pairs, lower_bit_even, lower_bit_odd, sum_add_distrib]
  simp

theorem count_top (b c : ℕ) : count (b+1) (c+1) = count b (c+1) + count b c + 1 := by
  simp only [count, pow_succ, Nat.mul_two, sum_range_add]
  have s := sum_congr (s₁ := range (2^b)) rfl
    (fun m hm => top_bit b c m (mem_range.mp hm))
  rw [s, sum_add_distrib]
  simp [Nat.add_assoc]

theorem count_fibonacci (b : ℕ) : count b 0 + 1 = Nat.fib (b+2) := by
  induction b using Nat.twoStepInduction with
  | zero => decide
  | one =>
    have h : count 1 0 = count 0 1 + 1 := count_even_odd 0
    rw [h, count_zero]
    decide
  | more b h1 h2 =>
    have e : count (b+1) 1 = count b 1 + count b 0 + 1 := count_top b 0
    calc
      count (b+1+1) 0 + 1 = (count b 0 + 1) + (count (b+1) 0 + 1) := by
        rw [count_even_odd (b+1), e, count_even_odd b]
        omega
      _ = Nat.fib (b+2) + Nat.fib ((b+1)+2) := by rw [h1, h2]
      _ = Nat.fib ((b+2)+2) := Nat.fib_add_two.symm


/-- The polynomial correction to the Fibonacci count, in the binomial basis. -/
def correction (b c : ℕ) : ℕ :=
  ∑ j ∈ range c, (Nat.fib (c+2-j) - 1) * b.choose j

theorem correction_succ (b c : ℕ) :
    correction (b+1) (c+1) = correction b (c+1) + correction b c := by
  unfold correction
  rw [sum_range_succ' _ c, sum_range_succ' (fun j => (Nat.fib (c+1+2-j)-1)*b.choose j) c]
  have ix (j : ℕ) : c+1+2-(j+1) = c+2-j := by omega
  simp only [ix, Nat.choose_succ_succ, Nat.mul_add, sum_add_distrib, Nat.choose_zero_right,
    Nat.mul_one, Nat.sub_zero, Nat.succ_eq_add_one]
  omega

theorem count_closed (b c : ℕ) :
    count b c + 1 + correction b c = Nat.fib (b+c+2) := by
  induction b generalizing c with
  | zero =>
    rw [count_zero, Nat.zero_add]
    cases c with
    | zero => decide
    | succ c =>
      simp only [correction, sum_range_succ' _ c, Nat.choose_zero_right, Nat.mul_one,
        Nat.sub_zero, Nat.choose_zero_succ, mul_zero, sum_const_zero, zero_add]
      have : 0 < Nat.fib (c+1+2) := Nat.fib_pos.mpr (by omega)
      omega
  | succ b ih =>
    cases c with
    | zero => simpa [correction] using count_fibonacci (b+1)
    | succ c =>
      calc
        count (b+1) (c+1) + 1 + correction (b+1) (c+1) =
            (count b c + 1 + correction b c) +
              (count b (c+1) + 1 + correction b (c+1)) := by
                rw [count_top, correction_succ]
                omega
        _ = Nat.fib (b+c+2) + Nat.fib (b+(c+1)+2) := by rw [ih, ih]
        _ = Nat.fib ((b+1)+(c+1)+2) := by
          rw [show b+(c+1)+2 = (b+c+2)+1 by omega,
            show b+1+(c+1)+2 = (b+c+2)+2 by omega, Nat.fib_add_two (n := b+c+2)]

def weightCount (b j : ℕ) : ℕ :=
  ∑ m ∈ range (2^b), if weight m = j then 1 else 0

theorem weight_count (b j : ℕ) : weightCount b j = b.choose j := by
  induction b generalizing j with
  | zero =>
    cases j <;> simp [weightCount, weight_eq_zero]
  | succ b ih =>
    cases j with
    | zero => simp [weightCount, weight_eq_zero]
    | succ j =>
      simp only [weightCount, pow_succ', sum_pairs, weight_twice, weight_odd,
        Nat.add_right_cancel_iff, sum_add_distrib]
      change weightCount b (j+1) + weightCount b j = _
      rw [ih, ih, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega

theorem weight_upto (b c : ℕ) :
    (∑ m ∈ range (2^b), if weight m ≤ c then 1 else 0) =
      ∑ j ∈ range (c+1), b.choose j := by
  simp_rw [← weight_count b]
  unfold weightCount
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  simp

def lowAllowance (r : ℕ) : ℕ := 15 + weight (r+14) - 2*weight r
def highAllowance (r : ℕ) : ℕ := 17 + weight (r-18) - 2*weight r

/-- Ignore the ineligible initial endpoints, where the window meets zero. -/
def endpoint (n : ℕ) : ℕ :=
  if 18 ≤ n ∧ Bad n then 1 else 0

theorem endpoint_low {m r : ℕ} (hr : r < 18) :
    endpoint (32*m+r) = term (lowAllowance r) m := by
  by_cases hm : m = 0
  · subst m
    simp [endpoint, Nat.not_le.mpr hr]
  have bound : ∀ i : Fin 18, 2*weight i ≤ 15+weight (i+14) := by decide +kernel
  have bb := bound ⟨r,hr⟩
  change 2*weight r ≤ 15+weight (r+14) at bb
  have hn : 18 ≤ 32*m+r := by omega
  simp only [endpoint, hn, true_and, term, Nat.pos_of_ne_zero hm]
  simp only [bad_low (Nat.pos_of_ne_zero hm) hr]
  unfold lowAllowance
  congr 1
  apply propext
  omega

theorem endpoint_high {m r : ℕ} (hl : 18 ≤ r) (hr : r < 32) :
    endpoint (32*m+r) = if weight m ≤ highAllowance r then 1 else 0 := by
  have bound : ∀ i : Fin 32, 2*weight i ≤ 17+weight (i-18) := by decide +kernel
  have bb := bound ⟨r,hr⟩
  change 2*weight r ≤ 17+weight (r-18) at bb
  have hn : 18 ≤ 32*m+r := by omega
  simp only [endpoint, hn, true_and]
  simp only [bad_high hl hr]
  unfold highAllowance
  congr 1
  apply propext
  omega

theorem block_sum (f : ℕ → ℕ) (span n : ℕ) :
    ∑ i ∈ range (span*n), f i =
      ∑ m ∈ range n, ∑ r ∈ range span, f (span*m+r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Exact count of endpoints in [18,2^(b+5)) failing the necessary test at 2. -/
theorem bad_count (b : ℕ) :
    (∑ n ∈ range (2^(b+5)), endpoint n) =
      (∑ r ∈ range 18, (Nat.fib (b+lowAllowance r+2) - 1 - correction b (lowAllowance r))) +
      ∑ d ∈ range 14, ∑ j ∈ range (highAllowance (18+d)+1), b.choose j := by
  have powEq : 2^(b+5) = 32*2^b := by rw [pow_add, Nat.mul_comm]; rfl
  rw [powEq, block_sum, sum_comm]
  rw [sum_range_add (fun r => ∑ m ∈ range (2^b), endpoint (32*m+r)) 18 14]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro r hr
    have h := mem_range.mp hr
    simp_rw [endpoint_low h]
    have hc := count_closed b (lowAllowance r)
    change count b (lowAllowance r) = _
    omega
  · apply sum_congr rfl
    intro r hr
    have h := mem_range.mp hr
    have hh : 18+r < 32 := by omega
    simp_rw [endpoint_high (show 18 ≤ 18+r by omega) hh]
    exact weight_upto _ _


/-- The entire Fibonacci contribution after summing the residue classes.
The correction in each residue is a fixed-degree polynomial in the bit length. -/
theorem fibonacci_part (b : ℕ) :
    (∑ r ∈ range 18, Nat.fib (b+lowAllowance r+2)) =
      18698 * Nat.fib (b+2) + 11556 * Nat.fib (b+1) := by
  have shift (r : ℕ) : Nat.fib (b+lowAllowance r+2) =
      Nat.fib (lowAllowance r)*Nat.fib (b+1) + Nat.fib (lowAllowance r+1)*Nat.fib (b+2) := by
    rw [show b+lowAllowance r+2 = lowAllowance r+(b+1)+1 by omega, Nat.fib_add]
  simp_rw [shift]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  have a : (∑ r ∈ range 18, Nat.fib (lowAllowance r)) = 11556 := by decide +kernel
  have d : (∑ r ∈ range 18, Nat.fib (lowAllowance r+1)) = 18698 := by decide +kernel
  rw [a,d,Nat.add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem below_two_pow_64 :
    (∑ n ∈ range (2^64), endpoint n) = 63138206706171852 := by
  refine (bad_count 59).trans ?_
  unfold correction
  simp_rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel


/-- Prefix counts for intervals whose endpoint is not a power of two. -/
def prefixCount (M c : ℕ) : ℕ := ∑ m ∈ range M, term c m
def light (M c : ℕ) : ℕ := ∑ m ∈ range M, if weight m ≤ c then 1 else 0

theorem odd_term (c m : ℕ) : term c (2*m+1) = if weight m ≤ c then 1 else 0 := by
  have hv : (2*m+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp only [term, weight_odd, hv]
  congr 1
  apply propext
  omega

theorem prefix_even (M c : ℕ) :
    prefixCount (2*M) c = prefixCount M (c+1) + light M c := by
  simp only [prefixCount, light, sum_pairs, lower_bit_even, odd_term, sum_add_distrib]

theorem prefix_odd (M c : ℕ) :
    prefixCount (2*M+1) c = prefixCount (M+1) (c+1) + light M c := by
  change (∑ m ∈ range (2*M+1), term c m) = _
  rw [sum_range_succ]
  change prefixCount (2*M) c + term c (2*M) = _
  rw [prefix_even, lower_bit_even]
  simp only [prefixCount, sum_range_succ]
  omega

theorem light_zero (M : ℕ) : light M 0 = if M = 0 then 0 else 1 := by
  cases M <;> simp [light, weight_eq_zero]

theorem light_top (b t c : ℕ) (ht : t ≤ 2^b) :
    light (2^b+t) (c+1) = light (2^b) (c+1) + light t c := by
  simp only [light, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  have wi : weight (2^b+i) = 1 + weight i := by
    simpa using weight_join b 1 i ((mem_range.mp hi).trans_le ht)
  simp only [wi]
  congr 1
  apply propext
  omega

theorem arbitrary_blocks (M : ℕ) :
    (∑ n ∈ range (32*M), endpoint n) =
      (∑ r ∈ range 18, prefixCount M (lowAllowance r)) +
      ∑ d ∈ range 14, light M (highAllowance (18+d)) := by
  rw [block_sum, sum_comm, sum_range_add (fun r => ∑ m ∈ range M, endpoint (32*m+r)) 18 14]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro r hr
    simp only [prefixCount, endpoint_low (mem_range.mp hr)]
  · apply sum_congr rfl
    intro r hr
    have h := mem_range.mp hr
    simp only [light, endpoint_high (show 18 ≤ 18+r by omega) (show 18+r < 32 by omega)]


theorem weight_le_bits (b m : ℕ) (hm : m < 2^b) : weight m ≤ b := by
  induction b generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this]
  | succ b ih =>
    rw [pow_succ] at hm
    by_cases h : m < 2^b
    · exact (ih m h).trans (Nat.le_succ b)
    have lo : m-2^b < 2^b := by omega
    have e : 2^b*1+(m-2^b) = m := by omega
    have hw := weight_join b 1 (m-2^b) lo
    rw [e, weight_one] at hw
    have := ih _ lo
    omega

theorem light_all {M b c : ℕ} (h : M ≤ 2^b) (hc : b ≤ c) : light M c = M := by
  unfold light
  calc
    _ = ∑ _m ∈ range M, 1 := by
      apply sum_congr rfl
      intro m hm
      exact if_pos ((weight_le_bits b m ((mem_range.mp hm).trans_le h)).trans hc)
    _ = M := by simp

def dyadicLight (b c : ℕ) : ℕ := ∑ j ∈ range (c+1), b.descFactorial j / j.factorial

theorem dyadicLight_eq (b c : ℕ) : light (2^b) c = dyadicLight b c := by
  simp only [light, weight_upto, dyadicLight, Nat.choose_eq_descFactorial_div_factorial]

/-- Count at most c one-bits below M without visiting its individual elements. -/
def lightFast : ℕ → ℕ → ℕ → ℕ
  | 0, M, _ => M
  | b+1, M, c =>
    if b+1 ≤ c then M
    else if M ≤ 2^b then lightFast b M c
    else dyadicLight b c + (if c = 0 then 0 else lightFast b (M-2^b) (c-1))

theorem lightFast_eq (b M c : ℕ) (hb : M ≤ 2^b) : lightFast b M c = light M c := by
  induction b generalizing M c with
  | zero =>
    exact (light_all hb (Nat.zero_le c)).symm
  | succ b ih =>
    simp only [lightFast]
    by_cases hc : b+1 ≤ c
    · rw [if_pos hc]
      exact (light_all hb hc).symm
    rw [if_neg hc]
    by_cases h : M ≤ 2^b
    · rw [if_pos h]
      exact ih M c h
    · rw [if_neg h]
      have pp := Nat.two_pow_pos b
      have HM : 0 < M := by omega
      rw [pow_succ] at hb
      have lo : M-2^b ≤ 2^b := by omega
      cases c with
      | zero =>
        simp [dyadicLight, light_zero, HM.ne']
      | succ c =>
        rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, ih _ _ lo]
        have split := light_top b (M-2^b) c lo
        rw [show 2^b+(M-2^b) = M by omega, dyadicLight_eq] at split
        exact split.symm

theorem prefix_halves (M c : ℕ) :
    prefixCount M c = prefixCount ((M+1)/2) (c+1) + light (M/2) c := by
  rcases Nat.mod_two_eq_zero_or_one M with h | h
  · have hh := prefix_even (M/2) c
    rw [show (M+1)/2 = M/2 by omega]
    rwa [show 2*(M/2) = M by omega] at hh
  · have hh := prefix_odd (M/2) c
    rwa [show 2*(M/2)+1 = M by omega, ← show (M+1)/2 = M/2+1 by omega] at hh

def prefixFast : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | b+1, M, c =>
    if M ≤ 1 then 0 else
      prefixFast b ((M+1)/2) (c+1) + lightFast b (M/2) c

theorem prefix_small {M c : ℕ} (h : M ≤ 1) : prefixCount M c = 0 := by
  rcases (show M=0 ∨ M=1 by omega) with rfl | rfl <;> simp [prefixCount]

theorem prefixFast_eq (b M c : ℕ) (hb : M ≤ 2^b) : prefixFast b M c = prefixCount M c := by
  induction b generalizing M c with
  | zero => exact (prefix_small hb).symm
  | succ b ih =>
    simp only [prefixFast]
    split_ifs with h
    · exact (prefix_small h).symm
    · rw [pow_succ] at hb
      rw [ih _ _ (by omega), lightFast_eq _ _ _ (by omega)]
      exact (prefix_halves M c).symm

def blockFast (b M : ℕ) : ℕ :=
  (∑ r ∈ range 18, prefixFast b M (lowAllowance r)) +
    ∑ d ∈ range 14, lightFast b M (highAllowance (18+d))

theorem blockFast_eq (b M : ℕ) (h : M ≤ 2^b) :
    (∑ n ∈ range (32*M), endpoint n) = blockFast b M := by
  simp only [blockFast, prefixFast_eq b M _ h, lightFast_eq b M _ h, arbitrary_blocks]

theorem interval_from_values {a b A B v : ℕ} (hab : a ≤ b)
    (lo : (∑ n ∈ range a, endpoint n) = A) (hi : (∑ n ∈ range b, endpoint n) = B)
    (hv : B - A = v) : (∑ n ∈ Ico a b, endpoint n) = v := by
  have s := sum_range_add_sum_Ico endpoint hab
  rw [lo,hi] at s
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem search_interval :
    (∑ n ∈ Ico (10^17) (2*10^17), endpoint n) = 1074818723035357 := by
  refine interval_from_values (by decide)
    (blockFast_eq 53 3125000000000000 (by decide))
    (blockFast_eq 53 6250000000000000 (by decide)) ?_
  decide +kernel


/-- Coefficients of the fixed correction polynomial, ordered by binomial degree. -/
def coefficients : List ℕ :=
  [30240, 18666, 11524, 7110, 4382, 2696, 1654, 1010, 612, 366, 214, 121, 66, 35, 18, 9, 4, 1]

def lowCol (j : ℕ) : ℕ :=
  ∑ r ∈ range 18, if j < lowAllowance r then Nat.fib (lowAllowance r+2-j)-1 else 0

def highCol (j : ℕ) : ℕ :=
  ∑ d ∈ range 14, if j ≤ highAllowance (18+d) then 1 else 0

theorem column_certificate : ∀ j : Fin 18,
    (if (j:ℕ)=0 then 18 else 0) + lowCol j = highCol j + coefficients[j.val]! := by
  decide +kernel

theorem pad_sum (a n : ℕ) (h : a ≤ n) (f : ℕ → ℕ) :
    (∑ j ∈ range a, f j) = ∑ j ∈ range n, if j<a then f j else 0 := by
  conv_rhs => rw [show n=a+(n-a) by omega, sum_range_add]
  have left : (∑ j ∈ range a, if j<a then f j else 0) = ∑ j ∈ range a, f j :=
    sum_congr rfl (fun _ hj => if_pos (mem_range.mp hj))
  have right : (∑ j ∈ range (n-a), if a+j<a then f (a+j) else 0) = 0 :=
    sum_eq_zero (fun _ _ => if_neg (by omega))
  rw [left, right, Nat.add_zero]

theorem low_columns (b : ℕ) :
    (∑ r ∈ range 18, correction b (lowAllowance r)) =
      ∑ j ∈ range 18, lowCol j * b.choose j := by
  have cap : ∀ r : Fin 18, lowAllowance r ≤ 18 := by decide +kernel
  simp only [lowCol, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  unfold correction
  rw [pad_sum (lowAllowance r) 18 (cap ⟨r, mem_range.mp hr⟩)]
  simp only [ite_mul, zero_mul]

theorem high_columns (b : ℕ) :
    (∑ d ∈ range 14, ∑ j ∈ range (highAllowance (18+d)+1), b.choose j) =
      ∑ j ∈ range 18, highCol j * b.choose j := by
  have cap : ∀ d : Fin 14, highAllowance (18+d)+1 ≤ 18 := by decide +kernel
  simp only [highCol, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [pad_sum (highAllowance (18+d)+1) 18 (cap ⟨d, mem_range.mp hd⟩)]
  simp only [ite_mul, zero_mul, one_mul, Nat.lt_succ_iff]

set_option maxHeartbeats 1200000 in
theorem column_balance (b : ℕ) :
    18 + (∑ j ∈ range 18, lowCol j * b.choose j) =
      (∑ j ∈ range 18, highCol j * b.choose j) +
        ∑ j ∈ range 18, coefficients[j]! * b.choose j := by
  have col (j : ℕ) (hj : j < 18) :
      (if j=0 then 18 else 0) + lowCol j = highCol j + coefficients[j]! :=
    column_certificate ⟨j,hj⟩
  have h : (∑ j ∈ range 18, ((if j=0 then 18 else 0) + lowCol j) * b.choose j) =
        ∑ j ∈ range 18, (highCol j + coefficients[j]!) * b.choose j :=
    sum_congr rfl (fun j hj => congrArg (fun v : ℕ => v * b.choose j) (col j (mem_range.mp hj)))
  simpa [add_mul, sum_add_distrib, ite_mul] using h

set_option maxHeartbeats 1500000 in
/-- A compact formula for every dyadic cutoff, with one fixed polynomial of degree 17. -/
theorem compact_count (b : ℕ) :
    (∑ n ∈ range (2^(b+5)), endpoint n) +
        (∑ j ∈ range 18, coefficients[j]! * b.choose j) =
      18698 * Nat.fib (b+2) + 11556 * Nat.fib (b+1) := by
  have group : (∑ n ∈ range (2^(b+5)), endpoint n) =
      (∑ r ∈ range 18, count b (lowAllowance r)) +
      ∑ j ∈ range 18, highCol j * b.choose j := by
    rw [show 2^(b+5) = 32*2^b by rw [pow_add, Nat.mul_comm]; rfl, arbitrary_blocks]
    apply congrArg (fun x : ℕ => (∑ r ∈ range 18, count b (lowAllowance r)) + x)
    change (∑ d ∈ range 14, ∑ m ∈ range (2^b), if weight m ≤ highAllowance (18+d) then 1 else 0) = _
    simp_rw [weight_upto]
    exact high_columns b
  have lows : (∑ r ∈ range 18, (count b (lowAllowance r) + 1 + correction b (lowAllowance r))) =
        ∑ r ∈ range 18, Nat.fib (b+lowAllowance r+2) :=
    sum_congr rfl (fun r _ => count_closed b (lowAllowance r))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at lows
  rw [fibonacci_part, low_columns] at lows
  have h := column_balance b
  omega

end Erdos396Binary
