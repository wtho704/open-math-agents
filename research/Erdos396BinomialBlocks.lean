import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-!
# Prime valuations of central binomial coefficients for Erdős 396

The block identity extends the accepted no-incoming-carry case in
`Erdos396.erdos_396.R1.H2.R3.H2.R2.H1`. It gives a necessary bound on prime powers
in any window of integers whose product divides the central binomial coefficient.
The last lemmas give a progression satisfying both carry conditions for primes up to `2 * k`.
-/

namespace OMA.BinomialBlocks

open scoped BigOperators

private theorem factorial_add_digit {p m i : ℕ} (hp : p.Prime) (hi : i < p) :
    (p * m + i).factorial.factorization p = m.factorial.factorization p + m := by
  induction i with
  | zero => simpa using Nat.factorization_factorial_mul (n := m) hp
  | succ i ih =>
    have hnd : ¬ p ∣ p * m + (i + 1) := by
      intro hd
      have d := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi d
    have hfac : (p * m + (i + 1)).factorial = (p * m + (i + 1)) * (p * m + i).factorial := by
      rw [← add_assoc, Nat.factorial_succ]
    rw [hfac, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
    exact ih (by omega)

private theorem factorial_division {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = (n / p).factorial.factorization p + n / p := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  exact factorial_add_digit hp (Nat.mod_lt _ hp.pos)

private theorem factorial_block {p : ℕ} (hp : p.Prime) (v m i : ℕ) (hi : i < p ^ v) :
    (p ^ v * m + i).factorial.factorization p =
      m.factorial.factorization p + i.factorial.factorization p + m * ∑ j ∈ Finset.range v, p ^ j := by
  induction v generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp
  | succ v ih =>
    have hid : i / p < p ^ v := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_succ] using hi)
    have hdiv : (p ^ (v + 1) * m + i) / p = p ^ v * m + i / p := by
      rw [pow_succ', mul_assoc, Nat.mul_add_div hp.pos]
    rw [factorial_division hp (p ^ (v + 1) * m + i), hdiv, ih (i / p) hid,
      factorial_division hp i, Finset.sum_range_succ]
    ring

private theorem factorial_successor (p n : ℕ) :
    (n + 1).factorial.factorization p = n.factorial.factorization p + (n + 1).factorization p := by
  rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
    add_comm]

private theorem central_binom_factorization (p n : ℕ) :
    (2 * n).factorial.factorization p = n.centralBinom.factorization p + 2 * n.factorial.factorization p := by
  have heq : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [two_mul, Nat.centralBinom_eq_two_mul_choose] using
      Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← heq, Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.centralBinom_pos n).ne'
    (Nat.factorial_ne_zero _), Finsupp.add_apply, Finsupp.add_apply]
  omega

/-- Splitting a number at a power of p adds the two block valuations,
with a correction depending on the carry across the boundary. -/
theorem central_binom_factorization_block {p : ℕ} (hp : p.Prime) (v m i : ℕ) (hi : i < p ^ v) :
    (p ^ v * m + i).centralBinom.factorization p =
      m.centralBinom.factorization p + i.centralBinom.factorization p +
        (2 * i / p ^ v) * (2 * m + 1).factorization p := by
  let c := 2 * i / p ^ v
  let r := 2 * i % p ^ v
  have hd : 0 < p ^ v := pow_pos hp.pos _
  have hr : r < p ^ v := Nat.mod_lt _ hd
  have hc : c ≤ 1 := by
    have h : c < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega
  have hcases : c = 0 ∨ c = 1 := by
    by_cases h : c = 0
    · exact Or.inl h
    · exact Or.inr (le_antisymm hc (Nat.pos_of_ne_zero h))
  have hlow : 2 * i = p ^ v * c + r := (Nat.div_add_mod _ _).symm
  have hfull : 2 * (p ^ v * m + i) = p ^ v * (2 * m + c) + r := by
    calc
      _ = (2 * (p ^ v * m)) + 2 * i := by ring
      _ = _ := by rw [hlow]; ring
  have hzero : c.factorial.factorization p = 0 := by
    rcases hcases with h | h <;> simp [h]
  have hinc : (2 * m + c).factorial.factorization p =
      (2 * m).factorial.factorization p + c * (2 * m + 1).factorization p := by
    rcases hcases with h | h
    · simp [h]
    · simpa only [h, one_mul] using factorial_successor p (2 * m)
  have hv := central_binom_factorization p (p ^ v * m + i)
  rw [hfull, factorial_block hp v (2 * m + c) r hr, factorial_block hp v m i hi, hinc] at hv
  have hvi := central_binom_factorization p i
  rw [hlow, factorial_block hp v c r hr, hzero, zero_add] at hvi
  have hvm := central_binom_factorization p m
  rw [hvm] at hv
  have hgeom : (2 * m + c) * (∑ j ∈ Finset.range v, p ^ j) =
      2 * (m * ∑ j ∈ Finset.range v, p ^ j) + c * ∑ j ∈ Finset.range v, p ^ j := by ring
  rw [hgeom] at hv
  change _ = _ + _ + c * (2 * m + 1).factorization p
  omega

/-- If a prime power divides both a window term and the central binomial coefficient,
and doubling the low digit produces no carry, the upper block must be large enough. -/
theorem large_prime_power_bound {p v n i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hv : 0 < v) (hin : i ≤ n) (hsmall : 2 * i < p)
    (hpow : p ^ v ∣ n - i) (hbin : p ^ v ∣ n.centralBinom) :
    p ^ v * (p ^ v + 1) ≤ 2 * (n - i) := by
  obtain ⟨m, hm⟩ := hpow
  have hn : n = p ^ v * m + i := by omega
  have hpv : p ≤ p ^ v := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ v from hv)
  have hlo : 2 * i < p ^ v := hsmall.trans_le hpv
  have hval : n.centralBinom.factorization p = m.centralBinom.factorization p := by
    rw [hn, central_binom_factorization_block hp v m i (by omega),
      Nat.factorization_centralBinom_eq_zero_of_two_mul_lt hsmall, Nat.div_eq_of_lt hlo]
    simp
  have hvle := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp hbin
  rw [hval] at hvle
  have hmpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hvle
    omega
  have hbound := Nat.pow_factorization_choose_le (p := p) (k := m) (show 0 < 2 * m by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose] at hbound
  have hle : p ^ v ≤ 2 * m := (Nat.pow_le_pow_right hp.pos hvle).trans hbound
  obtain ⟨a, ha⟩ := (hp.odd_of_ne_two hp2).pow (n := v)
  have hstrict : p ^ v + 1 ≤ 2 * m := by omega
  calc
    _ ≤ p ^ v * (2 * m) := Nat.mul_le_mul_left _ hstrict
    _ = _ := by rw [hm]; ring

/-- A large prime power in any single window term satisfies the bound
whenever the product of the full window divides the central binomial coefficient. -/
theorem large_prime_power_bound_of_window_dvd {p v n k i : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hpk : 2 * k < p) (hv : 0 < v) (hik : i ≤ k) (hkn : k < n)
    (hpow : p ^ v ∣ n - i) (hwindow : n.descFactorial (k + 1) ∣ n.centralBinom) :
    p ^ v * (p ^ v + 1) ≤ 2 * (n - i) := by
  have hterm : n - i ∣ n.descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun j => n - j) (Finset.mem_range.mpr (by omega))
  exact large_prime_power_bound hp (by omega) hv (by omega) (by omega)
    hpow (hpow.trans (hterm.trans hwindow))

/-- For a single term and prime, the necessary bound is attained. -/
theorem large_prime_power_bound_sharp {p v i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hv : 0 < v) (hi : 2 * i < p) :
    ∃ n : ℕ, i < n ∧ (n - i).factorization p = v ∧ n.centralBinom.factorization p = v ∧
      p ^ v * (p ^ v + 1) = 2 * (n - i) := by
  obtain ⟨a, ha⟩ := (hp.odd_of_ne_two hp2).pow (n := v)
  have h2a : p ^ v + 1 = 2 * (a + 1) := by omega
  have hle : a + 1 ≤ p ^ v := by omega
  have hdvd : p ∣ p ^ v := by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ v from hv)
  have hndvd : ¬ p ∣ a + 1 := by
    intro hd
    have hsum : p ∣ p ^ v + 1 := by rw [h2a]; exact dvd_mul_of_dvd_right hd 2
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp.one_lt ((Nat.dvd_add_right hdvd).mp hsum)
  have hnot2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.two_le hp2.symm)
  have hsymm : (p ^ v).choose a = (p ^ v).choose (a + 1) := by
    simpa only [show p ^ v - (a + 1) = a by omega] using Nat.choose_symm hle
  have hcentral : (a + 1).centralBinom = 2 * (p ^ v).choose (a + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← h2a, Nat.choose_succ_succ, hsymm, two_mul]
  have hval : (a + 1).centralBinom.factorization p = v := by
    rw [hcentral, Nat.factorization_mul (by decide) (Nat.choose_pos hle).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2, zero_add,
      Nat.factorization_choose_prime_pow hp hle (Nat.succ_ne_zero _),
      Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.sub_zero]
  have hpv : p ≤ p ^ v := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ v from hv)
  have hlo : 2 * i < p ^ v := hi.trans_le hpv
  let n := p ^ v * (a + 1) + i
  have hsub : n - i = p ^ v * (a + 1) := Nat.add_sub_cancel _ _
  have hpos : 0 < p ^ v * (a + 1) := Nat.mul_pos (pow_pos hp.pos _) (Nat.succ_pos _)
  refine ⟨n, Nat.lt_add_of_pos_left hpos, ?_, ?_, ?_⟩
  · rw [hsub, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.succ_ne_zero _), Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  · dsimp [n]
    rw [central_binom_factorization_block hp v (a + 1) i (by omega), hval,
      Nat.factorization_centralBinom_eq_zero_of_two_mul_lt hi, Nat.div_eq_of_lt hlo]
    simp
  · rw [hsub, h2a]
    ring

/-- A modulus for the carry conditions at primes at most `2 * k`. -/
def small_prime_modulus (k : ℕ) : ℕ :=
  (k + 1).factorial * ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, p

theorem small_prime_modulus_pos (k : ℕ) : 0 < small_prime_modulus k := by
  exact Nat.mul_pos (Nat.factorial_pos _)
    (Finset.prod_pos fun _ hq => ((Finset.mem_filter.mp hq).2).pos)

/-- The progression contains members above any prescribed bound. -/
theorem exists_small_prime_progression_member (k B : ℕ) :
    ∃ n : ℕ, max k B < n ∧ small_prime_modulus k ∣ n + 1 := by
  let m := small_prime_modulus k
  have hm : 1 ≤ m := small_prime_modulus_pos k
  have hlarge : max k B + 2 ≤ m * (max k B + 2) := by
    simpa using Nat.mul_le_mul_right (max k B + 2) hm
  refine ⟨m * (max k B + 2) - 1, by omega, ?_⟩
  change m ∣ m * (max k B + 2) - 1 + 1
  rw [Nat.sub_add_cancel (show 1 ≤ m * (max k B + 2) by omega)]
  exact dvd_mul_right m (max k B + 2)

private theorem term_factorization_of_succ_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n)
    (hpow : p ^ ((k + 1).factorial.factorization p + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  let e := (i + 1).factorization p
  have ha : n - i ≠ 0 := by omega
  have hb : i + 1 ≠ 0 := by omega
  have hle : e ≤ (k + 1).factorial.factorization p :=
    Nat.factorization_le_factorization_of_dvd_right (Nat.dvd_factorial (by omega) (by omega))
      hb (Nat.factorial_ne_zero _)
  have hsum : n - i + (i + 1) = n + 1 := by omega
  have hnext : p ^ (e + 1) ∣ n - i + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (Nat.succ_le_succ hle)).trans hpow
  have hterm : p ^ e ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hb).mpr le_rfl
  have hcur : p ^ e ∣ n - i + (i + 1) := (pow_dvd_pow p (Nat.le_succ e)).trans hnext
  have hval : e ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization ha).mp ((Nat.dvd_add_left hterm).mp hcur)
  refine le_antisymm ?_ hval
  apply le_of_not_gt
  intro hlt
  have hbig : p ^ (e + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization ha).mpr hlt
  have hbad : e + 1 ≤ e :=
    (hp.pow_dvd_iff_le_factorization hb).mp ((Nat.dvd_add_right hbig).mp hnext)
  exact Nat.not_succ_le_self e hbad

/-- On the progression, the window has the same `p`-valuation as `(k + 1)!`,
and the central binomial coefficient has at least one more factor of `p`. -/
theorem small_prime_window_valuation {p k n : ℕ} (hp : p.Prime) (hpk : p ≤ 2 * k)
    (hkn : k < n) (hmod : small_prime_modulus k ∣ n + 1) :
    (n.descFactorial (k + 1)).factorization p = (k + 1).factorial.factorization p ∧
      (k + 1).factorial.factorization p < n.centralBinom.factorization p := by
  have hprod : p ∣ ∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hfac : p ^ (k + 1).factorial.factorization p ∣ (k + 1).factorial :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr le_rfl
  have hpow : p ^ ((k + 1).factorial.factorization p + 1) ∣ n + 1 := by
    rw [pow_succ]
    exact (mul_dvd_mul hfac hprod).trans hmod
  constructor
  · rw [Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply (fun j hj => by have := Finset.mem_range.mp hj; omega),
      Nat.factorization_prod_apply (fun j _ => Nat.succ_ne_zero j)]
    exact Finset.sum_congr rfl fun j hj =>
      term_factorization_of_succ_dvd hp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkn hpow
  · exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp
      (hpow.trans (Nat.succ_dvd_centralBinom n))

/-- The progression satisfies the first two carry conditions of
`Erdos396.erdos_396.R1.H2.R3.H2.R2.H2`. -/
theorem small_prime_carry_conditions {k n : ℕ} (hkn : k < n)
    (hmod : small_prime_modulus k ∣ n + 1) :
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) := by
  have hsum (p : ℕ) (hp : p.Prime) :
      (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun j hj => by
      have := Finset.mem_range.mp hj
      omega)]
    simp only [Nat.factorization_def _ hp]
  have hcarry (p : ℕ) (hp : p.Prime) :
      n.centralBinom.factorization p =
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    have hlog : Nat.log p (n + n) < 2 * n + 1 :=
      (Nat.log_lt_self p (show n + n ≠ 0 by omega)).trans (by omega)
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using Nat.factorization_choose' hp hlog
  have htotal (p : ℕ) (hp : p.Prime) (hpk : p ≤ 2 * k) :
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    obtain ⟨hwin, hbin⟩ := small_prime_window_valuation hp hpk hkn hmod
    rw [← hsum p hp, ← hcarry p hp, hwin]
    exact hbin.le
  refine ⟨fun p hp hpk => htotal p hp (by omega), fun p hp _ hpk i hik _ => ?_⟩
  have hterm : padicValNat p (n - i) ≤ ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) :=
    Finset.single_le_sum (f := fun j => padicValNat p (n - j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  exact hterm.trans (htotal p hp hpk)

end OMA.BinomialBlocks
