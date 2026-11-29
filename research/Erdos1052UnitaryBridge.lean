import research.Erdos1052Mersenne
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
This specializes the cyclotomic count to the original unitary-divisor sum.
The conversion to a product over the simple odd primes uses the reviewed
`kernel_balance_one` and the kernel extraction in upstream #40922.
Credit: @wtho704 for the cyclotomic bound.
-/

namespace Erdos1052Mersenne

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

/-- The Mersenne primes dividing the candidate and occurring to the first
power. The branch hypotheses force every odd prime other than 3 to be simple. -/
noncomputable def simpleMersennes (n : ℕ) : Finset ℕ :=
  mersennes ((n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ)))

private theorem unitary_simple_balance {n r m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n = 2^r*m) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ balance (2^r*m) P := by
  have n0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
    have : ¬2 ≤ n.factorization p := fun h =>
      hp3 ((hkernel p).mp ⟨prime,hp2,(prime.pow_dvd_iff_le_factorization n0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), n0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two, ha] at E
  exact ⟨hP,E⟩

theorem unitary_cyclotomic_budget {n r m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n = 2^r*m)
    (hr : 20 ≤ r) (hm : Odd m) :
    m.divisors.card + (chargedDivisors m).card ≤ (simpleMersennes n).card + 7 := by
  obtain ⟨hP,E⟩ := unitary_simple_balance hn hkernel he ha
  exact cyclotomic_divisor_budget hP E hr hm

theorem unitary_mersenne_growth {n r m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n = 2^r*m)
    (hr : 20 ≤ r) (hm : Odd m) (hk : k ≤ (goodPrimeDivisors m).card) :
    2^(k+1) ≤ (simpleMersennes n).card + 7 := by
  obtain ⟨hP,E⟩ := unitary_simple_balance hn hkernel he ha
  exact two_power_mersenne_cost hP E hr hm hk

theorem unitary_six_modulus_budget {n r m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n = 2^r*m)
    (hr : 33≤r) (hm : Odd m) :
    m.divisors.card + ((2^(2^r*m)+1).primeFactors.filter (fun q => q%1181895≠1)).card
      ≤ (simpleMersennes n).card+7 := by
  obtain ⟨hP,E⟩ := unitary_simple_balance hn hkernel he ha
  exact high_six_modulus_budget hP E hr hm

/-- At each exact two-adic level r ≥ 1, candidate exponents are absent on
arbitrarily long runs inside every progression of odd multipliers. -/
theorem unitary_forbidden_blocks {r Q s : ℕ} (hr : 0<r) (hQ : 0<Q)
    (hEven : Even Q) (hs : Odd s) (L : ℕ) :
    ∃ K T : ℕ, 0<T ∧ ∀ v j : ℕ, j<L →
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3 = 11 →
      padicValNat 2 n ≠ 2^r*(s+Q*(K+T*v+j)) := by
  have he : Even (2^r) := even_iff_two_dvd.mpr (dvd_pow_self 2 hr.ne')
  obtain ⟨K,T,hT,bad⟩ := forbidden_balance_blocks (by positivity : 0<2^r) he hQ hEven hs L
  refine ⟨K,T,hT,?_⟩
  intro v j hj n hn hkernel hex ha
  obtain ⟨hP,E⟩ := unitary_simple_balance hn hkernel hex ha
  exact bad v j hj _ hP E

/-- Every genuine candidate passes the full seed coprimality test at its exact level. -/
theorem unitary_full_seed_test {n r m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n = 2^r*m)
    (hr : 0<r) (hm : Odd m) : m.Coprime (2^(2^r*m)+1) := by
  obtain ⟨hP,E⟩ := unitary_simple_balance hn hkernel he ha
  have even : Even (2^r) := even_iff_two_dvd.mpr (dvd_pow_self 2 hr.ne')
  simpa only [pow_mul] using full_seed_filter (by positivity : 0<2^r) even hm hP E

end Erdos1052Mersenne
