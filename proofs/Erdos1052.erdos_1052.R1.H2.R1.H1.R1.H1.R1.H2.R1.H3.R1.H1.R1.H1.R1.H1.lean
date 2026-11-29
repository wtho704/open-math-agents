import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
# Odd multiples of 353 in the binary exponent of a unitary perfect number

A prime congruent to 2 modulo 3 in the cofactor of `2^353 + 1` gives one
repeated prime. The 37-digit factor's successors 419 and 1279 give another.
The unitary-divisor product makes the two repetitions independent.
The Lucas witnesses for the 37-digit factor and its two auxiliary primes
also occur in the merged exponent-11 sieve, PR #36608.
-/

namespace Erdos1052Odd353

open Finset OMA.R_Erdos1052_erdos_1052_R1

private abbrev seed : ℕ := 3803909572078746837295094051706948091

private theorem lucas_list {p g : ℕ} (L : List ℕ) (hL : L.prod = p - 1)
    (h1 : (g : ZMod p) ^ (p - 1) = 1)
    (hw : ∀ q ∈ L, q.Prime ∧ (g : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) h1
  intro q hq hd
  rw [← hL] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨hpr, hnr⟩ := hw r hr
  rwa [(Nat.prime_dvd_prime_iff_eq hq hpr).mp hqr]

private theorem prime_aux_1 : Nat.Prime 22165207135937 := by
  apply lucas_list (g := 3) [2, 2, 2, 2, 2, 2, 659, 1217, 431833]
  · decide
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self_left] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals
      constructor
      · norm_num
      · simp only [Nat.reduceSub, Nat.reduceDiv]
        reduce_mod_char
        decide

private theorem prime_aux_2 : Nat.Prime 20390349929234344504446761 := by
  apply lucas_list (g := 15) [2, 2, 2, 5, 11, 19, 83, 1325771, 22165207135937]
  · decide
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self_left] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_aux_1 | norm_num
      · simp only [Nat.reduceSub, Nat.reduceDiv]
        reduce_mod_char
        decide

private theorem prime_seed : Nat.Prime seed := by
  change Nat.Prime 3803909572078746837295094051706948091
  apply lucas_list (g := 10) [2, 3, 5, 23, 31, 31, 353, 797, 20390349929234344504446761]
  · decide
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self_left] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first | exact prime_aux_2 | norm_num
      · simp only [Nat.reduceSub, Nat.reduceDiv]
        reduce_mod_char
        decide

private lemma prime_factor_two_mod_three {N : ℕ} (hN : N % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  have find (L : List ℕ) (h : L.prod % 3 = 2) : ∃ q ∈ L, q % 3 = 2 := by
    induction L with
    | nil => norm_num at h
    | cons a L ih =>
      by_cases ha : a % 3 = 2
      · exact ⟨a, List.mem_cons_self, ha⟩
      have cases : a % 3 = 0 ∨ a % 3 = 1 := by omega
      rw [List.prod_cons, Nat.mul_mod] at h
      rcases cases with h0 | h1
      · simp [h0] at h
      · obtain ⟨q, hq, hmod⟩ := ih (by simpa [h1] using h)
        exact ⟨q, List.mem_cons_of_mem _ hq, hmod⟩
  obtain ⟨q, hq, hr⟩ := find N.primeFactorsList (by
    rw [Nat.prod_primeFactorsList (by omega : N ≠ 0)]
    exact hN)
  exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, hr⟩

private lemma simple_exponent {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hlo : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa using hd)
  have hhi : ¬ 2 ≤ n.factorization p := fun h => hs ((hp.pow_dvd_iff_le_factorization (k := 2) hn).mpr h)
  omega

/-- In a unitary perfect number with binary exponent an odd multiple of 353,
at least two distinct odd primes occur with exponent at least two. -/
theorem two_odd_squares {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 706 = 353) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p^2 ∣ n ∧ q^2 ∣ n := by
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have balance : ∏ r ∈ n.primeFactors, f r = 2*n := prod_eq_two_mul hn
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have factor {p : ℕ} (hp : p ∈ n.primeFactors) : f p ∣ 2*n := by
    rw [← balance]
    exact Finset.dvd_prod_of_mem f hp
  have pair {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
      f p * f q ∣ 2*n := by
    rw [← balance]
    have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
    simpa [hne] using Finset.prod_dvd_prod_of_subset _ _ f sub
  have cancel {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
    (hp.dvd_mul.mp hd).resolve_left fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have ht : 2 ∈ n.primeFactors := mem Nat.prime_two (Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    omega))
  have seed_dvd : 2^353+1 ∣ f 2 := by
    change 2^353+1 ∣ 1+2^n.factorization 2
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm
  -- The first repeated prime is either 3 or a prime congruent to 2 modulo 3
  -- from the odd cofactor. In either case it lies outside the four primes below.
  let D : ℕ := (2^353+1)/(3*seed)
  let K : Finset ℕ := {5,419,1279,seed}
  obtain ⟨r, hpr, hrd, hmod⟩ := prime_factor_two_mod_three (N := D) (by decide)
  have r2 : r ≠ 2 := fun e => (by decide : ¬ 2 ∣ D) (e ▸ hrd)
  have hrK : r ∉ K := fun h => (by decide : ∀ p ∈ K, ¬ p ∣ D) r h hrd
  have dr : r ∣ f 2 := hrd.trans ((by decide : D ∣ 2^353+1).trans seed_dvd)
  have r_in := cancel hpr r2 (dr.trans (factor ht))
  have left : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∉ K ∧ p^2 ∣ n := by
    by_cases hrs : r^2 ∣ n
    · exact ⟨r, hpr, r2, hrK, hrs⟩
    have hre := simple_exponent hn.2.ne' hpr r_in hrs
    have supply : 3 ∣ f r := by simpa [f, hre, Nat.dvd_iff_mod_eq_zero] using
      (show (1+r) % 3 = 0 by omega)
    have twice := Nat.mul_dvd_mul ((by decide : 3 ∣ 2^353+1).trans seed_dvd) supply
    exact ⟨3, Nat.prime_three, by decide, by decide,
      (by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left
        (twice.trans (pair ht (mem hpr r_in) r2.symm))⟩
  -- If the large seed, 419 and 1279 are all simple, the latter two
  -- contribute different factors of 5 to the unitary-divisor product.
  have right : ∃ q ∈ K, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    by_cases hs : seed^2 ∣ n
    · exact ⟨seed, by decide, prime_seed, by decide, hs⟩
    have seed_in := cancel prime_seed (by decide)
      (((by decide : seed ∣ 2^353+1).trans seed_dvd).trans (factor ht))
    have se := simple_exponent hn.2.ne' prime_seed seed_in hs
    have seed_next : 1+seed ∣ 2*n := by simpa [f,se] using factor (mem prime_seed seed_in)
    have h419 : 419 ∣ n := cancel (by norm_num) (by decide)
      ((by decide : 419 ∣ 1+seed).trans seed_next)
    have h1279 : 1279 ∣ n := cancel (by norm_num) (by decide)
      ((by decide : 1279 ∣ 1+seed).trans seed_next)
    by_cases u : 419^2 ∣ n
    · exact ⟨419, by decide, by norm_num, by decide, u⟩
    by_cases v : 1279^2 ∣ n
    · exact ⟨1279, by decide, by norm_num, by decide, v⟩
    have eu := simple_exponent hn.2.ne' (by norm_num) h419 u
    have ev := simple_exponent hn.2.ne' (by norm_num) h1279 v
    have hd := pair (mem (by norm_num) h419) (mem (by norm_num) h1279) (by decide)
    have h25 : 5^2 ∣ f 419 * f 1279 := by
      change 5^2 ∣ (1+419^_) * (1+1279^_)
      rw [eu, ev]
      decide
    exact ⟨5, by decide, by norm_num, by decide,
      (by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left (h25.trans hd)⟩
  obtain ⟨p, hp, hp2, hpK, hpSq⟩ := left
  obtain ⟨q, hqK, hq, hq2, hqSq⟩ := right
  exact ⟨p, q, hp, hq, hp2, hq2, fun e => hpK (e ▸ hqK), hpSq, hqSq⟩

end Erdos1052Odd353

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hrep _ _ _ _ _ _ hm _
  obtain ⟨p, q, hp, hq, hp2, hq2, hne, hps, hqs⟩ := Erdos1052Odd353.two_odd_squares hn hm
  exact (hne (((hrep p).mp ⟨hp, hp2, hps⟩).trans ((hrep q).mp ⟨hq, hq2, hqs⟩).symm)).elim
