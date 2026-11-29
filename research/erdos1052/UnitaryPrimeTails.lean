import TailAbundance
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2

/-!
Apply the uniform prime-support bounds to the exact balance in the Erdős 1052
problem tree. The divisibility input is @ubuwaits's merged seed_divisibility.
Compile TailAbundance.lean as module TailAbundance on the project Lean path.
-/
namespace OMA.Erdos1052Abundance

open scoped BigOperators

private lemma odd_support {c a : ℕ} (ha : 0 < a) (S : Finset ℕ)
    (support : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) :
    ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
  intro p hp
  refine ⟨(support p hp).1, ?_⟩
  rintro rfl
  exact (support 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)

theorem balanced_seed_octave {a c : ℕ} (ha : 0 < a) (hc : Odd c) (S : Finset ℕ)
    (support : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) (N : ℕ) :
    smallFactorCount N (2^a+1) + (S.filter (fun p => N < p ∧ p ≤ 2*N)).card ≤
      smallFactorCount N c + (S.filter (fun p => p ≤ 2*N ∧ jump p = 1)).card :=
  seed_octave_card N hc.pos (Nat.succ_pos _) S (odd_support ha S support)
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S balance)

theorem balanced_million {a c : ℕ} (ha : 0 < a) (hc : Odd c) (S : Finset ℕ)
    (factors : c.primeFactorsList.length ≤ 10) (support : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (S.filter (fun p => 1048576 < p ∧ p ≤ 2097152)).card ≤ 17 ∧
      (∏ p ∈ S.filter (fun p => 1048576 ≤ p), ratio p) < (1000037:ℚ)/1000000 := by
  have full := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S balance
  have budget : (∏ p ∈ S, jump p) ∣ c * ∏ p ∈ S, p := (dvd_mul_left _ _).trans full
  have odd := odd_support ha S support
  exact ⟨at_most_seventeen hc.pos factors S odd budget, million_prime_tail hc.pos factors S odd budget⟩

end OMA.Erdos1052Abundance

