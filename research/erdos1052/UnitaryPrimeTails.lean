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

/-- The congruence used by the last mixed-core sieve. This applies to any
odd prime factor of 2^a+1 whenever 2^b divides the exponent. -/
theorem seed_order_modulus {p a b : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (seed : p ∣ 2^a+1) (exponent : 2^b ∣ a) : 2^(b+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,rfl⟩ := exponent
  let x : ZMod p := (2:ZMod p)^t
  have z := (ZMod.natCast_eq_zero_iff (2^(2^b*t)+1) p).mpr seed
  have neg : x^(2^b) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    dsimp only [x]
    rw [← pow_mul, Nat.mul_comm t (2^b)]
    push_cast at z
    exact z
  have positive : 0 < 2^b := by positivity
  have xnz : x ≠ 0 := by
    intro h
    rw [h,zero_pow positive.ne'] at neg
    exact (one_ne_zero : (1:ZMod p) ≠ 0) (by simpa using (congrArg Neg.neg neg).symm)
  have diff : (-1:ZMod p) ≠ 1 := by
    intro h
    have hz : (2:ZMod p) = 0 := by linear_combination -h
    have dd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact odd (((Nat.dvd_prime Nat.prime_two).mp dd).resolve_left hp.ne_one)
  have pow1 : x^(2^(b+1)) = 1 := by rw [pow_succ,pow_mul,neg]; norm_num
  have od := orderOf_dvd_of_pow_eq_one pow1
  obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp od
  have big : b < j := by
    by_contra! small
    have div : orderOf x ∣ 2^b := eq ▸ pow_dvd_pow 2 small
    exact diff (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp div))
  have og : orderOf x = 2^(b+1) := by rw [eq, show j=b+1 by omega]
  rw [← og]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xnz)

end OMA.Erdos1052Abundance

