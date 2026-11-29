import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2

/-!
# Fermat levels in the exponent-eleven branch of Erdős 1052

Write v₂(n) = 2^s m, with m odd, for a unitary perfect number n whose only
repeated odd prime is 3, with exponent 11. Every prime >3 dividing the Fermat
number F_s enters the residual set of simple primes. Its successors (prime
divisors >3 of p+1) enter the same set. No two parents have a common successor
and no successor can occur twice in a shift. None of the six stripped primes
can occur again.

The stripping and the prime-balance facts are due to the authors of upstream
#48339 and its antecedents (Dugongue, adammcarter, Rexarrior). The numerical
Fermat factors are from the FermatSearch factor table, with discovery credits
in the accompanying certificates. The new obstructions concern unitary perfect
numbers, including restrictions when the Fermat number itself is prime.
-/

namespace Erdos1052FermatLevels

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
/-- Repeated squaring computes 2^(2^r) modulo q without materializing the power. -/
def levelResidue (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | r+1 => let z := levelResidue q r; (z*z)%q

theorem levelResidue_correct (q r : ℕ) : levelResidue q r ≡ 2^(2^r) [MOD q] := by
  induction r with
  | zero => simpa [levelResidue] using Nat.mod_modEq 2 q
  | succ r ih =>
    simp only [levelResidue,pow_succ 2 r,pow_mul,pow_two]
    exact (Nat.mod_modEq _ q).trans (ih.mul ih)


def fermat (s : ℕ) : ℕ := 2^(2^s)+1

/-- All the closure information used by the certificates, after canceling
the six fixed simple primes from both sides of the unitary balance. -/
structure Support (s : ℕ) where
  primes : Finset ℕ
  reserved : ∀ {q}, q ∈ primes → q ∉ ({7,17,67,83,331,661} : Finset ℕ)
  seed : ∀ {q}, q.Prime → 3 < q → q ∣ fermat s → q ∈ primes
  step : ∀ {p q}, p ∈ primes → q.Prime → 3 < q → q ∣ p+1 → q ∈ primes
  square : ∀ {p q}, p ∈ primes → q.Prime → 3 < q → ¬q*q ∣ p+1
  unique : ∀ {p u q}, p ∈ primes → u ∈ primes → q.Prime → 3 < q →
    q ∣ p+1 → q ∣ u+1 → p = u

/-- The Fermat number divides the source at every exact level, even for
an odd multiplier different from one. -/
theorem support_of_unitary {n s m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n = 2^s*m) (hm : Odd m) :
    Nonempty (Support s) := by
  have n0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
    have : ¬2 ≤ n.factorization p := fun h =>
      hp3 ((hk p).mp ⟨prime,hp2,(prime.pow_dvd_iff_le_factorization n0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (show n.factorization 3 ≠ 0 by omega),n0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two,ha] at E
  let P := (n.primeFactors.erase 2).filter fun p => p ∉ ({3} : Finset ℕ)
  change (2^(2^s*m)+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
    2^(2^s*m+1)*3^11*(∏ p ∈ P,p) at E
  obtain ⟨st,_,_,_,_,_,se,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  let T := P \ {7,17,67,83,331,661}
  have sub : T ⊆ P := Finset.sdiff_subset
  have raw := E1052Strip.strip_eleven (E1052Strip.forced_fixed st se) E
  change (2^(2^s*m)+1)*8192*(∏ p ∈ T, (p+1)) =
    2^(2^s*m+1)*3^8*(∏ p ∈ T,p) at raw
  obtain ⟨step,seed,unique,_,_,square,_,_⟩ := facts (fun p h => hP p (sub h))
    (prime_dvd_prime_pow (e:=8) Nat.prime_three) raw
  have outside {q : ℕ} (h : 3<q) : q ∉ ({3} : Finset ℕ) := by simp; omega
  have source : fermat s ∣ 2^(2^s*m)+1 := by
    simpa [fermat,pow_mul] using hm.nat_add_dvd_pow_add_pow (2^(2^s)) 1
  exact ⟨{ primes := T
           reserved := fun h => (Finset.mem_sdiff.mp h).2
           seed := fun hp hb hd => seed _ hp (by omega) (outside hb) (hd.trans source)
           step := fun hm hp hb hd => step _ hp (by omega) (outside hb) _ hm hd
           square := fun hm hp hb => square _ hp (by omega) (outside hb) _ hm
           unique := fun hm hn hp hb => unique _ hp (by omega) (outside hb) _ hm _ hn }⟩

/-- A modular squaring certificate proves both divisibility and primality of
a tabulated small Fermat divisor by the order bound for its least prime factor. -/
theorem root_of_residue {s q : ℕ} (S : Support s)
    (ho : Odd q) (hb : 3 < q) (hsize : q < (2^(s+1)+1)^2)
    (hc : (levelResidue q s + 1)%q=0) : q ∈ S.primes := by
  have fac : q ∣ fermat s := Nat.modEq_zero_iff_dvd.mp
    ((((levelResidue_correct q s).add_right 1).symm : fermat s ≡ levelResidue q s+1 [MOD q]).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hc)))
  apply S.seed _ hb fac
  have prime := Nat.minFac_prime (show q ≠ 1 by omega)
  have odd : q.minFac ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ Nat.minFac_dvd q)
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt prime odd ((Nat.minFac_dvd q).trans fac)
  have pos : 0<k := by
    by_contra! hz
    have h0 : k=0 := by omega
    rw [h0,zero_mul,zero_add] at hk
    exact prime.ne_one hk
  have hl := Nat.mul_le_mul_right (2^(s+1)) pos
  have lo : 2^(s+1)+1 ≤ q.minFac := by omega
  by_contra np
  exact hsize.not_ge ((Nat.pow_le_pow_left lo 2).trans (Nat.minFac_sq_le_self ho.pos np))

/-- When k divides s, any odd divisor d of 2^k-1 divides 2^s-1 with odd
quotient. Hence 2^d+1 divides the odd half of F_s+1. -/
theorem divides_prime_successor {s k d p : ℕ} (hs : 0<s) (hks : k ∣ s)
    (hd : d ∣ 2^k-1) (hp : p ∣ 2^d+1) : p ∣ fermat s+1 := by
  have ht : d ∣ 2^s-1 := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hks)
  have hsEven : Even (2^s : ℕ) := Even.pow_of_ne_zero (by decide) (by omega)
  have hpos : 0 < (2:ℕ)^s := pow_pos (by decide) _
  have odd : Odd (2^s-1 : ℕ) := by
    obtain ⟨v,hv⟩ := hsEven
    exact ⟨v-1,by omega⟩
  obtain ⟨t,ht⟩ := ht
  have hot : Odd t := (Nat.odd_mul.mp (ht ▸ odd)).2
  have div : 2^d+1 ∣ 2^(2^s-1)+1 := by
    rw [ht,pow_mul]
    simpa using hot.nat_add_dvd_pow_add_pow (2^d) 1
  have eqn : fermat s+1 = (2^(2^s-1)+1)*2 := by
    have h := Nat.sub_add_cancel (show 1≤(2:ℕ)^s by omega)
    unfold fermat
    nth_rw 1 [←h]
    rw [pow_succ]
    omega
  rw [eqn]
  exact (hp.trans div).mul_right _

theorem period_root {s k d p : ℕ} (S : Support s) (hs : 1<s)
    (hf : (fermat s).Prime) (hks : k∣s) (hd : d∣2^k-1) (hp : p∣2^d+1)
    (prime : p.Prime) (big : 3<p) : p ∈ S.primes := by
  have hbig : 3 < fermat s := by
    have ha : 2 ≤ (2:ℕ)^s := Nat.le_self_pow (by omega) 2
    have hb := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
    unfold fermat
    omega
  exact S.step (S.seed hf hbig dvd_rfl) prime big (divides_prime_successor (by omega) hks hd hp)

end Erdos1052FermatLevels
