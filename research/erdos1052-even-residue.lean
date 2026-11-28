import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! Prime-source congruences and the remaining balance for the 8 mod 16 branch. -/

namespace OMA.UPNSeed

private theorem power_eq_neg_one_order {p j : ℕ} [Fact p.Prime] [Fact (2 < p)]
    {x : ZMod p} (hx : x ^ (2 ^ j) = -1) : 2 ^ (j + 1) ∣ p - 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] at hx
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf x = 2 ^ (j + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := j)
      (by rw [hx]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, hx]; norm_num)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

/-- Prime divisors of `2^a + 1` have the stronger congruence coming from 2 being a square. -/
theorem prime_dvd_seed {p a k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 2 ≤ k) (ha : 2 ^ k ∣ a) (hdiv : p ∣ 2 ^ a + 1) : 2 ^ (k + 2) ∣ p - 1 := by
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  let primeP : Fact p.Prime := ⟨hp⟩
  let oddP : Fact (2 < p) := ⟨hp3⟩
  obtain ⟨t, rfl⟩ := ha
  have hd : (2 : ZMod p) ^ (2 ^ k * t) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      using (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have hneg : (2 : ZMod p) ^ (2 ^ k * t) = -1 := eq_neg_of_add_eq_zero_left hd
  have hpow : ((2 : ZMod p) ^ t) ^ (2 ^ k) = -1 := by
    rwa [← pow_mul, Nat.mul_comm]
  have h8 : 8 ∣ p - 1 := (pow_dvd_pow 2 (by omega : 3 ≤ k + 1)).trans
    (power_eq_neg_one_order hpow)
  have hmod : p % 8 = 1 := by
    obtain ⟨c, hc⟩ := h8
    omega
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl hmod)
  apply power_eq_neg_one_order (x := y ^ t) (j := k + 1)
  calc
    (y ^ t) ^ (2 ^ (k + 1)) = (y * y) ^ (2 ^ k * t) := by
      rw [← pow_mul, pow_succ, ← sq, ← pow_mul]
      congr 1
      ring
    _ = -1 := by rwa [← hy]

end OMA.UPNSeed

namespace OMA.UPNSeed

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

private theorem two_not_dvd_seed {a : ℕ} (ha : 0 < a) : ¬2 ∣ 2 ^ a + 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ]
  exact fun hd => (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_right (dvd_mul_left 2 (2 ^ b))).mpr hd)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- Strip the ten forced simple primes when the two-adic exponent is 8 modulo 16.
The quotient of `2^a + 1` has prime factors only in the class 1 modulo 32. -/
theorem residual_mod_sixteen {a : ℕ} {P : Finset ℕ} (ha : a % 16 = 8) (hbig : 18 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∈ P) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p)) :
    let Q := P \ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ)
    ∃ u : ℕ, 2 ^ a + 1 = 257 * u ∧
      u * (∏ p ∈ Q, (p + 1)) = 2 ^ (a - 18) * 3 ^ 5 * 5 * (∏ p ∈ Q, p) ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p ≠ 257 ∧ 32 ∣ p - 1) ∧
      (∑ p ∈ Q, (p + 1).factorization 3) = 5 := by
  let D : Finset ℕ := {5, 7, 11, 17, 43, 67, 83, 257, 331, 661}
  let Q := P \ D
  change ∃ u : ℕ, 2 ^ a + 1 = 257 * u ∧
    u * (∏ p ∈ Q, (p + 1)) = 2 ^ (a - 18) * 3 ^ 5 * 5 * (∏ p ∈ Q, p) ∧
    (∀ p : ℕ, p.Prime → p ∣ u → p ≠ 257 ∧ 32 ∣ p - 1) ∧
    (∑ p ∈ Q, (p + 1).factorization 3) = 5
  obtain ⟨step, seed, _, _, no_sq, _, kernel, _⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have hfixed := E1052Strip.forced_fixed step kernel
  have h257 : 257 ∣ 2 ^ a + 1 := by
    simpa [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) ha)
  have p257 := seed 257 (by decide) (by decide) (by decide) h257
  have p43 := step 43 (by decide) (by decide) (by decide) 257 p257 (by decide)
  have p11 := step 11 (by decide) (by decide) (by decide) 43 p43 (by decide)
  have hD : D ⊆ P := by
    simp only [D, insert_subset_iff, singleton_subset_iff] at ⊢
    exact ⟨h5, hfixed (by decide), p11, hfixed (by decide), p43, hfixed (by decide),
      hfixed (by decide), p257, hfixed (by decide), hfixed (by decide)⟩
  obtain ⟨u, hu⟩ := h257
  have hnum : (∏ p ∈ D, (p + 1)) = 147758217360703488 := by decide
  have hden : (∏ p ∈ D, p) = 88002209880245045 := by decide
  have hpow : 2 ^ (a + 1) = 2 ^ (a - 18) * 2 ^ 19 := by
    rw [← pow_add, show a - 18 + 19 = a + 1 by omega]
  have hbal := E
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hD,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hD, hnum, hden, hpow, hu] at hbal
  have res : u * (∏ p ∈ Q, (p + 1)) =
      2 ^ (a - 18) * 3 ^ 5 * 5 * (∏ p ∈ Q, p) := by
    dsimp [Q]
    nlinarith only [hbal]
  have hd8 : 2 ^ 3 ∣ a := by change 8 ∣ a; omega
  have hoddSeed : ¬2 ∣ 2 ^ a + 1 := two_not_dvd_seed (by omega)
  have hroot (p : ℕ) (hp : p.Prime) (hpU : p ∣ u) : p ≠ 257 ∧ 32 ∣ p - 1 := by
    have hdiv : p ∣ 2 ^ a + 1 := hu ▸ hpU.mul_left _
    have hp2 : p ≠ 2 := fun e => hoddSeed (e ▸ hdiv)
    refine ⟨?_, prime_dvd_seed hp hp2 (by decide : 2 ≤ 3) hd8 hdiv⟩
    rintro rfl
    exact no_sq 257 hp hp2 (by decide) (hu ▸ Nat.mul_dvd_mul_left 257 hpU)
  refine ⟨u, hu, res, hroot, ?_⟩
  have h3u : u.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬32 ∣ 3 - 1) (hroot 3 Nat.prime_three h).2)
  have hu0 : u ≠ 0 := by intro e; simp [e] at hu
  have hQp (p : ℕ) (hp : p ∈ Q) : p.Prime := (hP p (mem_sdiff.mp hp).1).1
  have hqp0 : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQp p hp).ne_zero
  have hqs0 : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => by omega
  have hz : ∑ p ∈ Q, p.factorization 3 = 0 := sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun h => h3
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQp p hp)).mp h) ▸ (mem_sdiff.mp hp).1)
  have hpow3 : (2 ^ (a - 18)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hf := congrArg (fun x : ℕ => x.factorization 3) res
  change (u * (∏ p ∈ Q, (p + 1))).factorization 3 =
    (2 ^ (a - 18) * 3 ^ 5 * 5 * (∏ p ∈ Q, p)).factorization 3 at hf
  rw [Nat.factorization_mul hu0 (prod_ne_zero_iff.mpr hqs0),
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hqp0),
    Nat.factorization_mul (by positivity) (by decide : 5 ≠ 0),
    Nat.factorization_mul (by positivity) (by decide : 3 ^ 5 ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hqs0, Nat.factorization_prod_apply hqp0,
    h3u, hz, hpow3, Nat.factorization_pow_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 5)] at hf
  simpa using hf


private theorem seed_mod_period {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) : p ∣ 2 ^ (a % (p - 1)) + 1 := by
  let primeP : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le)
  have he := ZMod.pow_card_sub_one_eq_one hz
  have hcast := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at hcast
  rw [← Nat.mod_add_div a (p - 1), pow_add, pow_mul, he, one_pow, mul_one] at hcast
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hcast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem small_seed_certificate :
    ∀ j : Fin 53, ∀ t : Fin (2 * j.val),
      let p := 32 * j.val + 1
      let e := 16 * t.val + 8
      p.Prime → p ∣ 2 ^ e + 1 → p = 257 ∨ (48 ∣ p - 1 ∧ e % 48 = 24) ∨
        (400 ∣ p - 1 ∧ e % 400 = 200) ∨ (464 ∣ p - 1 ∧ e % 464 = 232) := by
  decide +kernel

/-- Using the existing exclusions at 24, 200, and 232, there is no second
prime factor of `2^a + 1` below 1697 in the 8 mod 16 branch. -/
theorem other_seed_ge_1697 {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hne : p ≠ 257)
    (ha : a % 16 = 8) (hd : p ∣ 2 ^ a + 1)
    (h24 : a % 48 ≠ 24) (h200 : a % 400 ≠ 200) (h232 : a % 464 ≠ 232) : 1697 ≤ p := by
  have h32 : 32 ∣ p - 1 := prime_dvd_seed hp hp2 (by decide : 2 ≤ 3)
    (by change 8 ∣ a; omega) hd
  let r := a % (p - 1)
  have hrmod : r % 16 = 8 := by
    dsimp [r]
    rwa [Nat.mod_mod_of_dvd _ ((by decide : 16 ∣ 32).trans h32)]
  by_contra hsmall
  obtain ⟨j, hj⟩ := h32
  have pform : p = 32 * j + 1 := by have := hp.two_le; omega
  have jbound : j < 53 := by omega
  have plarge : 0 < p - 1 := by have := hp.two_le; omega
  have hrlt : r < 32 * j := by rw [← hj]; exact Nat.mod_lt _ plarge
  let t : Fin (2 * j) := ⟨r / 16, by omega⟩
  have hr : 16 * t.val + 8 = r := by change 16 * (r / 16) + 8 = r; omega
  have hclass := small_seed_certificate ⟨j, jbound⟩ t (pform ▸ hp) (by
    change 32 * j + 1 ∣ 2 ^ (16 * t.val + 8) + 1
    rw [hr, ← pform]
    exact seed_mod_period hp hp2 hd)
  change 32 * j + 1 = 257 ∨ (48 ∣ 32 * j + 1 - 1 ∧ (16 * t.val + 8) % 48 = 24) ∨
    (400 ∣ 32 * j + 1 - 1 ∧ (16 * t.val + 8) % 400 = 200) ∨
    (464 ∣ 32 * j + 1 - 1 ∧ (16 * t.val + 8) % 464 = 232) at hclass
  rw [hr, ← pform] at hclass
  have liftRemainder (m c : ℕ) (hm : m ∣ p - 1) (hc : r % m = c) : a % m = c := by
    change (a % (p - 1)) % m = c at hc
    rwa [Nat.mod_mod_of_dvd _ hm] at hc
  rcases hclass with heq | ⟨hm, hr⟩ | ⟨hm, hr⟩ | ⟨hm, hr⟩
  · exact hne heq
  · exact h24 (liftRemainder _ _ hm hr)
  · exact h200 (liftRemainder _ _ hm hr)
  · exact h232 (liftRemainder _ _ hm hr)


private theorem seed_square_of_dvd_exponent {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : p ∣ a) (hd : p ∣ 2 ^ a + 1) : p * p ∣ 2 ^ a + 1 := by
  let primeP : Fact p.Prime := ⟨hp⟩
  have hop := hp.odd_of_ne_two hp2
  have hn2 : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨b, rfl⟩ := hpa
  let x : ℕ := 2 ^ b
  have hxpow : x ^ p = 2 ^ (p * b) := by dsimp [x]; rw [← pow_mul, Nat.mul_comm]
  have hx : ¬p ∣ x := fun h => hn2 (hp.dvd_of_dvd_pow h)
  have hcast : (x : ZMod p) ^ p + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ p + 1) p).mpr (hxpow ▸ hd)
    push_cast at h
    exact h
  have hfrob : (x : ZMod p) ^ p = x := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.ModEq.pow_prime_eq_self hp (x : ℤ))
    push_cast at h
    exact h
  have hbase : p ∣ x + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rwa [hfrob] at hcast
  have hval := padicValNat.pow_add_pow (y := 1) hop hbase hx hop
  have hpos : 1 ≤ padicValNat p (x + 1) := (padicValNat_dvd_iff_le (by positivity)).mp
    (by simpa using hbase : p ^ 1 ∣ x + 1)
  rw [one_pow, padicValNat.self hp.one_lt] at hval
  have hsq : p ^ 2 ∣ x ^ p + 1 := (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  rwa [pow_two, hxpow] at hsq

/-- In any positive even-exponent balance with sole repeated odd prime 3,
no prime of `2^a + 1` can also divide `a`. -/
theorem even_seed_coprime {a e : ℕ} {P : Finset ℕ} (ha : 0 < a) (heven : Even a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ P, p)) : a.Coprime (2 ^ a + 1) := by
  by_contra hcop
  obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd (show a.gcd (2 ^ a + 1) ≠ 1 from hcop)
  have hpa := hg.trans (Nat.gcd_dvd_left _ _)
  have hpd := hg.trans (Nat.gcd_dvd_right _ _)
  have hp2 : p ≠ 2 := fun h => two_not_dvd_seed ha (h ▸ hpd)
  have hp3 : p ≠ 3 := by
    intro h
    have hd : 3 ∣ 2 ^ a + 1 := h ▸ hpd
    have hcast := (ZMod.natCast_eq_zero_iff _ 3).mpr hd
    push_cast at hcast
    obtain ⟨b, hb⟩ := heven
    rw [show a = 2 * b by omega, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow] at hcast
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hcast
  obtain ⟨_, _, _, _, no_sq, _, _, _⟩ := facts hP (prime_dvd_prime_pow (e := e) Nat.prime_three) E
  exact no_sq p hp hp2 (by simpa using hp3) (seed_square_of_dvd_exponent hp hp2 hpa hpd)

/-- This excludes the entire class of odd multiples of `8 * 257`. -/
theorem fermat_prime_not_dvd_exponent {a e : ℕ} {P : Finset ℕ} (ha : a % 16 = 8)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ p ∈ P, p)) : ¬257 ∣ a := by
  have heven : Even a := ⟨a / 2, by omega⟩
  have hcop := even_seed_coprime (by omega) heven hP E
  have hd : 257 ∣ 2 ^ a + 1 := by
    simpa [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) ha)
  intro h
  exact (by decide : ¬257 ∣ 1) (show 257 ∣ 1 by
    rw [← show a.gcd (2 ^ a + 1) = 1 from hcop]
    exact Nat.dvd_gcd h hd)

end OMA.UPNSeed

