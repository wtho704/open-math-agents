import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! Split the 8 mod 16 branch of Erdős 1052 using two forced small prime divisors.

The normalization uses studer’s forced chain from PR 35627. The path-product and
Mersenne estimates come from the formalization of Graham’s method in the parent reductions. -/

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

end OMA.UPNSeed

namespace OMA.UPNEvenWeight

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (B_anti B_step exists_child facts mersenne_bound one_add_le_B path_bound two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one prime_dvd_prime_pow two_pow_of_no_odd_prime)

private theorem parent_multiplier {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c % 2 = 1) (hd : c ∣ p + 1) : ∃ k : ℕ, p + 1 = 2 * c * k := by
  have htwo : 2 ∣ p + 1 := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
    exact ⟨j + 1, by omega⟩
  have cop : Nat.Coprime 2 c := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  exact cop.mul_dvd_of_dvd_of_dvd htwo hd

set_option maxHeartbeats 1000000 in
private theorem small_predecessor_table {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (19 ∣ p + 1 → p = 37 ∨ 113 ≤ p) ∧
    (23 ∣ p + 1 → 137 ≤ p) ∧
    (29 ∣ p + 1 → 173 ≤ p) ∧
    (31 ∣ p + 1 → p = 61 ∨ 433 ≤ p) ∧
    (37 ∣ p + 1 → p = 73 ∨ 443 ≤ p) ∧
    (47 ∣ p + 1 → 281 ≤ p) ∧
    (53 ∣ p + 1 → 211 ≤ p) ∧
    (61 ∣ p + 1 → 487 ≤ p) ∧
    (71 ∣ p + 1 → 283 ≤ p) ∧
    (73 ∣ p + 1 → 1021 ≤ p) ∧
    (127 ∣ p + 1 → 761 ≤ p) := by
  repeat' constructor
  · intro hd
    by_cases large : 113 ≤ p
    · exact Or.inr large
    · obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 19) (by decide) hd
      have hbounded : k ≤ 2 := by omega
      interval_cases k
      · omega
      · exact Or.inl (by omega)
      · have he : p = 75 := by omega
        subst p
        norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 23) (by decide) hd
    have hbounded : k ≤ 2 := by omega
    interval_cases k
    · omega
    · have he : p = 45 := by omega
      subst p
      norm_num at hp
    · have he : p = 91 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 29) (by decide) hd
    have hbounded : k ≤ 2 := by omega
    interval_cases k
    · omega
    · have he : p = 57 := by omega
      subst p
      norm_num at hp
    · have he : p = 115 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_cases large : 433 ≤ p
    · exact Or.inr large
    · obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 31) (by decide) hd
      have hbounded : k ≤ 6 := by omega
      interval_cases k
      · omega
      · exact Or.inl (by omega)
      · have he : p = 123 := by omega
        subst p
        norm_num at hp
      · have he : p = 185 := by omega
        subst p
        norm_num at hp
      · have he : p = 247 := by omega
        subst p
        norm_num at hp
      · have he : p = 309 := by omega
        subst p
        norm_num at hp
      · have he : p = 371 := by omega
        subst p
        norm_num at hp
  · intro hd
    by_cases large : 443 ≤ p
    · exact Or.inr large
    · obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 37) (by decide) hd
      have hbounded : k ≤ 5 := by omega
      interval_cases k
      · omega
      · exact Or.inl (by omega)
      · have he : p = 147 := by omega
        subst p
        norm_num at hp
      · have he : p = 221 := by omega
        subst p
        norm_num at hp
      · have he : p = 295 := by omega
        subst p
        norm_num at hp
      · have he : p = 369 := by omega
        subst p
        norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 47) (by decide) hd
    have hbounded : k ≤ 2 := by omega
    interval_cases k
    · omega
    · have he : p = 93 := by omega
      subst p
      norm_num at hp
    · have he : p = 187 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 53) (by decide) hd
    have hbounded : k ≤ 1 := by omega
    interval_cases k
    · omega
    · have he : p = 105 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 61) (by decide) hd
    have hbounded : k ≤ 3 := by omega
    interval_cases k
    · omega
    · have he : p = 121 := by omega
      subst p
      norm_num at hp
    · have he : p = 243 := by omega
      subst p
      norm_num at hp
    · have he : p = 365 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 71) (by decide) hd
    have hbounded : k ≤ 1 := by omega
    interval_cases k
    · omega
    · have he : p = 141 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 73) (by decide) hd
    have hbounded : k ≤ 6 := by omega
    interval_cases k
    · omega
    · have he : p = 145 := by omega
      subst p
      norm_num at hp
    · have he : p = 291 := by omega
      subst p
      norm_num at hp
    · have he : p = 437 := by omega
      subst p
      norm_num at hp
    · have he : p = 583 := by omega
      subst p
      norm_num at hp
    · have he : p = 729 := by omega
      subst p
      norm_num at hp
    · have he : p = 875 := by omega
      subst p
      norm_num at hp
  · intro hd
    by_contra large
    obtain ⟨k, hk⟩ := parent_multiplier hp hp2 (c := 127) (by decide) hd
    have hbounded : k ≤ 2 := by omega
    interval_cases k
    · omega
    · have he : p = 253 := by omega
      subst p
      norm_num at hp
    · have he : p = 507 := by omega
      subst p
      norm_num at hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem small_three_leaf_table : ∀ q : Fin 191, q.val.Prime → 19 ≤ q.val →
    3 ∣ q.val + 1 → ¬ 5 ∣ q.val + 1 →
    (∀ s ∈ (q.val + 1).primeFactors, s = 2 ∨ s = 3 ∨ s = 5) →
    q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private theorem small_five_leaf_table : ∀ q : Fin 59, q.val.Prime → 19 ≤ q.val →
    5 ∣ q.val + 1 → q.val = 19 ∨ q.val = 29 := by decide +kernel

private theorem correction_le {L : Finset ℕ} {predicate : ℕ → Prop} [DecidablePred predicate]
    {t : ℚ} (ht : 1 ≤ t)
    (hunique : ∀ p ∈ L, ∀ q ∈ L, predicate p → predicate q → p = q) :
    (∏ p ∈ L, if predicate p then t else 1) ≤ t := by
  rw [Finset.prod_ite_one L predicate hunique]
  split
  · exact le_rfl
  · exact ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- With at most one of 19, 23 and 31 present, the product of ratios is below 1.191. -/
theorem weight_lt_of_at_most_one_small {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hmin : ∀ p ∈ Q, 19 ≤ p)
    (hsmall : ¬ ((19 ∈ Q ∧ 23 ∈ Q) ∨ (19 ∈ Q ∧ 31 ∈ Q) ∨ (23 ∈ Q ∧ 31 ∈ Q)))
    (hclosed : ∀ c : ℕ, c.Prime → c ∉ ({2, 3, 5} : Finset ℕ) →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q)
    (hunique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ Q, ∀ q ∈ Q, c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 5) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) < 1191 / 1000 := by
  let basicWeight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

  let pathWeight (p : ℕ) : ℚ :=
    if p = 19 then 56 / 51 else
    if p = 23 then 18 / 17 else
    if p = 29 then 45 / 43 else
    if p = 31 then 256 / 243 else
    if p = 37 then 266 / 255 else
    if p = 47 then 36 / 35 else
    if p = 53 then 36 / 35 else
    if p = 61 then 248 / 243 else
    if p = 71 then 48 / 47 else
    if p = 73 then 259 / 255 else
    if p = 127 then 96 / 95 else
    if p < 19 then 1 else basicWeight p

  have pathWeight_bounds {p : ℕ} (hp : 19 ≤ p) :
      1 + 1 / (p : ℚ) ≤ pathWeight p ∧ pathWeight p ≤ basicWeight p := by
    unfold pathWeight
    repeat' split
    all_goals
      first
      | (subst_vars; norm_num [basicWeight]; done)
      | exact False.elim (by omega)
      | exact ⟨one_add_le_B (by omega), le_rfl⟩

  have pathWeight_step {p c : ℕ} (hp : p.Prime) (hmin : 19 ≤ p)
      (hc : c.Prime) (hcmin : 19 ≤ c) (hd : c ∣ p + 1) :
      (1 + 1 / (c : ℚ)) * pathWeight p ≤ pathWeight c := by
    have hparent := small_predecessor_table hp (by omega)
    obtain ⟨h19, h23, h29, h31, h37, h47, h53, h61, h71, h73, h127⟩ := hparent
    have hpos : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
    have hbound (b : ℕ) (hb : 2 ≤ b) (hbp : b ≤ p) :
        (1 + 1 / (c : ℚ)) * pathWeight p ≤ (1 + 1 / (c : ℚ)) * basicWeight b :=
      mul_le_mul_of_nonneg_left ((pathWeight_bounds hmin).2.trans (B_anti hb hbp)) hpos
    by_cases e19 : c = 19
    · subst c
      rcases h19 hd with rfl | hb
      · norm_num [pathWeight]
      · exact (hbound 113 (by decide) hb).trans (by norm_num [basicWeight, pathWeight])
    by_cases e23 : c = 23
    · subst c
      exact (hbound 137 (by decide) (h23 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e29 : c = 29
    · subst c
      exact (hbound 173 (by decide) (h29 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e31 : c = 31
    · subst c
      rcases h31 hd with rfl | hb
      · norm_num [pathWeight]
      · exact (hbound 433 (by decide) hb).trans (by norm_num [basicWeight, pathWeight])
    by_cases e37 : c = 37
    · subst c
      rcases h37 hd with rfl | hb
      · norm_num [pathWeight]
      · exact (hbound 443 (by decide) hb).trans (by norm_num [basicWeight, pathWeight])
    by_cases e47 : c = 47
    · subst c
      exact (hbound 281 (by decide) (h47 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e53 : c = 53
    · subst c
      exact (hbound 211 (by decide) (h53 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e61 : c = 61
    · subst c
      exact (hbound 487 (by decide) (h61 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e71 : c = 71
    · subst c
      exact (hbound 283 (by decide) (h71 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e73 : c = 73
    · subst c
      exact (hbound 1021 (by decide) (h73 hd)).trans (by norm_num [basicWeight, pathWeight])
    by_cases e127 : c = 127
    · subst c
      exact (hbound 761 (by decide) (h127 hd)).trans (by norm_num [basicWeight, pathWeight])
    rw [show pathWeight c = basicWeight c by
      simp [pathWeight, e19, e23, e29, e31, e37, e47, e53, e61, e71, e73, e127, not_lt.mpr hcmin]]
    exact (mul_le_mul_of_nonneg_left (pathWeight_bounds hmin).2 hpos).trans
      (B_step hc.two_le (two_mul_le hc (by omega) hp (by omega) hd))

  let threeUnit : ℚ := 96 / 95
  let extra23 : ℚ := 285 / 272
  let extra47 : ℚ := 57 / 56
  let extra71 : ℚ := 9025 / 9024
  let fiveUnit : ℚ := 26 / 25

  have budgeted_leaf_weight {p : ℕ} (hp : p.Prime) (hpmin : 19 ≤ p)
      (small : ∀ s ∈ (p + 1).primeFactors, s = 2 ∨ s = 3 ∨ s = 5)
      (hbudgeted : 3 ∣ p + 1 ∨ 5 ∣ p + 1)
      {fiveCap : ℚ} (hcap : fiveUnit ≤ fiveCap) (hcap19 : p = 19 → (56 / 51 : ℚ) ≤ fiveCap) :
      pathWeight p ≤ threeUnit ^ (p + 1).factorization 3 * (if p = 23 then extra23 else 1) *
        (if p = 47 then extra47 else 1) * (if p = 71 then extra71 else 1) *
        (if 5 ∣ p + 1 then fiveCap else 1) := by
    have hbase : 1 ≤ threeUnit := by norm_num [threeUnit]
    by_cases hf : 5 ∣ p + 1
    · have h23 : p ≠ 23 := fun e => (by decide : ¬ 5 ∣ 23 + 1) (e ▸ hf)
      have h47 : p ≠ 47 := fun e => (by decide : ¬ 5 ∣ 47 + 1) (e ▸ hf)
      have h71 : p ≠ 71 := fun e => (by decide : ¬ 5 ∣ 71 + 1) (e ▸ hf)
      simp only [h23, h47, h71, if_false, if_pos hf, mul_one]
      have hcap0 : 0 ≤ fiveCap := (by norm_num [fiveUnit] : 0 ≤ fiveUnit).trans hcap
      by_cases hlarge : 59 ≤ p
      · calc
          pathWeight p ≤ basicWeight p := (pathWeight_bounds hpmin).2
          _ ≤ basicWeight 59 := B_anti (by decide) hlarge
          _ ≤ fiveUnit := by norm_num [basicWeight, fiveUnit]
          _ ≤ fiveCap := hcap
          _ ≤ threeUnit ^ (p + 1).factorization 3 * fiveCap := by
            simpa only [one_mul] using (mul_le_mul_of_nonneg_right (one_le_pow₀ hbase) hcap0 :
              1 * fiveCap ≤ threeUnit ^ (p + 1).factorization 3 * fiveCap)
      · rcases small_five_leaf_table ⟨p, by omega⟩ hp hpmin hf with h | h
        · change p = 19 at h
          subst p
          have v : (20 : ℕ).factorization 3 = 0 := by decide +kernel
          simpa [pathWeight, v] using hcap19 rfl
        · change p = 29 at h
          subst p
          have v : (30 : ℕ).factorization 3 = 1 := by decide +kernel
          calc
            pathWeight 29 ≤ threeUnit ^ (30 : ℕ).factorization 3 * fiveUnit := by
              norm_num [pathWeight, v, threeUnit, fiveUnit]
            _ ≤ threeUnit ^ (30 : ℕ).factorization 3 * fiveCap :=
              mul_le_mul_of_nonneg_left hcap (pow_nonneg (by norm_num [threeUnit]) _)
    · have h3 := hbudgeted.resolve_right hf
      by_cases hlarge : 191 ≤ p
      · have h23 : p ≠ 23 := by omega
        have h47 : p ≠ 47 := by omega
        have h71 : p ≠ 71 := by omega
        simp only [h23, h47, h71, hf, if_false, mul_one]
        have hv := Nat.prime_three.factorization_pos_of_dvd (by omega) h3
        calc
          pathWeight p ≤ basicWeight p := (pathWeight_bounds hpmin).2
          _ ≤ basicWeight 191 := B_anti (by decide) hlarge
          _ = threeUnit ^ 1 := by norm_num [basicWeight, threeUnit]
          _ ≤ threeUnit ^ (p + 1).factorization 3 := pow_le_pow_right₀ hbase hv
      · obtain h | h | h | h | h := small_three_leaf_table ⟨p, by omega⟩ hp hpmin h3 hf small
        · change p = 23 at h
          subst p
          have v : (24 : ℕ).factorization 3 = 1 := by decide +kernel
          norm_num [pathWeight, basicWeight, v, threeUnit, extra23, extra47, extra71]
        · change p = 47 at h
          subst p
          have v : (48 : ℕ).factorization 3 = 1 := by decide +kernel
          norm_num [pathWeight, basicWeight, v, threeUnit, extra23, extra47, extra71]
        · change p = 53 at h
          subst p
          have v : (54 : ℕ).factorization 3 = 3 := by decide +kernel
          norm_num [pathWeight, basicWeight, v, threeUnit, extra23, extra47, extra71]
        · change p = 71 at h
          subst p
          have v : (72 : ℕ).factorization 3 = 2 := by decide +kernel
          norm_num [pathWeight, basicWeight, v, threeUnit, extra23, extra47, extra71]
        · change p = 107 at h
          subst p
          have v : (108 : ℕ).factorization 3 = 3 := by decide +kernel
          norm_num [pathWeight, basicWeight, v, threeUnit, extra23, extra47, extra71]

  obtain ⟨g, hg⟩ := exists_child ({2, 3, 5} : Finset ℕ)
  let L := Q.filter (fun p => g p ∉ Q)
  have hpath : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ L, pathWeight p :=
    path_bound g pathWeight Q.card Q rfl (fun p hp => (hQ p hp).pos)
      (fun p hp hgp => by
        have h1 := hmin p hp
        have h2 := hmin (g p) hgp
        have hmul := two_mul_le (hQ (g p) hgp) (by omega) (hQ p hp) (by omega) (hg p).1
        omega)
      (fun p hp q hq hgp he => by
        have h := hmin (g p) hgp
        exact hunique (g p) (hQ (g p) hgp) (by omega) (by omega) p hp q hq
          (hg p).1 (he ▸ (hg q).1))
      (fun p hp => (pathWeight_bounds (hmin p hp)).1)
      (fun p hp hgp => pathWeight_step (hQ p hp) (hmin p hp) (hQ (g p) hgp)
        (hmin (g p) hgp) (hg p).1)
  have hL (p : ℕ) (hp : p ∈ L) : p ∈ Q := (mem_filter.mp hp).1
  have hleaf (p : ℕ) (hp : p ∈ L) :
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ ({2, 3, 5} : Finset ℕ) := by
    by_cases one : g p = 1
    · exact (hg p).2.1 one
    · obtain ⟨hp', h2, hn⟩ := (hg p).2.2.1 one
      exact False.elim ((mem_filter.mp hp).2 (hclosed (g p) hp' hn p (hL p hp) (hg p).1))
  let T := L.filter (fun p => 3 ∣ p + 1 ∨ 5 ∣ p + 1)
  let M := L.filter (fun p => ¬ (3 ∣ p + 1 ∨ 5 ∣ p + 1))
  have hTQ : T ⊆ Q := fun p hp => hL p (mem_filter.mp hp).1
  have hMQ : M ⊆ Q := fun p hp => hL p (mem_filter.mp hp).1
  have hMers : ∀ p ∈ M, ∃ k, p + 1 = 2 ^ k := by
    intro p hp
    obtain ⟨hpL, hnone⟩ := mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have h := hleaf p hpL c hc hc2 hd
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hc2 rfl
    · exact hnone (Or.inl hd)
    · exact hnone (Or.inr hd)
  let m31 : ℚ := if 31 ∈ Q then 256 / 243 else 1
  let c23 : ℚ := if 23 ∈ Q then extra23 else 1
  let c5 : ℚ := if 19 ∈ Q then 56 / 51 else fiveUnit
  have hcap : fiveUnit ≤ c5 := by unfold c5; split <;> norm_num [fiveUnit]
  have hc5 : 1 ≤ c5 := (by norm_num [fiveUnit] : 1 ≤ fiveUnit).trans hcap
  have hc23 : 1 ≤ c23 := by unfold c23; split <;> norm_num [extra23]
  have hm31 : 1 ≤ m31 := by unfold m31; split <;> norm_num
  let mWeight (p : ℕ) := if p = 31 then m31 else pathWeight p
  have mAgree (p : ℕ) (hp : p ∈ M) : mWeight p = pathWeight p := by
    by_cases e : p = 31
    · subst p
      simp [mWeight, m31, hMQ hp, pathWeight]
    · simp [mWeight, e]
  have hM : ∏ p ∈ M, pathWeight p ≤ m31 * (96 / 95) * (2048 / 2047) := by
    have bound := mersenne_bound mWeight M (fun p hp => hQ p (hMQ hp)) hMers
      (fun p hp => by
        rw [mAgree p hp]
        exact ⟨(by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)).trans_le
          (pathWeight_bounds (hmin p (hMQ hp))).1, (pathWeight_bounds (hmin p (hMQ hp))).2⟩)
      (by
        norm_num [mWeight, pathWeight]
        exact hm31)
    calc
      (∏ p ∈ M, pathWeight p) = ∏ p ∈ M, mWeight p := prod_congr rfl (fun p hp => (mAgree p hp).symm)
      _ ≤ _ := bound
      _ = _ := by simp [mWeight, pathWeight]
  have hpf (p : ℕ) (hp : p ∈ T) :
      ∀ s ∈ (p + 1).primeFactors, s = 2 ∨ s = 3 ∨ s = 5 := by
    intro s hs
    by_cases he : s = 2
    · exact Or.inl he
    · have h := hleaf p (mem_filter.mp hp).1 s (Nat.prime_of_mem_primeFactors hs) he
        (Nat.dvd_of_mem_primeFactors hs)
      simpa only [mem_insert, mem_singleton] using h
  have hβ (p : ℕ) (hp : p ∈ T) : 0 ≤ pathWeight p :=
    (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)).trans (pathWeight_bounds (hmin p (hTQ hp))).1
  have habove := Finset.prod_le_prod hβ (fun p hp =>
    budgeted_leaf_weight (hQ p (hTQ hp)) (hmin p (hTQ hp)) (hpf p hp) (mem_filter.mp hp).2 hcap
      (fun e => by subst p; simp [c5, hTQ hp]))
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum] at habove
  have hsum : (∑ p ∈ T, (p + 1).factorization 3) ≤ 5 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTQ (fun _ _ _ => Nat.zero_le _)).trans hbudget
  have hpow := pow_le_pow_right₀ (by norm_num [threeUnit] : 1 ≤ threeUnit) hsum
  have h23 : (∏ p ∈ T, if p = 23 then extra23 else 1) ≤ c23 := by
    by_cases hin : 23 ∈ Q
    · simpa only [c23, if_pos hin] using
        (correction_le (L := T) (predicate := fun p => p = 23)
          (by norm_num [extra23] : 1 ≤ extra23) (fun _ _ _ _ a b => a.trans b.symm))
    · have eq : (∏ p ∈ T, if p = 23 then extra23 else 1) = 1 := by
        apply prod_eq_one
        intro p hp
        have hne : p ≠ 23 := fun e => hin (e ▸ hTQ hp)
        exact if_neg hne
      simp [c23, hin, eq]
  have h47 := correction_le (L := T) (predicate := fun p => p = 47)
    (by norm_num [extra47] : 1 ≤ extra47) (fun _ _ _ _ a b => a.trans b.symm)
  have h71 := correction_le (L := T) (predicate := fun p => p = 71)
    (by norm_num [extra71] : 1 ≤ extra71) (fun _ _ _ _ a b => a.trans b.symm)
  have h5 := correction_le (L := T) (predicate := fun p => 5 ∣ p + 1)
    hc5 (fun p hp q hq a b =>
      hunique 5 (by decide) (by decide) (by decide) p (hTQ hp) q (hTQ hq) a b)
  have hT : (∏ p ∈ T, pathWeight p) ≤ threeUnit ^ 5 * c23 * extra47 * extra71 * c5 := by
    have hpos23 : 0 ≤ ∏ p ∈ T, if p = 23 then extra23 else 1 :=
      prod_nonneg fun _ _ => by split <;> norm_num [extra23]
    have hpos47 : 0 ≤ ∏ p ∈ T, if p = 47 then extra47 else 1 :=
      prod_nonneg fun _ _ => by split <;> norm_num [extra47]
    have hpos71 : 0 ≤ ∏ p ∈ T, if p = 71 then extra71 else 1 :=
      prod_nonneg fun _ _ => by split <;> norm_num [extra71]
    have hpos5 : 0 ≤ ∏ p ∈ T, if 5 ∣ p + 1 then c5 else 1 :=
      prod_nonneg fun _ _ => by
        split
        · exact (zero_le_one.trans hc5)
        · norm_num
    have hc23pos : 0 ≤ c23 := zero_le_one.trans hc23
    apply habove.trans
    gcongr
  have hsplit : (∏ p ∈ T, pathWeight p) * (∏ p ∈ M, pathWeight p) =
      ∏ p ∈ L, pathWeight p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => 3 ∣ p + 1 ∨ 5 ∣ p + 1) pathWeight
  have hnum : (threeUnit ^ 5 * c23 * extra47 * extra71 * c5) *
      (m31 * (96 / 95) * (2048 / 2047)) < 1191 / 1000 := by
    by_cases h19 : 19 ∈ Q
    · have h23 : 23 ∉ Q := fun h => hsmall (Or.inl ⟨h19, h⟩)
      have h31 : 31 ∉ Q := fun h => hsmall (Or.inr (Or.inl ⟨h19, h⟩))
      norm_num [c23, c5, m31, h19, h23, h31, threeUnit, extra47, extra71, fiveUnit]
    · by_cases h23 : 23 ∈ Q
      · have h31 : 31 ∉ Q := fun h => hsmall (Or.inr (Or.inr ⟨h23, h⟩))
        norm_num [c23, c5, m31, h19, h23, h31, threeUnit, extra23, extra47, extra71, fiveUnit]
      · by_cases h31 : 31 ∈ Q <;>
          norm_num [c23, c5, m31, h19, h23, h31, threeUnit, extra47, extra71, fiveUnit]
  calc
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ L, pathWeight p := hpath
    _ = (∏ p ∈ T, pathWeight p) * (∏ p ∈ M, pathWeight p) := hsplit.symm
    _ ≤ (threeUnit ^ 5 * c23 * extra47 * extra71 * c5) *
          (m31 * (96 / 95) * (2048 / 2047)) :=
      mul_le_mul hT hM (prod_nonneg fun p hp =>
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)).trans
          (pathWeight_bounds (hmin p (hMQ hp))).1)
        (by have := zero_le_one.trans hc23; have := zero_le_one.trans hc5
            dsimp [threeUnit, extra47, extra71]; positivity)
    _ < 1191 / 1000 := hnum

private theorem weight_gt_of_balance {a u : ℕ} {Q : Finset ℕ} (ha : 18 ≤ a)
    (hQ : ∀ p ∈ Q, p.Prime) (hu : 2 ^ a + 1 = 257 * u)
    (E : u * (∏ p ∈ Q, (p + 1)) = 2 ^ (a - 18) * 3 ^ 5 * 5 * (∏ p ∈ Q, p)) :
    (1191 / 1000 : ℚ) < ∏ p ∈ Q, (1 + 1 / (p : ℚ)) := by
  let t : ℕ := 2 ^ (a - 18)
  have hp : 2 ^ a = 262144 * t := by
    dsimp [t]
    rw [← show (2 : ℕ) ^ 18 = 262144 by decide, ← pow_add, show 18 + (a - 18) = a by omega]
  have hNat : (262144 * t + 1) * (∏ p ∈ Q, (p + 1)) = 312255 * t * (∏ p ∈ Q, p) := by
    calc
      (262144 * t + 1) * (∏ p ∈ Q, (p + 1)) = 257 * (u * (∏ p ∈ Q, (p + 1))) := by
        rw [← hp, hu]
        ring
      _ = _ := by
        rw [E]
        dsimp [t]
        ring
  have hCast := congrArg (fun m : ℕ => (m : ℚ)) hNat
  push_cast at hCast
  have hD : 0 < ∏ p ∈ Q, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hQ p hp).pos
  have ht : 1 ≤ t := Nat.succ_le_of_lt (show 0 < t by dsimp [t]; positivity)
  have hT : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hnt : 0 < 262144 * (t : ℚ) + 1 := by linarith
  have hW : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) = (312255 * (t : ℚ)) / (262144 * (t : ℚ) + 1) := by
    have hProd : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) =
        (∏ p ∈ Q, ((p : ℚ) + 1)) / (∏ p ∈ Q, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hQ p hp).ne_zero
      field_simp
    rw [hProd, div_eq_div_iff hD.ne' hnt.ne', mul_comm (∏ p ∈ Q, ((p : ℚ) + 1))]
    exact hCast
  rw [hW, lt_div_iff₀ hnt]
  linarith

private theorem residual_primes_below_19 : ∀ p : Fin 19, p.val.Prime → p.val ≠ 2 → p.val ≠ 3 →
    p.val ∉ ({5, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) →
    p.val = 13 := by decide +kernel

set_option maxHeartbeats 700000 in
/-- The balance in the 8 mod 16 branch forces at least two of the primes 19, 23 and 31. -/
theorem residual_has_two_small_primes {a : ℕ} {P : Finset ℕ} (ha : a % 16 = 8) (hbig : 18 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∈ P) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p)) :
    (19 ∈ P ∧ 23 ∈ P) ∨ (19 ∈ P ∧ 31 ∈ P) ∨ (23 ∈ P ∧ 31 ∈ P) := by
  let D : Finset ℕ := {5, 7, 11, 17, 43, 67, 83, 257, 331, 661}
  let Q := P \ D
  obtain ⟨u, hu, res, _, hbudget⟩ := OMA.UPNSeed.residual_mod_sixteen ha hbig hP h5 h3 E
  change u * (∏ p ∈ Q, (p + 1)) = 2 ^ (a - 18) * 3 ^ 5 * 5 * (∏ p ∈ Q, p) at res
  change (∑ p ∈ Q, (p + 1).factorization 3) = 5 at hbudget
  have hsub : Q ⊆ P := fun _ hp => (mem_sdiff.mp hp).1
  have hqodd (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 := hP p (hsub hp)
  have hqprime (p : ℕ) (hp : p ∈ Q) : p.Prime := (hqodd p hp).1
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have normE : (2 ^ 0 + 1) * u * (∏ p ∈ Q, (p + 1)) =
      2 ^ (0 + 1) * (2 ^ (a - 18) * 3 ^ 5 * 5) * (∏ p ∈ Q, p) := by
    linear_combination 2 * res
  have hkernel (c : ℕ) (hc : c.Prime) (hd : c ∣ 2 ^ (a - 18) * 3 ^ 5 * 5) :
      c ∈ ({2, 3, 5} : Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with h | h
    · rcases hc.dvd_mul.mp h with h2 | h3'
      · have e := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)
        simp [e]
      · have e := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3')
        simp [e]
    · have e := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 5)).mp h
      simp [e]
  obtain ⟨closed, _, _, _, _, _, _, _⟩ := facts hqodd hkernel normE
  by_contra hsmall
  have hmin (p : ℕ) (hp : p ∈ Q) : 19 ≤ p := by
    by_contra hlt
    have hdp := (mem_sdiff.mp hp).2
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hsub hp)
    have h := residual_primes_below_19 ⟨p, by omega⟩ (hqprime p hp) (hqodd p hp).2 hp3 hdp
    change p = 13 at h
    subst p
    have h7 : 7 ∈ Q := closed 7 (by decide) (by decide) (by decide) 13 hp (by decide)
    exact (mem_sdiff.mp h7).2 (by decide : 7 ∈ D)
  have hsmallQ : ¬ ((19 ∈ Q ∧ 23 ∈ Q) ∨ (19 ∈ Q ∧ 31 ∈ Q) ∨ (23 ∈ Q ∧ 31 ∈ Q)) := by
    rintro (⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩)
    · exact hsmall (Or.inl ⟨hsub a, hsub b⟩)
    · exact hsmall (Or.inr (Or.inl ⟨hsub a, hsub c⟩))
    · exact hsmall (Or.inr (Or.inr ⟨hsub b, hsub c⟩))
  have hbounded := weight_lt_of_at_most_one_small hqprime hmin hsmallQ
    (fun c hc hN => closed c hc (fun e => hN (by simp [e])) hN)
    (fun c hc hc2 hc3 p hp q hq => unique c hc hc2 (by simpa using hc3) p (hsub hp) q (hsub hq))
    hbudget.le
  have hneeded := weight_gt_of_balance hbig hqprime hu res
  exact (not_lt_of_ge hbounded.le) hneeded

set_option maxHeartbeats 700000 in
/-- In the target case, any unitary perfect number has at least two of 19, 23 and 31 as prime divisors. -/
theorem two_small_primes_dvd {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h11 : n.factorization 3 = 11) (h5 : 5 ∣ n) (hbig : 18 ≤ padicValNat 2 n)
    (ha : padicValNat 2 n % 16 = 8) :
    (19 ∣ n ∧ 23 ∣ n) ∨ (19 ∣ n ∧ 31 ∣ n) ∨ (23 ∣ n ∧ 31 ∣ n) := by
  have hn0 := hu.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hupper : ¬ 2 ≤ n.factorization p := fun he =>
      hp3 ((hunique p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hu h3mem (by decide) hs
  rw [h11, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h5mem : 5 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩, by decide⟩
  have h3P : 3 ∉ P := by simp [P]
  have h := residual_has_two_small_primes ha hbig hP h5mem h3P E
  have dvdn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  rcases h with ⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩
  · exact Or.inl ⟨dvdn _ a, dvdn _ b⟩
  · exact Or.inr (Or.inl ⟨dvdn _ a, dvdn _ c⟩)
  · exact Or.inr (Or.inr ⟨dvdn _ b, dvdn _ c⟩)

end OMA.UPNEvenWeight

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-- Both 19 and 23 divide n. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 16 = 8 → 257 ∣ n → 43 ∣ n → 11 ∣ n → 19 ∣ n → 23 ∣ n → padicValNat 2 n ≤ A

/-- Both 19 and 31 divide n, with 23 absent. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 16 = 8 → 257 ∣ n → 43 ∣ n → 11 ∣ n → 19 ∣ n → (¬ 23 ∣ n) → 31 ∣ n → padicValNat 2 n ≤ A

/-- Both 23 and 31 divide n, with 19 absent. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 16 = 8 → 257 ∣ n → 43 ∣ n → 11 ∣ n → (¬ 19 ∣ n) → 23 ∣ n → 31 ∣ n → padicValNat 2 n ≤ A

open OMA.UPNEvenWeight (two_small_primes_dvd)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hUnique h11 sieve1 sieve2 sieve3 h5 lower sieve4 ha h257 h43 h11dvd
  have hbig : 18 ≤ padicValNat 2 n := by
    have threshold : (18 : ℕ) ≤ 1000 ^ 6 := by decide
    exact threshold.trans lower.le
  have hpairs := two_small_primes_dvd hn hUnique h11 h5 hbig ha
  by_cases h19 : 19 ∣ n
  · by_cases h23 : 23 ∣ n
    · exact (hA n hn hUnique h11 sieve1 sieve2 sieve3 h5 lower sieve4 ha h257 h43 h11dvd h19 h23).trans
        (le_max_left A (max B C))
    · have h31 : 31 ∣ n := by tauto
      exact (hB n hn hUnique h11 sieve1 sieve2 sieve3 h5 lower sieve4 ha h257 h43 h11dvd h19 h23 h31).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))
  · have hboth : 23 ∣ n ∧ 31 ∣ n := by tauto
    exact (hC n hn hUnique h11 sieve1 sieve2 sieve3 h5 lower sieve4 ha h257 h43 h11dvd h19 hboth.1 hboth.2).trans
      ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1
