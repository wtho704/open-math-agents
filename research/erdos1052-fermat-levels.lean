import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3
import Mathlib.Tactic

/-! Repeated odd prime divisors forced by Fermat factors in Erdős 1052.

The Fermat factor data are from https://www.fermatsearch.org/factors/composite.php.
The certificates check the divisibilities, residues and coprimality in Lean. -/

namespace OMA.UPNFermat

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

/-- If 3 and 5 can occur only to the first power, 5 already supplies the factor of 3.
Any other odd prime congruent to 2 modulo 3 must be repeated. -/
theorem residue_two_repeated {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpn : p ∣ n) (hmod : p % 3 = 2) : p ∈ S := by
  have hn0 := hn.2.ne'
  have h5P : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩
  have hpP : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have simple (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hqS : q ∉ S) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn0 hqn
    have hge : ¬ 2 ≤ n.factorization q := fun h => hqS ((hS q).mpr
      ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h5e := simple 5 (by decide) (by decide) h5 (fun h => (by decide : ¬ 128 ≤ 5) (hsize 5 h))
  by_contra hpS
  have hpe := simple p hp hp2 hpn hpS
  let f (q : ℕ) := 1 + q ^ n.factorization q
  have hpair : ({5, p} : Finset ℕ) ⊆ n.primeFactors := by
    simp [Finset.insert_subset_iff, h5P, hpP]
  have hprod := Finset.prod_dvd_prod_of_subset _ _ f hpair
  rw [Finset.prod_pair hp5.symm] at hprod
  have hp3 : 3 ∣ f p := by
    dsimp [f]
    rw [hpe, pow_one]
    omega
  have h53 : 3 ∣ f 5 := by simp [f, h5e]
  have hsq : 3 * 3 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact (mul_dvd_mul h53 hp3).trans hprod
  have h3sq : 3 ^ 2 ∣ n := by
    exact (by decide : Nat.Coprime (3 * 3) 2).dvd_of_dvd_mul_left hsq
  have h3 := hsize 3 ((hS 3).mpr ⟨Nat.prime_three, by decide, h3sq⟩)
  omega

private theorem seed_dvd_perfect {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : p ∣ 2 ^ padicValNat 2 n + 1) : p ∣ n := by
  have hn0 := hn.2.ne'
  have h2e := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hs : p ∣ 1 + 2 ^ n.factorization 2 := by simpa [h2e, add_comm] using hpd
  have hd : p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact hs.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2)
  exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hd

private theorem prime_divisor_congr_two {b : ℕ} (hb : b % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ b ∧ p % 3 = 2 := by
  have hb0 : b ≠ 0 := by omega
  by_contra! hall
  have hres (p : ℕ) (hp : p ∈ b.primeFactors) : p % 3 = 1 := by
    have hp0 : p % 3 ≠ 0 := by
      intro e
      have hd := (Nat.dvd_iff_mod_eq_zero.mpr e).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hp2 := hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hcast : (b : ZMod 3) = 1 := by
    calc
      (b : ZMod 3) = ∏ p ∈ b.primeFactors, (p : ZMod 3) ^ b.factorization p := by
        have h := congrArg (fun d : ℕ => (d : ZMod 3)) (Nat.prod_primeFactors_pow_factorization hb0)
        push_cast at h
        exact h
      _ = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have h : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 3).mpr (hres p hp)
        rw [h, one_pow]
  have h := (ZMod.natCast_eq_natCast_iff' b 1 3).mp hcast
  omega

private theorem odd_part_at_level {a k : ℕ} (ha : 0 < a) (hval : padicValNat 2 a = k) :
    ∃ m : ℕ, Odd m ∧ a = 2 ^ k * m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, he⟩ := (padicValNat_dvd_iff_le (p := 2) (n := k) ha.ne').mpr hval.ge
  have hodd : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    have h2 : 2 ∣ m := even_iff_two_dvd.mp hev
    have hpow : 2 ^ (k + 1) ∣ a := by
      rw [he, pow_succ]
      exact Nat.mul_dvd_mul_left _ h2
    have h := (padicValNat_dvd_iff_le ha.ne').mp hpow
    omega
  exact ⟨m, hodd, he⟩

/-- The Fermat number at the dyadic level of a divides the 2-component. -/
private theorem fermat_dvd_at_level {a k : ℕ} (ha : 0 < a) (hv : padicValNat 2 a = k) :
    2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm, rfl⟩ := odd_part_at_level ha hv
  rw [pow_mul]
  simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1 hm

private def fermatTwelve : ℕ := 2 ^ 4096 + 1

private def knownFactors : List ℕ :=
  [26017793, 63766529, 190274191361, 1256132134125569,
    568630647535356955169033410940867804839360742060818433]

/-- The last block is the remaining cofactor after removing the six known factors.
A block need not be prime to supply a prime congruent to 2 modulo 3. -/
private def largeBlocks (i : Fin 6) : ℕ :=
  (knownFactors ++ [fermatTwelve / (114689 * knownFactors.prod)])[i.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem block_certificates :
    (∀ i : Fin 6, largeBlocks i % 3 = 2 ∧ largeBlocks i ∣ fermatTwelve ∧
      (largeBlocks i).Coprime 114689) ∧
    (∀ i j : Fin 6, i ≠ j → (largeBlocks i).Coprime (largeBlocks j)) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem only_small_residue_two_factor : ∀ i : Fin 21,
    49152 * i.val + 16385 ∣ fermatTwelve → 49152 * i.val + 16385 = 114689 := by
  decide +kernel

private theorem residue_two_factor_large {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : q % 3 = 2) (hd : q ∣ fermatTwelve) (hne : q ≠ 114689) : 1000000 ≤ q := by
  by_contra! hsmall
  have hseed : q ∣ 2 ^ (2 ^ 12 * 1) + 1 := by
    rw [show (2 : ℕ) ^ 12 * 1 = 4096 by decide]
    exact hd
  have hdiv : 16384 ∣ q - 1 := seed_prime_dvd_sub_one hq hq2 (by decide : 2 ≤ 12) hseed
  obtain ⟨k, hk⟩ := hdiv
  have hpos := hq.two_le
  have he : q = 49152 * (k / 3) + 16385 := by omega
  have hlt : k / 3 < 21 := by omega
  exact hne (he.trans (only_small_residue_two_factor ⟨k / 3, hlt⟩ (he ▸ hd)))

private theorem repeated_primes_from_blocks {n F count cutoff : ℕ} {S : Finset ℕ}
    {blocks : Fin count → ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (ha : 0 < padicValNat 2 n)
    (hF : F ∣ 2 ^ padicValNat 2 n + 1) (notTwo : ¬ 2 ∣ F) (notFive : ¬ 5 ∣ F)
    (cert : ∀ i, blocks i % 3 = 2 ∧ blocks i ∣ F)
    (disjoint : ∀ i j, i ≠ j → (blocks i).Coprime (blocks j))
    (large : ∀ i q, q.Prime → q ≠ 2 → q % 3 = 2 → q ∣ blocks i → cutoff ≤ q) :
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card = count ∧ ∀ q ∈ T, cutoff ≤ q ∧ q % 3 = 2 ∧ q ∣ F := by
  classical
  have heach (i : Fin count) : ∃ q ∈ S, q.Prime ∧ q ∣ blocks i ∧ q % 3 = 2 ∧ cutoff ≤ q := by
    obtain ⟨q, hqp, hqb, hqm⟩ := prime_divisor_congr_two (cert i).1
    have hqF := hqb.trans (cert i).2
    have hq2 : q ≠ 2 := fun e => notTwo (e ▸ hqF)
    have hq5 : q ≠ 5 := fun e => notFive (e ▸ hqF)
    have hqn := seed_dvd_perfect hn ha hqp hq2 (hqF.trans hF)
    exact ⟨q, residue_two_repeated hn hS hsize h5 hqp hq2 hq5 hqn hqm,
      hqp, hqb, hqm, large i q hqp hq2 hqm hqb⟩
  choose q hq using heach
  have hinj : Function.Injective q := by
    intro i j e
    by_contra hij
    have hg : q i ∣ (blocks i).gcd (blocks j) :=
      Nat.dvd_gcd (hq i).2.2.1 (e.symm ▸ (hq j).2.2.1)
    have eq : (blocks i).gcd (blocks j) = 1 := disjoint i j hij
    exact (hq i).2.1.not_dvd_one (eq ▸ hg)
  let T : Finset ℕ := (Finset.univ : Finset (Fin count)).image q
  have hcard : T.card = count := by simp [T, Finset.card_image_of_injective _ hinj]
  refine ⟨T, ?_, hcard, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact (hq i).1
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hq i).2.2.2.2, (hq i).2.2.2.1, (hq i).2.2.1.trans (cert i).2⟩

/-- A fixed small member and six distinct large members of S come from F12. -/
theorem seven_repeated_seeds {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (ha : 0 < padicValNat 2 n)
    (h12 : padicValNat 2 (padicValNat 2 n) = 12) :
    114689 ∈ S ∧ ∃ T : Finset ℕ, T ⊆ S ∧ T.card = 6 ∧
      ∀ q ∈ T, 1000000 ≤ q ∧ q % 3 = 2 ∧ q ∣ (2 ^ 4096 + 1) := by
  have hF : fermatTwelve ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [fermatTwelve, show (2 : ℕ) ^ 12 = 4096 by decide] using fermat_dvd_at_level ha h12
  have h114d : 114689 ∣ fermatTwelve := by decide +kernel
  have h114p : Nat.Prime 114689 := by norm_num
  refine ⟨residue_two_repeated hn hS hsize h5 h114p (by decide) (by decide)
    (seed_dvd_perfect hn ha h114p (by decide) (h114d.trans hF)) (by decide), ?_⟩
  apply repeated_primes_from_blocks (blocks := largeBlocks) hn hS hsize h5 ha hF
    (by decide +kernel) (by decide +kernel)
    (fun i => ⟨(block_certificates.1 i).1, (block_certificates.1 i).2.1⟩) block_certificates.2
  intro i q hqp hq2 hqm hqb
  obtain ⟨_, hd, cop⟩ := block_certificates.1 i
  have hqNe : q ≠ 114689 := by
    intro e
    have h : q ∣ 114689 := by rw [e]
    have hg : q ∣ (largeBlocks i).gcd 114689 := Nat.dvd_gcd hqb h
    have eq : (largeBlocks i).gcd 114689 = 1 := cop
    exact hqp.not_dvd_one (eq ▸ hg)
  exact residue_two_factor_large hqp hq2 hqm (hqb.trans hd) hqNe

private theorem factor_weight_bound (T : Finset ℕ) {b k : ℕ}
    (hb : 0 < b) (hT : ∀ q ∈ T, b ≤ q) (hc : T.card ≤ k) :
    (∏ q ∈ T, (1 + 5 / (q : ℚ))) ≤ (1 + 5 / (b : ℚ)) ^ k := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hp := Finset.prod_le_prod (fun (q : ℕ) (_ : q ∈ T) => (by positivity : (0 : ℚ) ≤ 1 + 5 / (q : ℚ)))
    (fun (q : ℕ) (hq : q ∈ T) => by
      have h : (b : ℚ) ≤ q := by exact_mod_cast hT q hq
      exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) hbq h) 1)
  rw [Finset.prod_const] at hp
  have hw : 1 ≤ 1 + 5 / (b : ℚ) := by
    have h : (0 : ℚ) ≤ 5 / (b : ℚ) := by positivity
    linarith
  exact hp.trans (pow_le_pow_right₀ hw hc)

/-- Thickness needs another small repeated prime beyond the seven seed primes. -/
private theorem another_small_factor {S T : Finset ℕ} (hT : T ⊆ S) (hc : T.card = 6)
    (hs : S.card ≤ 20) (h114 : 114689 ∈ S) (hbig : ∀ q ∈ T, 1000000 ≤ q)
    (hthick : (2501 / 2500 : ℚ) < ∏ q ∈ S, (1 + 5 / (q : ℚ))) :
    ∃ q ∈ S, q ≠ 114689 ∧ q < 200000 := by
  let B := insert 114689 T
  have hnot : 114689 ∉ T := by
    intro h
    have := hbig 114689 h
    omega
  have hB : B ⊆ S := Finset.insert_subset_iff.mpr ⟨h114, hT⟩
  have hbCard : B.card = 7 := by simp [B, Finset.card_insert_of_notMem hnot, hc]
  let R := S \ B
  have hrCard : R.card ≤ 13 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hB, hbCard]
    omega
  by_contra hnone
  have hrBig (q : ℕ) (hq : q ∈ R) : 200000 ≤ q := by
    obtain ⟨hqs, hqn⟩ := Finset.mem_sdiff.mp hq
    by_contra! hsmall
    apply hnone
    exact ⟨q, hqs, fun e => hqn (by simp [B, e]), hsmall⟩
  have hTprod := factor_weight_bound T (by decide : 0 < 1000000) hbig hc.le
  have hRprod := factor_weight_bound R (by decide : 0 < 200000) hrBig hrCard
  have hBprod : (∏ q ∈ B, (1 + 5 / (q : ℚ))) ≤
      (1 + 5 / (114689 : ℚ)) * (1 + 5 / (1000000 : ℚ)) ^ 6 := by
    rw [show B = insert 114689 T from rfl, Finset.prod_insert hnot]
    simpa only [Nat.cast_ofNat] using (mul_le_mul_of_nonneg_left hTprod
      (by positivity : (0 : ℚ) ≤ 1 + 5 / ((114689 : ℕ) : ℚ)))
  have hbNonneg : 0 ≤ ∏ q ∈ B, (1 + 5 / (q : ℚ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hSplit := Finset.prod_sdiff (f := fun q : ℕ => 1 + 5 / (q : ℚ)) hB
  change (∏ q ∈ R, (1 + 5 / (q : ℚ))) * (∏ q ∈ B, (1 + 5 / (q : ℚ))) =
    ∏ q ∈ S, (1 + 5 / (q : ℚ)) at hSplit
  have upper : (∏ q ∈ S, (1 + 5 / (q : ℚ))) < 2501 / 2500 := by
    rw [← hSplit]
    calc
      _ ≤ (1 + 5 / (200000 : ℚ)) ^ 13 * ((1 + 5 / (114689 : ℚ)) * (1 + 5 / (1000000 : ℚ)) ^ 6) :=
        mul_le_mul hRprod hBprod hbNonneg (by positivity)
      _ < _ := by norm_num
  exact (not_lt_of_ge upper.le) hthick

private theorem neg_one_of_seed {a p : ℕ} (hd : p ∣ 2 ^ a + 1) : (2 : ZMod p) ^ a = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

set_option maxHeartbeats 800000 in
private theorem small_seed_candidates {i : ℕ} (hi : i < 16) (hp : (16384 * i + 1).Prime) :
    16384 * i + 1 = 65537 ∨ 16384 * i + 1 = 114689 ∨
      16384 * i + 1 = 147457 ∨ 16384 * i + 1 = 163841 := by
  interval_cases i <;> (norm_num at hp <;> norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The only prime below 250050 that can divide the seed at level twelve is 114689. -/
theorem only_small_seed {a q : ℕ} (ha : 0 < a) (hv : padicValNat 2 a = 12)
    (hq : q.Prime) (hq2 : q ≠ 2) (hsmall : q < 250050) (hd : q ∣ 2 ^ a + 1) : q = 114689 := by
  obtain ⟨m, hm, hmod⟩ := odd_part_at_level ha hv
  have hdLevel : q ∣ 2 ^ (2 ^ 12 * m) + 1 := hmod ▸ hd
  have hdNum : q ∣ 2 ^ (4096 * m) + 1 := by
    simpa only [show (2 : ℕ) ^ 12 = 4096 by decide] using hdLevel
  have hdiv : 16384 ∣ q - 1 := seed_prime_dvd_sub_one (t := 12) hq hq2 (by decide) hdLevel
  obtain ⟨k, hk⟩ := hdiv
  have hqpos := hq.two_le
  have he : q = 16384 * k + 1 := by omega
  have hk' : k < 16 := by omega
  have cases := small_seed_candidates hk' (he ▸ hq)
  change 16384 * k + 1 = 65537 ∨ 16384 * k + 1 = 114689 ∨
    16384 * k + 1 = 147457 ∨ 16384 * k + 1 = 163841 at cases
  rw [← he] at cases
  rcases cases with rfl | h | rfl | rfl
  · have base : (2 : ZMod 65537) ^ 4096 = 1 := by decide +kernel
    have h := neg_one_of_seed hdNum
    rw [pow_mul, base, one_pow] at h
    exact ((by decide : (1 : ZMod 65537) ≠ -1) h).elim
  · exact h
  · have base : ((2 : ZMod 147457) ^ 4096) ^ 9 = 1 := by decide +kernel
    have h := neg_one_of_seed hdNum
    rw [pow_mul] at h
    have eq := pow_right_comm ((2 : ZMod 147457) ^ 4096) m 9
    rw [h, base, one_pow] at eq
    exact ((by decide : (-1 : ZMod 147457) ^ 9 ≠ 1) eq).elim
  · have base : ((2 : ZMod 163841) ^ 4096) ^ 10 = -1 := by decide +kernel
    have h := neg_one_of_seed hdNum
    rw [pow_mul] at h
    have eq := pow_right_comm ((2 : ZMod 163841) ^ 4096) m 10
    rw [h, base, hm.neg_one_pow] at eq
    exact ((by decide : (-1 : ZMod 163841) ^ 10 ≠ -1) eq).elim

/-- At level twelve a thick repeated-prime set has at least eight members.
One small member is 114689 and another small member cannot divide the seed. -/
theorem level_twelve_has_eight {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q)
    (hupper : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - S.card))) ≤ 2101 / 2097)
    (hthick : (2501 / 2500 : ℚ) < ∏ q ∈ S, (1 + 5 / (q : ℚ)))
    (h5 : 5 ∣ n) (ha : 0 < padicValNat 2 n) (hv : padicValNat 2 (padicValNat 2 n) = 12) :
    8 ≤ S.card ∧ 114689 ∈ S ∧ ∃ q ∈ S, q < 200000 ∧ ¬ q ∣ 2 ^ padicValNat 2 n + 1 := by
  have hcard := (Erdos1052Kernel.finite_kernel_range S (fun q hq => (hsize q hq).2) hupper hthick).1
  obtain ⟨h114, T, hT, hc, hbig⟩ := seven_repeated_seeds hn hS (fun q hq => (hsize q hq).1) h5 ha hv
  obtain ⟨q, hq, hne, hsmall⟩ := another_small_factor hT hc hcard h114 (fun p hp => (hbig p hp).1) hthick
  have nodiv : ¬ q ∣ 2 ^ padicValNat 2 n + 1 := fun h =>
    hne (only_small_seed ha hv ((hS q).mp hq).1 ((hS q).mp hq).2.1 (by omega) h)
  refine ⟨?_, h114, q, hq, hsmall, nodiv⟩
  have hnp : 114689 ∉ T := by intro h; have := (hbig _ h).1; omega
  have hnq : q ∉ insert 114689 T := by
    rw [Finset.mem_insert]
    intro h
    rcases h with h | h
    · exact hne h
    · have := (hbig _ h).1
      omega
  have sub : insert q (insert 114689 T) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hq, Finset.insert_subset_iff.mpr ⟨h114, hT⟩⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hnq, Finset.card_insert_of_notMem hnp, hc] at h
  exact h

private def oddLevelBlocks (k : ℕ) (i : Fin 3) : ℕ :=
  (if k = 9 then
    [2424833, 7455602825647884208337395736200454918783366342657,
      (2 ^ 512 + 1) / (2424833 * 7455602825647884208337395736200454918783366342657)]
  else if k = 11 then
    [974849, 3560841906445833920513,
      (2 ^ 2048 + 1) / (319489 * 974849 * 167988556341760475137 * 3560841906445833920513)]
  else
    [2710954639361, 2663848877152141313, 319546020820551643220672513])[i.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem odd_level_certificates {k : ℕ} (hk : k = 9 ∨ k = 11 ∨ k = 13) :
    (∀ i : Fin 3, oddLevelBlocks k i % 3 = 2 ∧ oddLevelBlocks k i ∣ 2 ^ (2 ^ k) + 1) ∧
    (∀ i j : Fin 3, i ≠ j → (oddLevelBlocks k i).Coprime (oddLevelBlocks k j)) ∧
    (¬ 2 ∣ 2 ^ (2 ^ k) + 1) ∧ (¬ 5 ∣ 2 ^ (2 ^ k) + 1) := by
  rcases hk with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem nine_small_factors : ∀ i : Fin 41, ¬ (6144 * i.val + 4097) ∣ 2 ^ 512 + 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem eleven_small_factors : ∀ i : Fin 10, ¬ (24576 * i.val + 16385) ∣ 2 ^ 2048 + 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem thirteen_small_factors : ∀ i : Fin 2, ¬ (98304 * i.val + 65537) ∣ 2 ^ 8192 + 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem odd_level_factor_large {k q : ℕ} (hk : k = 9 ∨ k = 11 ∨ k = 13)
    (hq : q.Prime) (hq2 : q ≠ 2) (hm : q % 3 = 2) (hd : q ∣ 2 ^ (2 ^ k) + 1) : 250050 ≤ q := by
  by_contra! hsmall
  have hlevel : 2 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
  have hdiv : 2 ^ (k + 2) ∣ q - 1 := seed_prime_dvd_sub_one (u := 1) hq hq2 hlevel
    (by simpa only [mul_one] using hd)
  have hpos := hq.two_le
  obtain ⟨j, hj⟩ := hdiv
  rcases hk with rfl | rfl | rfl
  · change q - 1 = 2048 * j at hj
    have he : q = 6144 * (j / 3) + 4097 := by omega
    have hi : j / 3 < 41 := by omega
    have hseed : q ∣ 2 ^ 512 + 1 := by simpa only [show (2 : ℕ) ^ 9 = 512 by decide] using hd
    have hnot := nine_small_factors ⟨j / 3, hi⟩
    change ¬ (6144 * (j / 3) + 4097) ∣ 2 ^ 512 + 1 at hnot
    rw [← he] at hnot
    exact hnot hseed
  · change q - 1 = 8192 * j at hj
    have he : q = 24576 * (j / 3) + 16385 := by omega
    have hi : j / 3 < 10 := by omega
    have hseed : q ∣ 2 ^ 2048 + 1 := by simpa only [show (2 : ℕ) ^ 11 = 2048 by decide] using hd
    have hnot := eleven_small_factors ⟨j / 3, hi⟩
    change ¬ (24576 * (j / 3) + 16385) ∣ 2 ^ 2048 + 1 at hnot
    rw [← he] at hnot
    exact hnot hseed
  · change q - 1 = 32768 * j at hj
    have he : q = 98304 * (j / 3) + 65537 := by omega
    have hi : j / 3 < 2 := by omega
    have hseed : q ∣ 2 ^ 8192 + 1 := by simpa only [show (2 : ℕ) ^ 13 = 8192 by decide] using hd
    have hnot := thirteen_small_factors ⟨j / 3, hi⟩
    change ¬ (98304 * (j / 3) + 65537) ∣ 2 ^ 8192 + 1 at hnot
    rw [← he] at hnot
    exact hnot hseed

/-- At levels 9, 11 and 13 three coprime Fermat blocks require three large
repeated primes, and the thickness condition requires a fourth. -/
theorem odd_levels_have_four {n k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q)
    (hupper : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - S.card))) ≤ 2101 / 2097)
    (hthick : (2501 / 2500 : ℚ) < ∏ q ∈ S, (1 + 5 / (q : ℚ)))
    (h5 : 5 ∣ n) (ha : 0 < padicValNat 2 n) (hv : padicValNat 2 (padicValNat 2 n) = k)
    (hk : k = 9 ∨ k = 11 ∨ k = 13) : 4 ≤ S.card := by
  obtain ⟨hvalid, hdisjoint, hnotTwo, hnotFive⟩ := odd_level_certificates hk
  have hF := fermat_dvd_at_level ha hv
  have hSmall := (Erdos1052Kernel.finite_kernel_range S (fun q hq => (hsize q hq).2) hupper hthick).2
  obtain ⟨q, hqS, hqSmall⟩ := hSmall
  obtain ⟨T, hT, hc, hbig⟩ := repeated_primes_from_blocks (blocks := oddLevelBlocks k)
    (cutoff := 250050) hn hS (fun q hq => (hsize q hq).1) h5 ha hF hnotTwo hnotFive hvalid hdisjoint
    (fun i p hp hp2 hm hd => odd_level_factor_large hk hp hp2 hm (hd.trans (hvalid i).2))
  have hqNot : q ∉ T := fun h => (not_le_of_gt hqSmall) (hbig q h).1
  have hsub : insert q T ⊆ S := Finset.insert_subset_iff.mpr ⟨hqS, hT⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hqNot, hc] at hle
  exact hle

end OMA.UPNFermat

