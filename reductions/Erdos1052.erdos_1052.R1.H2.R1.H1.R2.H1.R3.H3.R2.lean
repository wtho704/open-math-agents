import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# External factors in the unitary-divisor equation

For a group of odd prime-power components, separate its internal numerator
from the numerator contributed by the other components. The odd part of the
internal numerator is too small to supply the entire group. When the primes
in the group are repeated, a uniform product estimate quantifies the deficit.
-/

namespace OMA.Erdos1052OutsideFactors

open OMA.R_Erdos1052_erdos_1052_R1
  (card_odd_primeFactors_le prod_eq_two_mul prod_primeFactors_pow_self)

private theorem component_even {n p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ n.factorization p := by
  obtain ⟨a, ha⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
    (n := n.factorization p)
  exact ⟨a + 1, by omega⟩

private theorem factor_power_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < p ^ n.factorization p :=
  pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra h2
  have h2mem : 2 ∉ n.primeFactors := fun h => h2 (Nat.dvd_of_mem_primeFactors h)
  have hval : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2
  have hcard : n.primeFactors.card ≤ 1 := by
    have hc := card_odd_primeFactors_le hn
    rw [Finset.filter_ne', Finset.erase_eq_of_notMem h2mem, ← Nat.factorization_def n Nat.prime_two,
      hval] at hc
    exact hc
  have hd := prod_primeFactors_pow_self hn.2.ne'
  have hu := prod_eq_two_mul hn
  by_cases hzero : n.primeFactors.card = 0
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty] at hu
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hmem : p ∈ n.primeFactors := by simp [hp]
    have hlarge := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hmem)
    have hp2 := (Nat.prime_of_mem_primeFactors hmem).two_le
    rw [hp, Finset.prod_singleton] at hd hu
    omega

/-- If the internal numerator contains `2^b`, the complementary numerator
supplies enough of the group's odd denominator to satisfy this inequality. -/
theorem outside_factor_bound_of_pow_dvd {n : ℕ} {S : Finset ℕ} {b : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : S ⊆ n.primeFactors) (h2 : 2 ∉ S)
    (hpow : 2 ^ b ∣ ∏ p ∈ S, (1 + p ^ n.factorization p)) :
    let d := ∏ p ∈ S, p ^ n.factorization p
    let u := ∏ p ∈ S, (1 + p ^ n.factorization p)
    let w := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
    2 ^ b * d ≤ u * Nat.gcd d w := by
  let f := fun p : ℕ => p ^ n.factorization p
  let d := ∏ p ∈ S, f p
  let u := ∏ p ∈ S, (1 + f p)
  let w := ∏ p ∈ n.primeFactors \ S, (1 + f p)
  change 2 ^ b * d ≤ u * Nat.gcd d w
  have hd : d ∣ n := by
    have h := Finset.prod_dvd_prod_of_subset S n.primeFactors f hS
    rwa [prod_primeFactors_pow_self hn.2.ne'] at h
  have hsplit : u * w = 2 * n := by
    calc
      u * w = w * u := mul_comm _ _
      _ = ∏ p ∈ n.primeFactors, (1 + f p) := Finset.prod_sdiff hS
      _ = 2 * n := prod_eq_two_mul hn
  have hd₂ : d ∣ u * w := hsplit ▸ hd.trans (dvd_mul_left n 2)
  have hgcd : d ∣ Nat.gcd (u * d) (u * w) := Nat.dvd_gcd (dvd_mul_left d u) hd₂
  rw [Nat.gcd_mul_left] at hgcd
  have hcop : Nat.Coprime d 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (hS hp)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hodd := hprime.odd_of_ne_two hp2
    exact (Nat.coprime_two_right.mpr hodd).pow_left _
  have hu_pos : 0 < u := Finset.prod_pos fun _ _ => by omega
  have hd_pos : 0 < d := Finset.prod_pos fun _ hp => factor_power_pos (hS hp)
  obtain ⟨u', hu⟩ : 2 ^ b ∣ u := hpow
  have hu'_pos : 0 < u' := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hu, hz] at hu_pos
  have hquot : d ∣ u' * Nat.gcd d w := (hcop.pow_right b).dvd_of_dvd_mul_left
    (by simpa only [hu, mul_assoc] using hgcd)
  have hgcd_pos : 0 < Nat.gcd d w := Nat.gcd_pos_of_pos_left _ hd_pos
  calc
    2 ^ b * d ≤ 2 ^ b * (u' * Nat.gcd d w) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hu'_pos hgcd_pos) hquot)
    _ = u * Nat.gcd d w := by rw [hu, mul_assoc]

theorem outside_factor_bound {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : S ⊆ n.primeFactors) (h2 : 2 ∉ S) :
    let d := ∏ p ∈ S, p ^ n.factorization p
    let u := ∏ p ∈ S, (1 + p ^ n.factorization p)
    let w := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
    2 ^ S.card * d ≤ u * Nat.gcd d w := by
  apply outside_factor_bound_of_pow_dvd hn hS h2
  simpa only [Finset.prod_const] using Finset.prod_dvd_prod_of_dvd (s := S)
    (fun _ => 2) (fun p => 1 + p ^ n.factorization p)
    (fun p hp => component_even (hS hp) (fun e => h2 (e ▸ hp)))

private theorem telescoping_product (b m : ℕ) (hb : 0 < b) :
    (∏ j ∈ Finset.Ico b (b + m),
      (((j : ℚ) + 1) * (3 * (j : ℚ) + 1)) / ((j : ℚ) * (3 * (j : ℚ) + 4))) =
      ((b : ℚ) + m) * (3 * (b : ℚ) + 1) / ((b : ℚ) * (3 * ((b : ℚ) + m) + 1)) := by
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  induction m with
  | zero =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, add_zero]
    rw [div_self (by positivity)]
  | succ m ih =>
    rw [show b + m.succ = b + m + 1 by omega, Finset.prod_Ico_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

private theorem repeated_ratios_lt {n b : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hS : S ⊆ n.primeFactors) (hb : 0 < b) (hmin : ∀ p ∈ S, 2 * b + 1 ≤ p)
    (hrep : ∀ p ∈ S, 2 ≤ n.factorization p) :
    (∏ p ∈ S, (1 + (↑(p ^ n.factorization p : ℕ) : ℚ)) / (↑(p ^ n.factorization p : ℕ) : ℚ)) <
      (3 * (b : ℚ) + 1) / (3 * (b : ℚ)) := by
  let F := fun j : ℕ =>
    (((j : ℚ) + 1) * (3 * (j : ℚ) + 1)) / ((j : ℚ) * (3 * (j : ℚ) + 4))
  let J := S.image (fun p => p / 2)
  have hodd (p : ℕ) (hp : p ∈ S) : 2 * (p / 2) + 1 = p := by
    have hprime := Nat.prime_of_mem_primeFactors (hS hp)
    have hge := hmin p hp
    obtain ⟨a, ha⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hJsub : J ⊆ Finset.Ico b (b + n + 1) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hm := hmin p hp
    have hpn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors (hS hp))
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hF (j : ℕ) (hj : b ≤ j) : 1 ≤ F j := by
    have hjq : 0 < (j : ℚ) := by exact_mod_cast lt_of_lt_of_le hb hj
    have hden : 0 < (j : ℚ) * (3 * (j : ℚ) + 4) := by positivity
    apply (le_div_iff₀ hden).mpr
    nlinarith
  calc
    _ ≤ ∏ p ∈ S, F (p / 2) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors (hS hp)
      have hpower : (p : ℚ) ^ 2 ≤ (↑(p ^ n.factorization p : ℕ) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right hprime.pos (hrep p hp)
      have hj : 0 < p / 2 := by have := hmin p hp; omega
      have hjq : 0 < ((p / 2 : ℕ) : ℚ) := by exact_mod_cast hj
      have heq : 2 * ((p / 2 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hodd p hp
      have hnum : 0 < (↑(p ^ n.factorization p : ℕ) : ℚ) := by
        exact_mod_cast factor_power_pos (hS hp)
      have hden : 0 < ((p / 2 : ℕ) : ℚ) * (3 * ((p / 2 : ℕ) : ℚ) + 4) := by positivity
      rw [← heq] at hpower
      apply (div_le_div_iff₀ hnum hden).mpr
      nlinarith [sq_nonneg (((p / 2 : ℕ) : ℚ))]
    _ = ∏ j ∈ J, F j := by
      symm
      apply Finset.prod_image
      intro p hp q hq heq
      change p / 2 = q / 2 at heq
      have h1 := hodd p hp
      have h2 := hodd q hq
      omega
    _ ≤ ∏ j ∈ Finset.Ico b (b + n + 1), F j :=
      Finset.prod_le_prod_of_subset_of_one_le hJsub
        (fun j hj => zero_le_one.trans (hF j (Finset.mem_Ico.mp (hJsub hj)).1))
        (fun j hj _ => hF j (Finset.mem_Ico.mp hj).1)
    _ < (3 * (b : ℚ) + 1) / (3 * (b : ℚ)) := by
      change (∏ j ∈ Finset.Ico b (b + n + 1),
        (((j : ℚ) + 1) * (3 * (j : ℚ) + 1)) / ((j : ℚ) * (3 * (j : ℚ) + 4))) < _
      rw [show b + n + 1 = b + (n + 1) by omega]
      rw [telescoping_product]
      · have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      · exact hb

private theorem natural_cross_mul {u d a b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (h : (u : ℚ) / (d : ℚ) < (a : ℚ) / (b : ℚ)) : b * u ≤ a * d := by
  have hcast := ((div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hb)).mp h).le
  have hrewritten : (b : ℚ) * u ≤ (a : ℚ) * d := by simpa only [mul_comm (b : ℚ)] using hcast
  exact_mod_cast hrewritten

/-- A group of repeated odd primes receives an outside divisor of size at
least `(3/4) * 2^|S|`, counting only its own prime factors in that divisor. -/
theorem repeated_primes_outside_factor_bound {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : S ⊆ n.primeFactors) (h2 : 2 ∉ S)
    (hrep : ∀ p ∈ S, p ^ 2 ∣ n) :
    let d := ∏ p ∈ S, p ^ n.factorization p
    let w := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
    3 * 2 ^ S.card ≤ 4 * Nat.gcd d w := by
  let d := ∏ p ∈ S, p ^ n.factorization p
  let u := ∏ p ∈ S, (1 + p ^ n.factorization p)
  let w := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
  change 3 * 2 ^ S.card ≤ 4 * Nat.gcd d w
  have hd_pos : 0 < d := Finset.prod_pos fun _ hp => factor_power_pos (hS hp)
  have hrat : (u : ℚ) / (d : ℚ) < 4 / 3 := by
    dsimp only [u, d]
    push_cast
    rw [← Finset.prod_div_distrib]
    have hp (p : ℕ) (hm : p ∈ S) := Nat.prime_of_mem_primeFactors (hS hm)
    have hmin (p : ℕ) (hm : p ∈ S) : 2 * 1 + 1 ≤ p := by
      have hne : p ≠ 2 := fun he => h2 (he ▸ hm)
      have := (hp p hm).two_le
      omega
    have hRepeats (p : ℕ) (hm : p ∈ S) : 2 ≤ n.factorization p :=
      ((hp p hm).pow_dvd_iff_le_factorization hn.2.ne').mp (hrep p hm)
    simpa only [Nat.cast_pow, Nat.cast_one, mul_one, show (3 : ℚ) + 1 = 4 by norm_num] using
      repeated_ratios_lt hn.2 hS (b := 1) (by decide) hmin hRepeats
  have hle : 3 * u ≤ 4 * d := natural_cross_mul hd_pos (b := 3) (a := 4) (by decide) hrat
  have hcut : 2 ^ S.card * d ≤ u * Nat.gcd d w := outside_factor_bound hn hS h2
  apply (Nat.mul_le_mul_right_iff hd_pos).mp
  calc
    (3 * 2 ^ S.card) * d = 3 * (2 ^ S.card * d) := by ring
    _ ≤ 3 * (u * Nat.gcd d w) := Nat.mul_le_mul_left _ hcut
    _ = (3 * u) * Nat.gcd d w := by ring
    _ ≤ (4 * d) * Nat.gcd d w := Nat.mul_le_mul_right _ hle
    _ = (4 * Nat.gcd d w) * d := by ring

/-- The unitary-divisor factor digraph is rooted at 2. Each step goes
from a prime-power component to a prime factor of one plus that component. -/
theorem prime_reachable_from_two {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) :
    Relation.ReflTransGen (fun q r : ℕ => q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧
      r ∣ 1 + q ^ n.factorization q) 2 p := by
  classical
  let R := fun q r : ℕ => q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧
    r ∣ 1 + q ^ n.factorization q
  by_contra hreach
  change ¬ Relation.ReflTransGen R 2 p at hreach
  let S := n.primeFactors.filter (fun r => ¬ Relation.ReflTransGen R 2 r)
  let d := ∏ q ∈ S, q ^ n.factorization q
  let u := ∏ q ∈ S, (1 + q ^ n.factorization q)
  let w := ∏ q ∈ n.primeFactors \ S, (1 + q ^ n.factorization q)
  have hS : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have h2 : 2 ∉ S := fun h => (Finset.mem_filter.mp h).2 Relation.ReflTransGen.refl
  have hnonempty : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hreach⟩⟩
  have hcop : Nat.Coprime d w := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors (hS hr)
    apply Nat.Coprime.pow_left
    refine hrp.coprime_iff_not_dvd.mpr fun hdiv => ?_
    obtain ⟨q, hq, hqr⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hdiv
    obtain ⟨hqn, hqS⟩ := Finset.mem_sdiff.mp hq
    have hReachesQ : Relation.ReflTransGen R 2 q := by
      by_contra h
      exact hqS (Finset.mem_filter.mpr ⟨hqn, h⟩)
    exact (Finset.mem_filter.mp hr).2 (hReachesQ.tail ⟨hqn, hS hr, hqr⟩)
  have hcut : 2 ^ S.card * d ≤ u * Nat.gcd d w := outside_factor_bound hn hS h2
  rw [hcop.gcd_eq_one, mul_one] at hcut
  have hlt : u < 2 ^ S.card * d := by
    calc
      _ < ∏ q ∈ S, (2 * q ^ n.factorization q) := by
        apply Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity) _ hnonempty
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors (hS hq)
        have he : 1 ≤ n.factorization q :=
          (hqp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors (hS hq))
        have hp_le := Nat.pow_le_pow_right hqp.pos he
        rw [pow_one] at hp_le
        have := hqp.two_le
        omega
      _ = 2 ^ S.card * d := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact (not_lt_of_ge hcut) hlt

private theorem component_ratio_pos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
  have hq : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  positivity

private theorem product_ratio_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) = 2 := by
  have hu : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hd : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  push_cast at hu hd
  rw [Finset.prod_div_distrib, hu, hd, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr hn.2.ne'), mul_one]

private theorem prime_ge_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) : 5 ≤ p := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have := hp.two_le
  omega

/-- Divisibility by 4 forces at least two odd primes of exponent one. -/
theorem two_simple_primes_of_four_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : 4 ∣ n) :
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card := by
  let O := n.primeFactors.erase 2
  let S := O.filter (fun p => n.factorization p = 1)
  let R := O \ S
  let F := fun p : ℕ => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hrepresentation : S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p
    simp only [S, O, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hR (p : ℕ) (hp : p ∈ R) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
    obtain ⟨hpO, hpS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hpO
    have hpr := Nat.prime_of_mem_primeFactors hpN
    have he := (hpr.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hpN)
    have hne : n.factorization p ≠ 1 := fun e => hpS (Finset.mem_filter.mpr ⟨hpO, e⟩)
    exact ⟨hpN, hp2, by omega⟩
  have hR_pos : 0 ≤ ∏ p ∈ R, F p :=
    Finset.prod_nonneg fun p hp => (component_ratio_pos (hR p hp).1).le
  have hSimple_pos : 0 ≤ ∏ p ∈ S, F p :=
    Finset.prod_nonneg fun _ hp =>
      (component_ratio_pos (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).le
  have hweight : F 2 * (∏ p ∈ S, F p) * (∏ p ∈ R, F p) = 2 := by
    have hs : S ⊆ O := Finset.filter_subset _ _
    calc
      _ = ((∏ p ∈ R, F p) * (∏ p ∈ S, F p)) * F 2 := by ring
      _ = (∏ p ∈ O, F p) * F 2 := by rw [Finset.prod_sdiff hs]
      _ = ∏ p ∈ n.primeFactors, F p := Finset.prod_erase_mul _ _ h2
      _ = 2 := product_ratio_eq_two hn
  have h2weight : F 2 ≤ 5 / 4 := by
    have he : 2 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mp h4
    have hpow : (4 : ℚ) ≤ 2 ^ n.factorization 2 := by
      have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℚ)) he
      norm_num at h
      exact h
    change (1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2 ≤ 5 / 4
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 4)).mpr
    linarith
  have repeated_bound (b : ℕ) (hb : 0 < b) (hmin : ∀ p ∈ R, 2 * b + 1 ≤ p) :
      (∏ p ∈ R, F p) < (3 * (b : ℚ) + 1) / (3 * (b : ℚ)) := by
    simpa only [Nat.cast_pow] using repeated_ratios_lt hn.2 (fun p hp => (hR p hp).1) hb hmin
      (fun p hp => (hR p hp).2.2)
  rw [← hrepresentation]
  by_contra hnot
  have hSmall : S.card ≤ 1 := by omega
  by_cases h3 : 3 ∈ S
  · have hEq : S = {3} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h3)
      simpa using hSmall
    have he : n.factorization 3 = 1 := (Finset.mem_filter.mp h3).2
    have hsweight : (∏ p ∈ S, F p) = 4 / 3 := by rw [hEq, Finset.prod_singleton]; norm_num [F, he]
    have hrweight : (∏ p ∈ R, F p) < 7 / 6 := by
      have hmin (p : ℕ) (hp : p ∈ R) : 5 ≤ p :=
        prime_ge_five (Nat.prime_of_mem_primeFactors (hR p hp).1) (hR p hp).2.1
          (fun heq => (Finset.mem_sdiff.mp hp).2 (heq ▸ h3))
      have h := repeated_bound 2 (by decide) hmin
      norm_num at h
      exact h
    have hupper : F 2 * (∏ p ∈ S, F p) * (∏ p ∈ R, F p) < 2 := by
      rw [hsweight]
      have hscaled := mul_le_mul_of_nonneg_right h2weight (by norm_num : (0 : ℚ) ≤ 4 / 3)
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hscaled hR_pos)
      linarith
    linarith
  · have hsweight : (∏ p ∈ S, F p) ≤ 6 / 5 := by
      by_cases he : S.card = 0
      · rw [Finset.card_eq_zero.mp he, Finset.prod_empty]
        norm_num
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        have hm : p ∈ S := by simp [hp]
        obtain ⟨hpO, hpe⟩ := Finset.mem_filter.mp hm
        obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hpO
        have hmin := prime_ge_five (Nat.prime_of_mem_primeFactors hpN) hp2
          (fun e => h3 (e ▸ hm))
        have hminQ : (5 : ℚ) ≤ p := by exact_mod_cast hmin
        rw [hp, Finset.prod_singleton]
        simp only [F, hpe, pow_one]
        exact (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 5)).mpr (by linarith)
    have hrweight : (∏ p ∈ R, F p) < 4 / 3 := by
      have hmin (p : ℕ) (hp : p ∈ R) : 3 ≤ p := by
        have hpr := (Nat.prime_of_mem_primeFactors (hR p hp).1).two_le
        have hne := (hR p hp).2.1
        omega
      have h := repeated_bound 1 (by decide) hmin
      norm_num at h
      exact h
    have hupper : F 2 * (∏ p ∈ S, F p) * (∏ p ∈ R, F p) < 2 := by
      have hscaled := mul_le_mul h2weight hsweight hSimple_pos (by norm_num : (0 : ℚ) ≤ 5 / 4)
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hscaled hR_pos)
      linarith
    linarith

private theorem odd_component_ge_three {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hp2 : p ≠ 2) : 3 ≤ p ^ n.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he := (hpr.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  have hge : 3 ≤ p := by have := hpr.two_le; omega
  exact hge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hpr.pos he)

private theorem odd_pair_of_balance {A B n : ℕ} (hA : 3 ≤ A) (hB : 3 ≤ B)
    (hOddA : Odd A) (hOddB : Odd B) (hd : A * B * 2 = n)
    (hu : (1 + A) * (1 + B) * 3 = 2 * n) : n = 90 := by
  have hAgt : 3 < A := by
    by_contra! hle
    have heq : A = 3 := le_antisymm hle hA
    rw [heq] at hd hu
    omega
  have hBgt : 3 < B := by
    by_contra! hle
    have heq : B = 3 := le_antisymm hle hB
    rw [heq] at hd hu
    omega
  obtain ⟨a, ha⟩ := hOddA
  obtain ⟨b, hb⟩ := hOddB
  let x := a - 1
  let y := b - 1
  have hax : A = 2 * x + 3 := by dsimp only [x]; omega
  have hby : B = 2 * y + 3 := by dsimp only [y]; omega
  rw [hax, hby] at hd hu
  have hxy : x * y = 3 := by nlinarith
  have hx : x ∣ 3 := ⟨y, hxy.symm⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hx with hx1 | hx3
  · rw [hx1] at hxy hd
    simp only [one_mul] at hxy
    rw [hxy] at hd
    omega
  · rw [hx3] at hxy hd
    have hy : y = 1 := by omega
    rw [hy] at hd
    omega

/-- The unitary perfect numbers with 2-adic valuation one are 6 and 90. -/
theorem eq_six_or_ninety_of_v2_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = 1) : n = 6 ∨ n = 90 := by
  let O := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hcard : O.card ≤ 2 := by
    have hc := card_odd_primeFactors_le hn
    rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two, ha] at hc
    exact hc
  have ht : f 2 = 2 := by simp [f, ha]
  have hd : (∏ p ∈ O, f p) * 2 = n := by
    rw [← ht, Finset.prod_erase_mul _ _ h2]
    exact prod_primeFactors_pow_self hn.2.ne'
  have hu : (∏ p ∈ O, (1 + f p)) * 3 = 2 * n := by
    rw [show (3 : ℕ) = 1 + f 2 by rw [ht], Finset.prod_erase_mul _ _ h2]
    exact prod_eq_two_mul hn
  have cases : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 := by omega
  rcases cases with hzero | hone | htwo
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty] at hd hu
    omega
  · obtain ⟨p, hO⟩ := Finset.card_eq_one.mp hone
    rw [hO, Finset.prod_singleton] at hd hu
    left
    omega
  · obtain ⟨p, q, hpq, hO⟩ := Finset.card_eq_two.mp htwo
    have hp : p ∈ O := by simp [hO]
    have hq : q ∈ O := by simp [hO]
    obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
    obtain ⟨hq2, hqN⟩ := Finset.mem_erase.mp hq
    have hpOdd : Odd (f p) := ((Nat.prime_of_mem_primeFactors hpN).odd_of_ne_two hp2).pow
    have hqOdd : Odd (f q) := ((Nat.prime_of_mem_primeFactors hqN).odd_of_ne_two hq2).pow
    rw [hO, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at hd hu
    exact Or.inr (odd_pair_of_balance (odd_component_ge_three hn.2 hpN hp2)
      (odd_component_ge_three hn.2 hqN hq2) hpOdd hqOdd hd hu)

/-- Among unitary perfect numbers, only 6 and 90 have at most one simple odd prime. -/
theorem eq_six_or_ninety_of_at_most_one_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 1) :
    n = 6 ∨ n = 90 := by
  have h4 : ¬ 4 ∣ n := fun hd => (by omega : ¬ 2 ≤
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
      (two_simple_primes_of_four_dvd hn hd)
  have h2 := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp
    (two_dvd_of_isUnitaryPerfect hn)
  have h2lt : ¬ 2 ≤ n.factorization 2 := fun hv =>
    h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr hv)
  exact eq_six_or_ninety_of_v2_one hn (by omega)

/-- The unitary perfect numbers with at most one simple odd prime are exactly 6 and 90. -/
theorem at_most_one_simple_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 1) ↔ n = 6 ∨ n = 90 := by
  constructor
  · rintro ⟨hn, hs⟩
    exact eq_six_or_ninety_of_at_most_one_simple hn hs
  · rintro (rfl | rfl)
    · refine ⟨Erdos1052.isUnitaryPerfect_6, ?_⟩
      suffices h : {p ∈ Nat.primeFactors 6 | p ≠ 2 ∧ (Nat.factorization 6) p = 1} ⊆ {3} by
        simpa using Finset.card_le_card h
      intro p hp
      obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpn
      rcases hpr.dvd_mul.mp (show p ∣ 2 * 3 from Nat.dvd_of_mem_primeFactors hpn) with h | h
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h)).elim
      · simpa using (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h
    · refine ⟨Erdos1052.isUnitaryPerfect_90, ?_⟩
      suffices h : {p ∈ Nat.primeFactors 90 | p ≠ 2 ∧ (Nat.factorization 90) p = 1} ⊆ {5} by
        simpa using Finset.card_le_card h
      intro p hp
      obtain ⟨hpn, hp2, he⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpn
      have hdiv : p ∣ (2 * 3 ^ 2) * 5 := Nat.dvd_of_mem_primeFactors hpn
      rcases hpr.dvd_mul.mp hdiv with h | h
      · rcases hpr.dvd_mul.mp h with h | h
        · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h)).elim
        · have hp3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h)
          have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (90 : ℕ) ≠ 0)).mp
            (by decide : (3 : ℕ) ^ 2 ∣ 90)
          rw [hp3] at he
          omega
      · simpa using (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 5)).mp h

private theorem exponential_gap (k : ℕ) : (k + 3) * 3 ^ k ≤ 3 * 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = (3 * (k + 4)) * 3 ^ k := by ring
      _ ≤ (4 * (k + 3)) * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * ((k + 3) * 3 ^ k) := by ring
      _ ≤ 4 * (3 * 4 ^ k) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- An upper bound on the outside divisor with base `3/2` gives a uniform bound on the count. -/
theorem count_le_of_outside_upper_bound {k e C : ℕ} (hlower : 3 * 2 ^ k ≤ 4 * e)
    (hupper : 2 ^ k * e ≤ C * 3 ^ k) : k ≤ 4 * C := by
  have hK : 3 * 4 ^ k ≤ (4 * C) * 3 ^ k := by
    calc
      _ = 2 ^ k * (3 * 2 ^ k) := by rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]; ring
      _ ≤ 2 ^ k * (4 * e) := Nat.mul_le_mul_left _ hlower
      _ = 4 * (2 ^ k * e) := by ring
      _ ≤ 4 * (C * 3 ^ k) := Nat.mul_le_mul_left _ hupper
      _ = _ := by ring
  have h := (Nat.mul_le_mul_right_iff (by positivity : 0 < (3 : ℕ) ^ k)).mp
    ((exponential_gap k).trans hK)
  omega

/-- Bounds on the input from the 2-component and from outside odd components
combine to bound the number of repeated prime factors in the group. -/
theorem count_le_of_separate_outside_bounds {n C₀ C₁ : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : S ⊆ n.primeFactors) (h2 : 2 ∉ S)
    (hrep : ∀ p ∈ S, p ^ 2 ∣ n)
    (hroot : Nat.gcd (∏ p ∈ S, p ^ n.factorization p) (1 + 2 ^ n.factorization 2) * 5 ^ S.card ≤
      C₀ * 6 ^ S.card)
    (hodd : Nat.gcd (∏ p ∈ S, p ^ n.factorization p)
        (∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p)) * 5 ^ S.card ≤
      C₁ * 6 ^ S.card) : S.card ≤ 4 * (C₀ * C₁) := by
  let d := ∏ p ∈ S, p ^ n.factorization p
  let w := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
  let wOdd := ∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p)
  let root := 1 + 2 ^ n.factorization 2
  let g₀ := Nat.gcd d root
  let g₁ := Nat.gcd d wOdd
  let k := S.card
  have hdPos : 0 < d := Finset.prod_pos fun _ hp => factor_power_pos (hS hp)
  have hmem : 2 ∈ n.primeFactors \ S := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩, h2⟩
  have hsplit : w = root * wOdd := by
    have hs := Finset.prod_erase_mul (n.primeFactors \ S) (fun p => 1 + p ^ n.factorization p) hmem
    exact (by simpa only [mul_comm root wOdd] using (show wOdd * root = w from hs).symm)
  have hfactor : Nat.gcd d w ≤ g₀ * g₁ := by
    rw [hsplit]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hdPos)
      (Nat.gcd_pos_of_pos_left _ hdPos)) (gcd_mul_dvd_mul_gcd d root wOdd)
  have hprod : (g₀ * g₁) * 25 ^ k ≤ (C₀ * C₁) * 36 ^ k := by
    calc
      _ = (g₀ * 5 ^ k) * (g₁ * 5 ^ k) := by rw [show (25 : ℕ) = 5 * 5 by decide, mul_pow]; ring
      _ ≤ (C₀ * 6 ^ k) * (C₁ * 6 ^ k) := Nat.mul_le_mul hroot hodd
      _ = _ := by rw [show (36 : ℕ) = 6 * 6 by decide, mul_pow]; ring
  have hupper : 2 ^ k * (g₀ * g₁) ≤ (C₀ * C₁) * 3 ^ k := by
    apply (Nat.mul_le_mul_right_iff (by positivity : 0 < (25 : ℕ) ^ k)).mp
    calc
      _ = 2 ^ k * ((g₀ * g₁) * 25 ^ k) := by ring
      _ ≤ 2 ^ k * ((C₀ * C₁) * 36 ^ k) := Nat.mul_le_mul_left _ hprod
      _ = (C₀ * C₁) * 72 ^ k := by rw [show (72 : ℕ) = 2 * 36 by decide, mul_pow]; ring
      _ ≤ (C₀ * C₁) * 75 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [show (75 : ℕ) = 3 * 25 by decide, mul_pow]; ring
  exact count_le_of_outside_upper_bound (repeated_primes_outside_factor_bound hn hS h2 hrep)
    ((Nat.mul_le_mul_left (2 ^ k) hfactor).trans hupper)

end OMA.Erdos1052OutsideFactors

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R3.H3
-- Credit: @wtho704

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2

/-- Bound the contribution from the 2-component at rate `(6/5)^|S|` above a fixed cutoff. -/
def H1 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    K < S.card →
    let d := ∏ p ∈ S, p ^ n.factorization p
    Nat.gcd d (1 + 2 ^ n.factorization 2) * 5 ^ S.card ≤ C * 6 ^ S.card

/-- Bound the contribution from the simple odd components at the same rate. -/
def H2 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    K < S.card →
    let d := ∏ p ∈ S, p ^ n.factorization p
    let w := ∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p)
    Nat.gcd d w * 5 ^ S.card ≤ C * 6 ^ S.card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3.H3 := by
  intro h₀ h₁ _ _
  obtain ⟨C₀, K₀, hRoot⟩ := h₀
  obtain ⟨C₁, K₁, hOdd⟩ := h₁
  refine ⟨max 91 (max (max K₀ K₁) (4 * (C₀ * C₁))), ?_⟩
  intro n hn hnonSq S hS hnonadm
  have hSub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpr, _, hdvd⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd, hn.2.ne'⟩
  by_cases hSmall : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 1
  · have hRange : S ⊆ Finset.range (n + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (hSub hp))))
    have hSize : S.card ≤ n + 1 := by simpa using Finset.card_le_card hRange
    have hN := OMA.Erdos1052OutsideFactors.eq_six_or_ninety_of_at_most_one_simple hn hSmall
    have hBound : S.card ≤ 91 := by rcases hN with h | h <;> omega
    exact hBound.trans (le_max_left _ _)
  · by_cases hCutoff : S.card ≤ max K₀ K₁
    · exact hCutoff.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hSimple : 2 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card := by omega
    have hLarge := lt_of_not_ge hCutoff
    have hR := hRoot n hn hnonSq hSimple S hS hnonadm ((le_max_left K₀ K₁).trans_lt hLarge)
    have hO := hOdd n hn hnonSq hSimple S hS hnonadm ((le_max_right K₀ K₁).trans_lt hLarge)
    have hTwo : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
    have hRep (p : ℕ) (h : p ∈ S) : p ^ 2 ∣ n := ((hS p).mp h).2.2
    have hFinal := OMA.Erdos1052OutsideFactors.count_le_of_separate_outside_bounds
      hn hSub hTwo hRep hR hO
    exact hFinal.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2
