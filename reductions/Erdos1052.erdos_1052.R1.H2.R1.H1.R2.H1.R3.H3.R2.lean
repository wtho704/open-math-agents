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

/-- The small-support classification restricts the four-prime case to a fixed support. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    T.card ≤ 4 →
    n ≤ 87360 ∨
      (T = {3, 5, 7, 13} ∧ 12 ≤ n.factorization 2 ∧ Even (n.factorization 2) ∧
        n.factorization 2 % 12 ≠ 6)

/-- Bound the binary contribution in the remaining cases. -/
def H2 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (5 ≤ T.card ∨ (T = {3, 5, 7, 13} ∧ 12 ≤ n.factorization 2 ∧ Even (n.factorization 2) ∧
        n.factorization 2 % 12 ≠ 6)) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    K < S.card →
    let d := ∏ p ∈ S, p ^ n.factorization p
    Nat.gcd d (1 + 2 ^ n.factorization 2) * 5 ^ S.card ≤ C * 6 ^ S.card

/-- Bound the contribution from the simple odd components when there are at least five. -/
def H3 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    5 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    K < S.card →
    let d := ∏ p ∈ S, p ^ n.factorization p
    let w := ∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p)
    Nat.gcd d w * 5 ^ S.card ≤ C * 6 ^ S.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3.H3 := by
  intro hClassify h₀ h₁ _ _
  obtain ⟨C₀, K₀, hRoot⟩ := h₀
  obtain ⟨C₁, K₁, hOdd⟩ := h₁
  refine ⟨max 87361 (max (max K₀ K₁) (4 * (C₀ * max C₁ 1))), ?_⟩
  intro n hn hnonSq S hS hnonadm
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hSub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpr, _, hdvd⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd, hn.2.ne'⟩
  by_cases hSmall : n ≤ 87360
  · have hRange : S ⊆ Finset.range (n + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (hSub hp))))
    have hSize : S.card ≤ n + 1 := by simpa using Finset.card_le_card hRange
    exact (show S.card ≤ 87361 by omega).trans (le_max_left _ _)
  by_cases hCutoff : S.card ≤ max K₀ K₁
  · exact hCutoff.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRegime : 5 ≤ T.card ∨ (T = {3, 5, 7, 13} ∧ 12 ≤ n.factorization 2 ∧
      Even (n.factorization 2) ∧ n.factorization 2 % 12 ≠ 6) := by
    by_cases hFour : T.card ≤ 4
    · exact Or.inr ((hClassify n hn hFour).resolve_left hSmall)
    · exact Or.inl (by omega)
  have hLarge := lt_of_not_ge hCutoff
  have hR := hRoot n hn hnonSq hRegime S hS hnonadm ((le_max_left K₀ K₁).trans_lt hLarge)
  let d := ∏ p ∈ S, p ^ n.factorization p
  let w := ∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p)
  have hO : Nat.gcd d w * 5 ^ S.card ≤ max C₁ 1 * 6 ^ S.card := by
    rcases hRegime with hMany | hFour
    · exact (hOdd n hn hnonSq hMany S hS hnonadm ((le_max_right K₀ K₁).trans_lt hLarge)).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hOutside : (n.primeFactors \ S).erase 2 = T := by
      ext p
      simp only [T, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hp₂, hpN, hpS⟩
        have hpP := Nat.prime_of_mem_primeFactors hpN
        have hpos := hpP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpN)
        have hlt : ¬ 2 ≤ n.factorization p := fun h =>
          hpS ((hS p).mpr ⟨hpP, hp₂, (hpP.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
        exact ⟨hpN, hp₂, by omega⟩
      · rintro ⟨hpN, hp₂, he⟩
        refine ⟨hp₂, hpN, ?_⟩
        intro hpS
        obtain ⟨hpP, _, hd⟩ := (hS p).mp hpS
        have h := (hpP.pow_dvd_iff_le_factorization hn.2.ne').mp hd
        omega
    have hEval : w = 2688 := by
      have hTerm (p : ℕ) (hp : p ∈ T) : 1 + p ^ n.factorization p = 1 + p := by
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      dsimp only [w]
      rw [hOutside, Finset.prod_congr rfl hTerm, hFour.1]
      decide
    have hCoprime : Nat.Coprime d 2688 := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have hpP := ((hS p).mp hp).1
      have hp₂ := ((hS p).mp hp).2.1
      apply (hpP.coprime_iff_not_dvd.mpr ?_).pow_left _
      intro hdvd
      have hpN : p ∈ (2688 : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, hdvd, by decide⟩
      have hf : (2688 : ℕ).primeFactors = {2, 3, 7} := by decide +kernel
      rw [hf] at hpN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpN
      have hpT : p ∉ T := by
        rw [← hOutside]
        intro hm
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hp
      rcases hpN with h₂ | h₃ | h₇
      · exact hp₂ h₂
      · exact hpT (by rw [hFour.1, h₃]; decide)
      · exact hpT (by rw [hFour.1, h₇]; decide)
    rw [hEval, hCoprime.gcd_eq_one]
    exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_left (by decide) _)
  have hTwo : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  have hRep (p : ℕ) (h : p ∈ S) : p ^ 2 ∣ n := ((hS p).mp h).2.2
  have hFinal := OMA.Erdos1052OutsideFactors.count_le_of_separate_outside_bounds
    hn hSub hTwo hRep hR hO
  exact hFinal.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2
