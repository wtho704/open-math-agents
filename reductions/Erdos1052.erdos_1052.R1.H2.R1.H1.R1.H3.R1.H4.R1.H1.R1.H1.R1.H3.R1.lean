import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
# Repeated primes forced by the 5 and 41 components in Erdős 1052

For a unitary perfect number, every odd prime factor of a component `1 + q ^ e`
is itself a factor of the number. When 3 is absent, a prime congruent to 2
modulo 3 must have even exponent, so such a factor is repeated.
-/

namespace OMA.Erdos1052RepeatedPrimes

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact_pos pmod_two_odd)

private theorem component_prime {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨hq, dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h hp hdvd), h.2.ne'⟩

private theorem even_exponent {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors) (hp3 : p % 3 = 2) :
    n.factorization p % 2 = 0 := by
  by_contra hodd
  have hres : p ^ n.factorization p % 3 = 2 := pmod_two_odd hp3 (by omega)
  have hdiv : 3 ∣ 1 + p ^ n.factorization p := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hres]
  exact h3 (Nat.dvd_of_mem_primeFactors (component_prime h hp (by decide) (by decide) hdiv))

private theorem repeated_mem {n : ℕ} {S : Finset ℕ} {p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hpS : p ∈ S) :
    p ∈ n.primeFactors := by
  obtain ⟨hp, _, hd⟩ := (hS p).mp hpS
  exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, h.2.ne'⟩

private theorem repeated_of_mod_three {n p : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) : p ∈ S := by
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpos := fact_pos hp
  have he := even_exponent h h3 hp hp3
  exact (hS p).mpr ⟨hpPrime, hp2, (hpPrime.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

private theorem component_repeated {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2)
    (hdvd : q ∣ 1 + p ^ n.factorization p) : q ∈ S :=
  repeated_of_mod_three h h3 hS (component_prime h hp hq hq2 hdvd) hq2 hq3

private theorem simple_component_prime {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + p) : q ∈ n.primeFactors := by
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpos := fact_pos hp
  have hlt : n.factorization p < 2 := by
    by_contra! hle
    exact hpS ((hS p).mpr ⟨hpPrime, hp2, (hpPrime.pow_dvd_iff_le_factorization h.2.ne').mpr hle⟩)
  have he : n.factorization p = 1 := by omega
  exact component_prime h hp hq hq2 (by simpa only [he, pow_one] using hdvd)

/- The larger primes below use Lucas certificates with factored predecessor and a modular generator. -/

private theorem prime_factor_of_certificate (factors : List (ℕ × ℕ)) {q : ℕ}
    (hq : q.Prime) (hprimes : ∀ entry ∈ factors, entry.1.Prime)
    (hdiv : q ∣ (factors.map fun entry => entry.1 ^ entry.2).prod) :
    ∃ entry ∈ factors, q = entry.1 := by
  induction factors with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hdiv)).elim
  | cons entry rest ih =>
    rw [List.map_cons, List.prod_cons] at hdiv
    rcases hq.dvd_mul.mp hdiv with hhead | htail
    · have hp := hprimes entry (List.mem_cons_self ..)
      exact ⟨entry, List.mem_cons_self ..,
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hhead)⟩
    · obtain ⟨factor, hfactor, heq⟩ := ih (fun p hp => hprimes p (List.mem_cons_of_mem _ hp)) htail
      exact ⟨factor, List.mem_cons_of_mem _ hfactor, heq⟩

private theorem prime_of_lucas_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map fun entry => entry.1 ^ entry.2).prod)
    (hprimes : ∀ entry ∈ factors, entry.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (horder : ∀ entry ∈ factors, (a : ZMod p) ^ ((p - 1) / entry.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow fun q hq hqd => ?_
  obtain ⟨entry, hentry, rfl⟩ := prime_factor_of_certificate factors hq hprimes (hprod ▸ hqd)
  exact horder entry hentry

private theorem prime_30707471 : Nat.Prime 30707471 := by
  apply prime_of_lucas_certificate 30707471 7
    [(2, 1), (5, 1), (353, 1), (8699, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    all_goals norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_61414943 : Nat.Prime 61414943 := by
  apply prime_of_lucas_certificate 61414943 5
    [(2, 1), (30707471, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    all_goals first | exact prime_30707471 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_234850742033 : Nat.Prime 234850742033 := by
  apply prime_of_lucas_certificate 234850742033 3
    [(2, 4), (239, 1), (61414943, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    all_goals first | exact prime_61414943 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_31879515457326527173216321 : Nat.Prime 31879515457326527173216321 := by
  apply prime_of_lucas_certificate 31879515457326527173216321 26
    [(2, 6), (3, 1), (5, 1), (7, 1), (17, 1), (29, 2), (137, 1), (10313, 1), (234850742033, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact prime_234850742033 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_15939757728663263586608161 : Nat.Prime 15939757728663263586608161 := by
  apply prime_of_lucas_certificate 15939757728663263586608161 26
    [(2, 5), (3, 1), (5, 1), (7, 1), (17, 1), (29, 2), (137, 1), (10313, 1), (234850742033, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact prime_234850742033 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_47297 : Nat.Prime 47297 := by
  apply prime_of_lucas_certificate 47297 3
    [(2, 6), (739, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    all_goals norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_11162093 : Nat.Prime 11162093 := by
  apply prime_of_lucas_certificate 11162093 2
    [(2, 2), (59, 1), (47297, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    all_goals first | exact prime_47297 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_19267 : Nat.Prime 19267 := by
  apply prime_of_lucas_certificate 19267 3
    [(2, 1), (3, 1), (13, 2), (19, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    all_goals norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_1502827 : Nat.Prime 1502827 := by
  apply prime_of_lucas_certificate 1502827 2
    [(2, 1), (3, 1), (13, 1), (19267, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    all_goals first | exact prime_19267 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_6011309 : Nat.Prime 6011309 := by
  apply prime_of_lucas_certificate 6011309 2
    [(2, 2), (1502827, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    all_goals first | exact prime_1502827 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_268395160438949 : Nat.Prime 268395160438949 := by
  apply prime_of_lucas_certificate 268395160438949 2
    [(2, 2), (6011309, 1), (11162093, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    all_goals first | exact prime_6011309 | exact prime_11162093 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_31468795771145892353 : Nat.Prime 31468795771145892353 := by
  apply prime_of_lucas_certificate 31468795771145892353 3
    [(2, 9), (229, 1), (268395160438949, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    all_goals first | exact prime_268395160438949 | norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_93040814849 : Nat.Prime 93040814849 := by
  apply prime_of_lucas_certificate 93040814849 3
    [(2, 8), (19, 1), (31, 1), (337, 1), (1831, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    all_goals norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_218416129 : Nat.Prime 218416129 := by
  apply prime_of_lucas_certificate 218416129 19
    [(2, 10), (3, 1), (7, 2), (1451, 1)]
  · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    all_goals norm_num
  · simp only [Nat.reduceSub]
    reduce_mod_char
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;>
      simp only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

/-- Three exponent classes for the 41-component give explicit extra repeated primes. -/
theorem forty_one_forces_repeated {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (h41 : 41 ∈ S) :
    (n.factorization 41 % 4 = 2 → 29 ∈ S) ∧
    (n.factorization 41 % 8 = 4 → 137 ∈ S ∧ 10313 ∈ S) ∧
    (n.factorization 41 % 16 = 8 → 17 ∈ S) := by
  have hp := repeated_mem h hS h41
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · have hd : 1 + 41 ^ 2 ∣ 1 + 41 ^ n.factorization 41 := one_add_pow_dvd_of_odd_mul he
    exact component_repeated h h3 hS hp (by norm_num) (by decide) (by decide)
      ((by decide : 29 ∣ 1 + 41 ^ 2).trans hd)
  · have hd : 1 + 41 ^ 4 ∣ 1 + 41 ^ n.factorization 41 := one_add_pow_dvd_of_odd_mul he
    exact ⟨component_repeated h h3 hS hp (by norm_num) (by decide) (by decide)
      ((by decide : 137 ∣ 1 + 41 ^ 4).trans hd),
      component_repeated h h3 hS hp (by norm_num) (by decide) (by decide)
        ((by decide : 10313 ∣ 1 + 41 ^ 4).trans hd)⟩
  · have hd : 1 + 41 ^ 8 ∣ 1 + 41 ^ n.factorization 41 := one_add_pow_dvd_of_odd_mul he
    exact component_repeated h h3 hS hp (by norm_num) (by decide) (by decide)
      ((by decide : 17 ∣ 1 + 41 ^ 8).trans hd)

private theorem forty_one_exponent_dvd_sixteen {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hexact : S = {5, 41}) :
    16 ∣ n.factorization 41 := by
  have h41 : 41 ∈ S := by simp [hexact]
  obtain ⟨h2, h4, h8⟩ := forty_one_forces_repeated h h3 hS h41
  have he := even_exponent h h3 (repeated_mem h hS h41) (by decide : 41 % 3 = 2)
  have hnot2 : n.factorization 41 % 4 ≠ 2 := fun hr => (by simp [hexact] : 29 ∉ S) (h2 hr)
  have hnot4 : n.factorization 41 % 8 ≠ 4 := fun hr => (by simp [hexact] : 137 ∉ S) (h4 hr).1
  have hnot8 : n.factorization 41 % 16 ≠ 8 := fun hr => (by simp [hexact] : 17 ∉ S) (h8 hr)
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

private theorem dvd_one_add_pow_of_zmod {p b e : ℕ} (h : 1 + (b : ZMod p) ^ e = 0) :
    p ∣ 1 + b ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h

private theorem double_dvd_of_mod_ne {k e : ℕ} (hd : k ∣ e) (hne : e % (2 * k) ≠ k) :
    2 * k ∣ e := by
  obtain ⟨a, rfl⟩ := hd
  rw [mul_comm 2 k, Nat.mul_mod_mul_left] at hne
  have hnotOdd : a % 2 ≠ 1 := by
    intro ha
    exact hne (by rw [ha, mul_one])
  have hEven : a % 2 = 0 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, mul_comm 2 k, Nat.mul_mod_mul_left, hEven, mul_zero]

/-- If only 5 and 41 are repeated odd primes, the 41-exponent is a multiple of 4096.
At each excluded valuation, a factor of the corresponding power plus one either repeats
directly or forces an additional repeated prime through components of exponent one. -/
theorem forty_one_exponent_dvd_of_two_repeated {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hexact : S = {5, 41}) :
    4096 ∣ n.factorization 41 := by
  have h41 : 41 ∈ n.primeFactors := repeated_mem h hS (by simp [hexact])
  have fromBlock {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + 41 ^ d)
      (he : n.factorization 41 % (2 * d) = d) : p ∈ n.primeFactors :=
    component_prime h h41 hp hp2 (hd.trans (one_add_pow_dvd_of_odd_mul he))
  have forbidden {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
      (hnS : p ∉ ({5, 41} : Finset ℕ)) : False :=
    hnS (hexact ▸ repeated_of_mod_three h h3 hS hp hp2 hp3)
  have nextPrime {p q : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
      (hpS : p ∉ ({5, 41} : Finset ℕ)) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + p) :
      q ∈ n.primeFactors :=
    simple_component_prime h hS hp hp2 (by simpa [hexact] using hpS) hq hq2 hd
  have noDirectFactor {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
      (hnS : p ∉ ({5, 41} : Finset ℕ)) (hd : p ∣ 1 + 41 ^ d) :
      n.factorization 41 % (2 * d) ≠ d :=
    fun he => forbidden (fromBlock hp hp2 hd he) hp2 hp3 hnS
  have hv4 : n.factorization 41 % 32 ≠ 16 := by
    intro he
    have hp := fromBlock (d := 16) prime_31879515457326527173216321 (by decide) (by decide) he
    have hq := nextPrime hp (by decide) (by decide) prime_15939757728663263586608161 (by decide)
      (by decide)
    have h67 := nextPrime hq (by decide) (by decide) (by norm_num) (by decide)
      (by decide : 67 ∣ 1 + 15939757728663263586608161)
    have h17 := nextPrime h67 (by decide) (by decide) (by norm_num) (by decide)
      (by decide : 17 ∣ 1 + 67)
    exact forbidden h17 (by decide) (by decide) (by decide)
  have hv5 : n.factorization 41 % 64 ≠ 32 :=
    noDirectFactor prime_31468795771145892353 (by decide) (by decide) (by decide)
      (by decide : 31468795771145892353 ∣ 1 + 41 ^ 32)
  have hv6 : n.factorization 41 % 128 ≠ 64 :=
    noDirectFactor prime_93040814849 (by decide) (by decide) (by decide)
      (by decide : 93040814849 ∣ 1 + 41 ^ 64)
  have hv7 : n.factorization 41 % 256 ≠ 128 :=
    noDirectFactor (by norm_num) (by decide) (by decide) (by decide)
      (by decide : 257 ∣ 1 + 41 ^ 128)
  have hv8 : n.factorization 41 % 512 ≠ 256 :=
    noDirectFactor (by norm_num) (by decide) (by decide) (by decide)
      (by decide : 59393 ∣ 1 + 41 ^ 256)
  have hv9 : n.factorization 41 % 1024 ≠ 512 := by
    intro he
    have hp := fromBlock prime_218416129 (by decide)
      (by apply dvd_one_add_pow_of_zmod; reduce_mod_char : 218416129 ∣ 1 + 41 ^ 512) he
    have h1571 := nextPrime hp (by decide) (by decide) (by norm_num) (by decide)
      (by decide : 1571 ∣ 1 + 218416129)
    exact forbidden h1571 (by decide) (by decide) (by decide)
  have hv10 : n.factorization 41 % 2048 ≠ 1024 :=
    noDirectFactor (by norm_num) (by decide) (by decide) (by decide)
      (by apply dvd_one_add_pow_of_zmod; reduce_mod_char : 133121 ∣ 1 + 41 ^ 1024)
  have hv11 : n.factorization 41 % 4096 ≠ 2048 := by
    intro he
    have hp := fromBlock (by norm_num) (by decide)
      (by apply dvd_one_add_pow_of_zmod; reduce_mod_char : 12289 ∣ 1 + 41 ^ 2048) he
    have h1229 := nextPrime hp (by decide) (by decide) (by norm_num) (by decide)
      (by decide : 1229 ∣ 1 + 12289)
    exact forbidden h1229 (by decide) (by decide) (by decide)
  have h16 := forty_one_exponent_dvd_sixteen h h3 hS hexact
  have h32 := double_dvd_of_mod_ne h16 hv4
  have h64 := double_dvd_of_mod_ne h32 hv5
  have h128 := double_dvd_of_mod_ne h64 hv6
  have h256 := double_dvd_of_mod_ne h128 hv7
  have h512 := double_dvd_of_mod_ne h256 hv8
  have h1024 := double_dvd_of_mod_ne h512 hv9
  have h2048 := double_dvd_of_mod_ne h1024 hv10
  exact double_dvd_of_mod_ne h2048 hv11

/-- The exponent restriction yields an explicit prime power dividing the number. -/
theorem forty_one_pow_dvd_of_two_repeated {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hexact : S = {5, 41}) :
    41 ^ 4096 ∣ n := by
  have h41 : 41 ∈ n.primeFactors := repeated_mem h hS (by simp [hexact])
  have hdiv := forty_one_exponent_dvd_of_two_repeated h h3 hS hexact
  exact ((by decide : Nat.Prime 41).pow_dvd_iff_le_factorization h.2.ne').mpr
    (Nat.le_of_dvd (fact_pos h41) hdiv)

/-- When 5 and 41 are the only repeated odd primes, four more classes are excluded
for the exponent of 5. The chains through simple primes also detect odd factors
incompatible with the two-prime repeated set. -/
theorem five_exponent_exclusions_of_two_repeated {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hexact : S = {5, 41}) :
    n.factorization 5 % 16 ≠ 8 ∧ n.factorization 5 % 32 ≠ 16 ∧
      n.factorization 5 % 64 ≠ 32 ∧ n.factorization 5 % 128 ≠ 64 := by
  have h5 : 5 ∈ n.primeFactors := repeated_mem h hS (by simp [hexact])
  have h11 (hp : 11 ∈ n.primeFactors) : False :=
    (by simp [hexact] : 11 ∉ S) (repeated_of_mod_three h h3 hS hp (by decide) (by decide))
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
  · have hd : 1 + 5 ^ 8 ∣ 1 + 5 ^ n.factorization 5 := one_add_pow_dvd_of_odd_mul he
    exact (by simp [hexact] : 17 ∉ S) (component_repeated h h3 hS h5 (by norm_num)
      (by decide) (by decide) ((by decide : 17 ∣ 1 + 5 ^ 8).trans hd))
  · have hd : 1 + 5 ^ 16 ∣ 1 + 5 ^ n.factorization 5 := one_add_pow_dvd_of_odd_mul he
    have h2593 := component_prime h h5 (by norm_num) (by decide)
      ((by decide : 2593 ∣ 1 + 5 ^ 16).trans hd)
    have h1297 := simple_component_prime h hS h2593 (by decide) (by simp [hexact])
      (by norm_num) (by decide) (by decide : 1297 ∣ 1 + 2593)
    exact h11 (simple_component_prime h hS h1297 (by decide) (by simp [hexact])
      (by norm_num) (by decide) (by decide))
  · have hd : 1 + 5 ^ 32 ∣ 1 + 5 ^ n.factorization 5 := one_add_pow_dvd_of_odd_mul he
    exact (by simp [hexact] : 641 ∉ S) (component_repeated h h3 hS h5 (by norm_num)
      (by decide) (by decide) ((by decide : 641 ∣ 1 + 5 ^ 32).trans hd))
  · have hd : 1 + 5 ^ 64 ∣ 1 + 5 ^ n.factorization 5 := one_add_pow_dvd_of_odd_mul he
    have h769 := component_prime h h5 (by norm_num) (by decide)
      ((by decide : 769 ∣ 1 + 5 ^ 64).trans hd)
    exact h11 (simple_component_prime h hS h769 (by decide) (by simp [hexact])
      (by norm_num) (by decide) (by decide))

end OMA.Erdos1052RepeatedPrimes

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3
-- Credit: @wtho704

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1

/-- The case of exactly two repeated odd primes, with exponent restrictions on 5 and 41. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S = {5, 41} →
    4096 ∣ n.factorization 41 →
    (n.factorization 5 % 16 ≠ 8 ∧ n.factorization 5 % 32 ≠ 16 ∧
      n.factorization 5 % 64 ≠ 32 ∧ n.factorization 5 % 128 ≠ 64) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 246 = 163 ∧ 163 ≤ q ∧ 41 ∣ 1+q) →
    padicValNat 2 n ≤ A

/-- The case with at least three repeated odd primes, with the forced 41-component factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 246 = 163 ∧ 163 ≤ q ∧ 41 ∣ 1+q) →
    ((n.factorization 41 % 4 = 2 → 29 ∈ S) ∧
      (n.factorization 41 % 8 = 4 → 137 ∈ S ∧ 10313 ∈ S) ∧
      (n.factorization 41 % 16 = 8 → 17 ∈ S)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A, hTwo⟩ ⟨B, hMore⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hnonadm h3 ha hsimple heven hseed hodd hsup h20 h5 h41 h820 hq
  by_cases hthree : 3 ≤ S.card
  · have hforced := OMA.Erdos1052RepeatedPrimes.forty_one_forces_repeated hn h3 hS h41
    exact (hMore n hn S hS hthree hnonadm h3 ha hsimple heven hseed hodd hsup h20 h5 h41 h820 hq
      hforced).trans (le_max_right A B)
  · have hExact : S = ({5, 41} : Finset ℕ) := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      · have hTwoCard : S.card ≤ 2 := by omega
        simpa only [Finset.card_insert_of_notMem (by decide : (5 : ℕ) ∉ ({41} : Finset ℕ)),
          Finset.card_singleton] using hTwoCard
    have hExponent41 := OMA.Erdos1052RepeatedPrimes.forty_one_exponent_dvd_of_two_repeated
      hn h3 hS hExact
    have hExponent5 := OMA.Erdos1052RepeatedPrimes.five_exponent_exclusions_of_two_repeated
      hn h3 hS hExact
    exact (hTwo n hn S hS hExact hExponent41 hExponent5 h3 ha hsimple heven hseed hodd hsup h20 h820
      hq).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
