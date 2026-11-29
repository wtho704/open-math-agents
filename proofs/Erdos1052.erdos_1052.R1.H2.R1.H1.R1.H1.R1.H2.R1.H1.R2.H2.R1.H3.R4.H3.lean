import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4
import Mathlib

/-!
# The eighth Fermat layer for unitary perfect numbers

For v₂(n) congruent to 256 modulo 512, both prime factors of 2^256 + 1
divide n. Odd exponents pass the odd divisors of each successor to n.
The smaller factor's chain ends at 149 + 1, divisible by 25. The larger
factor's chain reaches two different components divisible by 7. If an
intermediate exponent is even it already gives a square. The two sets
of possible repeated primes are disjoint.

The grouped Lucas certificate is adapted from @jaredsaintaubin’s merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2. The certificate for the larger
Fermat factor uses the witness and factorizations in @asher-lanzone’s merged
reduction at ee294cc191706b2045ced116b0860113161a8e9b.
-/

namespace OMA.FermatEighthLayer

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

lemma lucas_certificate {p a : ℕ} (factors : List (ℕ × ℕ))
    (hf : (factors.map (fun f => f.1 ^ f.2)).prod = p-1)
    (hprime : ∀ f ∈ factors, Nat.Prime f.1)
    (hfull : (a : ZMod p) ^ (p-1) = 1)
    (hpart : ∀ f ∈ factors, (a : ZMod p) ^ ((p-1)/f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf')).mp (hq.dvd_of_dvd_pow hqx)
  rw [heq]
  exact hpart f hf'

lemma component_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hodd : d.Coprime 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem)
  rw [prod_eq_two_mul hn] at hprod
  exact hodd.dvd_of_dvd_mul_left hprod

lemma two_components_square_dvd {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hodd : d.Coprime 2) (hdp : d ∣ 1 + p ^ n.factorization p)
    (hdq : d ∣ 1 + q ^ n.factorization q) : d ^ 2 ∣ n := by
  have hpmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  let f := fun r => 1 + r ^ n.factorization r
  have herase : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqmem⟩
  have hprod := Nat.mul_dvd_mul hdp (hdq.trans (Finset.dvd_prod_of_mem f herase))
  change d * d ∣ f p * ∏ r ∈ n.primeFactors.erase p, f r at hprod
  rw [Finset.mul_prod_erase _ _ hpmem] at hprod
  change d * d ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) at hprod
  rw [prod_eq_two_mul hn] at hprod
  exact (hodd.pow_left 2).dvd_of_dvd_mul_left (by simpa only [pow_two] using hprod)

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_certificate (a := 6) [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_611065913 : Nat.Prime 611065913 := by
  apply lucas_certificate (a := 3) [(2, 3), (1013, 1), (75403, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_certificate (a := 3) [(2, 11), (157, 1), (3853149761, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3853149761
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  apply lucas_certificate (a := 2) [(2, 1), (3, 2), (18773, 1), (611065913, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_611065913
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_876769 : Nat.Prime 876769 := by
  apply lucas_certificate (a := 7) [(2, 5), (3, 1), (9133, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas_certificate (a := 17) [(2, 1), (1789, 1), (10079, 1), (876769, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_876769
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas_certificate (a := 2) [(2, 2), (7, 1), (223, 1), (1699, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas_certificate (a := 3) [(2, 4), (100297, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas_certificate (a := 2) [(2, 1), (13, 1), (1604753, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1604753
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas_certificate (a := 11) [(2, 1), (41723579, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_41723579
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas_certificate (a := 2) [(2, 1), (3, 2), (16879, 1), (83447159, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_83447159
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas_certificate (a := 2) [(2, 1), (23, 1), (29, 2), (283, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas_certificate (a := 3) [(2, 4), (5, 1), (7, 1), (10948139, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10948139
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas_certificate (a := 5) [(2, 2), (3, 2), (6130957841, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6130957841
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas_certificate (a := 5) [(2, 1), (20939, 1), (220714482277, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_220714482277
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas_certificate (a := 11) [(2, 4), (3, 1), (8861, 1), (10608557, 1), (25353082741699, 1), (9243081088796207, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas_certificate (a := 43) [(2, 11), (3, 1), (5, 1), (7, 1), (13, 1), (31618624099079, 1), (1057372046781162536274034354686893329625329, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply lucas_certificate (a := 2) [(2, 1), (3, 2), (5, 1), (32363, 1), (44987, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply lucas_certificate (a := 2) [(2, 2), (13, 1), (131032285291, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_131032285291
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_2475397 : Nat.Prime 2475397 := by
  apply lucas_certificate (a := 5) [(2, 2), (3, 2), (7, 1), (11, 1), (19, 1), (47, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_99015881 : Nat.Prime 99015881 := by
  apply lucas_certificate (a := 3) [(2, 3), (5, 1), (2475397, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2475397
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

/-- Each odd divisor of a prime's successor divides that component at odd exponents. -/
lemma dvd_component_of_odd_exponent {p d e : ℕ} (he : Odd e) (hd : d ∣ p + 1) :
    d ∣ 1 + p ^ e := by
  have hfactor := he.nat_add_dvd_pow_add_pow p 1
  rw [one_pow] at hfactor
  simpa only [add_comm] using hd.trans hfactor

lemma odd_successor_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : Odd (n.factorization p))
    (hd : d.Coprime 2) (hnext : d ∣ p + 1) : d ∣ n :=
  component_dvd hn hp hpn hd (dvd_component_of_odd_exponent he hnext)

private theorem square_of_even_exponent {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpn : p ∣ n) (he : Even (n.factorization p)) : p ^ 2 ∣ n := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  obtain ⟨j, hj⟩ := he
  exact (hp.pow_dvd_iff_le_factorization hn).2 (by omega)

private abbrev largeFermatFactor : ℕ :=
  93461639715357977769163558199606896584051237541638188580280321

private abbrev smallerFactorWitnesses : Finset ℕ :=
  {1238926361552897, 206487726925483, 11621, 149, 5}

private abbrev largerFactorWitnesses : Finset ℕ :=
  {largeFermatFactor, 6813678835133, 99015881, 26489, 883, 13, 7}

/-- The smaller prime factor starts a chain that forces a square, ending at 5². -/
private theorem repeated_from_smaller_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hF : 2 ^ 256 + 1 ∣ 2 ^ n.factorization 2 + 1) :
    ∃ p ∈ smallerFactorWitnesses, p.Prime ∧ p ^ 2 ∣ n := by
  have hroot : 1238926361552897 ∣ n := component_dvd hn Nat.prime_two h2 (by decide) (by
    rw [add_comm]
    exact (by norm_num : 1238926361552897 ∣ 2 ^ 256 + 1).trans hF)
  by_cases hroot_even : Even (n.factorization 1238926361552897)
  · exact ⟨1238926361552897, by simp [smallerFactorWitnesses], prime_1238926361552897,
      square_of_even_exponent hn.2.ne' prime_1238926361552897 hroot hroot_even⟩
  have hnext : 206487726925483 ∣ n :=
    odd_successor_dvd hn prime_1238926361552897 hroot (Nat.not_even_iff_odd.mp hroot_even)
      (by decide) (by decide)
  by_cases hnext_even : Even (n.factorization 206487726925483)
  · exact ⟨206487726925483, by simp [smallerFactorWitnesses], prime_206487726925483,
      square_of_even_exponent hn.2.ne' prime_206487726925483 hnext hnext_even⟩
  have hsmall : 11621 ∣ n :=
    odd_successor_dvd hn prime_206487726925483 hnext (Nat.not_even_iff_odd.mp hnext_even)
      (by decide) (by decide)
  have hsmall_prime : Nat.Prime 11621 := by norm_num
  by_cases hsmall_even : Even (n.factorization 11621)
  · exact ⟨11621, by simp [smallerFactorWitnesses], hsmall_prime,
      square_of_even_exponent hn.2.ne' hsmall_prime hsmall hsmall_even⟩
  have h149 : 149 ∣ n :=
    odd_successor_dvd hn hsmall_prime hsmall (Nat.not_even_iff_odd.mp hsmall_even)
      (by decide) (by decide)
  have h149_prime : Nat.Prime 149 := by norm_num
  by_cases h149_even : Even (n.factorization 149)
  · exact ⟨149, by simp [smallerFactorWitnesses], h149_prime,
      square_of_even_exponent hn.2.ne' h149_prime h149 h149_even⟩
  exact ⟨5, by simp [smallerFactorWitnesses], by norm_num,
    odd_successor_dvd hn h149_prime h149 (Nat.not_even_iff_odd.mp h149_even)
      (by decide) (by decide)⟩

/-- The larger factor gives two components sharing a factor of 7,
unless an earlier prime in its chain already has a square divisor in n. -/
private theorem repeated_from_larger_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hF : 2 ^ 256 + 1 ∣ 2 ^ n.factorization 2 + 1) :
    ∃ p ∈ largerFactorWitnesses, p.Prime ∧ p ^ 2 ∣ n := by
  have hroot_prime : largeFermatFactor.Prime :=
    prime_93461639715357977769163558199606896584051237541638188580280321
  have hroot : largeFermatFactor ∣ n := component_dvd hn Nat.prime_two h2 (by decide) (by
    rw [add_comm]
    exact (by decide : largeFermatFactor ∣ 2 ^ 256 + 1).trans hF)
  by_cases hroot_even : Even (n.factorization largeFermatFactor)
  · exact ⟨largeFermatFactor, by simp [largerFactorWitnesses], hroot_prime,
      square_of_even_exponent hn.2.ne' hroot_prime hroot hroot_even⟩
  have hchild : 6813678835133 ∣ n :=
    odd_successor_dvd hn hroot_prime hroot (Nat.not_even_iff_odd.mp hroot_even)
      (by decide) (by decide)
  by_cases hchild_even : Even (n.factorization 6813678835133)
  · exact ⟨6813678835133, by simp [largerFactorWitnesses], prime_6813678835133,
      square_of_even_exponent hn.2.ne' prime_6813678835133 hchild hchild_even⟩
  have hmid : 99015881 ∣ n :=
    odd_successor_dvd hn prime_6813678835133 hchild (Nat.not_even_iff_odd.mp hchild_even)
      (by decide) (by decide)
  by_cases hmid_even : Even (n.factorization 99015881)
  · exact ⟨99015881, by simp [largerFactorWitnesses], prime_99015881,
      square_of_even_exponent hn.2.ne' prime_99015881 hmid hmid_even⟩
  have hmid_odd := Nat.not_even_iff_odd.mp hmid_even
  have htail : 26489 ∣ n :=
    odd_successor_dvd hn prime_99015881 hmid hmid_odd (by decide) (by decide)
  have htail_prime : Nat.Prime 26489 := by norm_num
  by_cases htail_even : Even (n.factorization 26489)
  · exact ⟨26489, by simp [largerFactorWitnesses], htail_prime,
      square_of_even_exponent hn.2.ne' htail_prime htail htail_even⟩
  have h883 : 883 ∣ n :=
    odd_successor_dvd hn htail_prime htail (Nat.not_even_iff_odd.mp htail_even)
      (by decide) (by decide)
  have h883_prime : Nat.Prime 883 := by norm_num
  by_cases h883_even : Even (n.factorization 883)
  · exact ⟨883, by simp [largerFactorWitnesses], h883_prime,
      square_of_even_exponent hn.2.ne' h883_prime h883 h883_even⟩
  have h13 : 13 ∣ n :=
    odd_successor_dvd hn h883_prime h883 (Nat.not_even_iff_odd.mp h883_even)
      (by decide) (by decide)
  have h13_prime : Nat.Prime 13 := by norm_num
  by_cases h13_even : Even (n.factorization 13)
  · exact ⟨13, by simp [largerFactorWitnesses], h13_prime,
      square_of_even_exponent hn.2.ne' h13_prime h13 h13_even⟩
  exact ⟨7, by simp [largerFactorWitnesses], by norm_num,
    two_components_square_dvd hn prime_99015881 h13_prime (by decide) hmid h13 (by decide)
      (dvd_component_of_odd_exponent hmid_odd (by decide))
      (dvd_component_of_odd_exponent (Nat.not_even_iff_odd.mp h13_even) (by decide))⟩

/-- A unitary perfect number in the eighth Fermat layer has two distinct repeated odd primes. -/
theorem two_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 512 = 256) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n := by
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hF := two_pow_add_one_dvd_of_odd_mul (d := 256) ha
  obtain ⟨p, hp_mem, hp, hp_sq⟩ := repeated_from_smaller_factor hn h2 hF
  obtain ⟨q, hq_mem, hq, hq_sq⟩ := repeated_from_larger_factor hn h2 hF
  have hp_two : p ≠ 2 := by
    rintro rfl
    simp [smallerFactorWitnesses] at hp_mem
  have hq_two : q ≠ 2 := by
    rintro rfl
    simp [largerFactorWitnesses, largeFermatFactor] at hq_mem
  have hpq : p ≠ q := by
    rintro rfl
    simp only [smallerFactorWitnesses, Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [largerFactorWitnesses, largeFermatFactor] at hq_mem
  exact ⟨p, q, hp, hq, hp_two, hq_two, hpq, hp_sq, hq_sq⟩

end OMA.FermatEighthLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4.H3 := by
  refine ⟨0, fun n hn hkernel _ _ _ _ _ _ _ _ ha => ?_⟩
  have ha' : n.factorization 2 % 512 = 256 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using ha
  obtain ⟨p, q, hp, hq, hp_two, hq_two, hpq, hp_sq, hq_sq⟩ :=
    OMA.FermatEighthLayer.two_repeated_odd_primes hn ha'
  exact (hpq (((hkernel p).mp ⟨hp, hp_two, hp_sq⟩).trans
    ((hkernel q).mp ⟨hq, hq_two, hq_sq⟩).symm)).elim
