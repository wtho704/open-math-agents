import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4
import Mathlib

/-!
# Fermat layer exclusions at 3-adic exponent eleven

Each case uses the exact balance equation for unitary divisors and explicit
prime-power divisibilities. This covers layers 9 to 32 except 20 and 24. The known Lucas data comes from the project
reduction by @asher-lanzone at ee294cc191706b2045ced116b0860113161a8e9b.
-/

namespace OMA.FurtherFermatLayers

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

private theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas_certificate (a := 3) [(2, 16), (37, 1)] (by decide)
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

private theorem prime_6487031809 : Nat.Prime 6487031809 := by
  apply lucas_certificate (a := 7) [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)] (by decide)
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

private theorem prime_974849 : Nat.Prime 974849 := by
  apply lucas_certificate (a := 3) [(2, 13), (7, 1), (17, 1)] (by decide)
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

private theorem prime_26017793 : Nat.Prime 26017793 := by
  apply lucas_certificate (a := 3) [(2, 16), (397, 1)] (by decide)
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

private theorem prime_1001017 : Nat.Prime 1001017 := by
  apply lucas_certificate (a := 7) [(2, 3), (3, 2), (13903, 1)] (by decide)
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

private theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  apply lucas_certificate (a := 17) [(2, 1), (13, 1), (73, 1), (563, 1), (1001017, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1001017
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  apply lucas_certificate (a := 3) [(2, 17), (19, 1), (1069660739759, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1069660739759
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_553309 : Nat.Prime 553309 := by
  apply lucas_certificate (a := 6) [(2, 2), (3, 1), (7, 2), (941, 1)] (by decide)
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

private theorem prime_9959563 : Nat.Prime 9959563 := by
  apply lucas_certificate (a := 2) [(2, 1), (3, 2), (553309, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_553309
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_518411 : Nat.Prime 518411 := by
  apply lucas_certificate (a := 2) [(2, 1), (5, 1), (47, 1), (1103, 1)] (by decide)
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

private theorem prime_2937316727 : Nat.Prime 2937316727 := by
  apply lucas_certificate (a := 5) [(2, 1), (2833, 1), (518411, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_518411
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  apply lucas_certificate (a := 2) [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2937316727
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_5613799 : Nat.Prime 5613799 := by
  apply lucas_certificate (a := 15) [(2, 1), (3, 1), (179, 1), (5227, 1)] (by decide)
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

private theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  apply lucas_certificate (a := 2) [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5613799
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply lucas_certificate (a := 10) [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_643620696810643
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply lucas_certificate (a := 5) [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_9959563
    · exact prime_761145015334071629
    · exact prime_8717008205877092841673
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_13695667 : Nat.Prime 13695667 := by
  apply lucas_certificate (a := 3) [(2, 1), (3, 1), (193, 1), (11827, 1)] (by decide)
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

private theorem prime_2976733 : Nat.Prime 2976733 := by
  apply lucas_certificate (a := 13) [(2, 2), (3, 2), (11, 1), (7517, 1)] (by decide)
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

private theorem prime_5209282751 : Nat.Prime 5209282751 := by
  apply lucas_certificate (a := 7) [(2, 1), (5, 3), (7, 1), (2976733, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2976733
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_78068824171447136188657471 : Nat.Prime 78068824171447136188657471 := by
  apply lucas_certificate (a := 3) [(2, 1), (3, 1), (5, 1), (13, 1), (109, 1), (25741, 1), (13695667, 1), (5209282751, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13695667
    · exact prime_5209282751
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_68244480929 : Nat.Prime 68244480929 := by
  apply lucas_certificate (a := 3) [(2, 5), (13, 1), (103, 1), (643, 1), (2477, 1)] (by decide)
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

private theorem prime_1214251009 : Nat.Prime 1214251009 := by
  apply lucas_certificate (a := 7) [(2, 21), (3, 1), (193, 1)] (by decide)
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

private theorem prime_825753601 : Nat.Prime 825753601 := by
  apply lucas_certificate (a := 23) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide)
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

private theorem prime_3653777 : Nat.Prime 3653777 := by
  apply lucas_certificate (a := 3) [(2, 4), (7, 1), (17, 1), (19, 1), (101, 1)] (by decide)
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

private theorem prime_2821517 : Nat.Prime 2821517 := by
  apply lucas_certificate (a := 2) [(2, 2), (449, 1), (1571, 1)] (by decide)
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

private theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  apply lucas_certificate (a := 5) [(2, 19), (3, 1), (7, 1), (2821517, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2821517
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_13631489 : Nat.Prime 13631489 := by
  apply lucas_certificate (a := 15) [(2, 20), (13, 1)] (by decide)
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

private theorem prime_646730219521 : Nat.Prime 646730219521 := by
  apply lucas_certificate (a := 93) [(2, 21), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide)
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

private theorem prime_323365109761 : Nat.Prime 323365109761 := by
  apply lucas_certificate (a := 23) [(2, 20), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide)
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

private theorem prime_161682554881 : Nat.Prime 161682554881 := by
  apply lucas_certificate (a := 31) [(2, 19), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1)] (by decide)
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

private theorem simple_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hd : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hnotsq : ¬ p ^ 2 ∣ n := fun h => hp3 (hkernel p hp hp2 h)
  have hnlt : ¬ 2 ≤ n.factorization p :=
    fun h => hnotsq ((hp.pow_dvd_iff_le_factorization hn.2.ne').2 h)
  omega

private theorem force_successor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpn : p ∣ n)
    (hd2 : d.Coprime 2) (hd : d ∣ p + 1) : d ∣ n := by
  apply component_dvd hn hp hpn hd2
  simpa [simple_exponent hn hkernel hp hp2 hp3 hpn, add_comm] using hd

private theorem force_from_three {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : n.factorization 3 = 11) (hd2 : d.Coprime 2) (hd : d ∣ 3 ^ 11 + 1) : d ∣ n := by
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  apply component_dvd hn Nat.prime_three h3 hd2
  simpa only [he, add_comm] using hd

private theorem forbid_two_successors {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hp : p.Prime) (hq : q.Prime) (hd : d.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp3 : p ≠ 3) (hq3 : q ≠ 3)
    (hd2 : d ≠ 2) (hd3 : d ≠ 3) (hcop : d.Coprime 2) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) (hdp : d ∣ p + 1) (hdq : d ∣ q + 1) :
    False := by
  apply hd3
  apply hkernel d hd hd2
  apply two_components_square_dvd hn hp hq hpq hpn hqn hcop
  · simpa [simple_exponent hn hkernel hp hp2 hp3 hpn, add_comm] using hdp
  · simpa [simple_exponent hn hkernel hq hq2 hq3 hqn, add_comm] using hdq

private theorem forbid_three_and_successor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hthree : n.factorization 3 = 11) (hp : p.Prime) (hd : d.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hd2 : d ≠ 2) (hd3 : d ≠ 3)
    (hcop : d.Coprime 2) (hpn : p ∣ n) (hdp : d ∣ p + 1) (hd33 : d ∣ 3 ^ 11 + 1) :
    False := by
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  apply hd3
  apply hkernel d hd hd2
  apply two_components_square_dvd hn hp Nat.prime_three hp3 hpn h3n hcop
  · simpa [simple_exponent hn hkernel hp hp2 hp3 hpn, add_comm] using hdp
  · simpa only [hthree, add_comm] using hd33

private theorem forbid_successor_square {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hp : p.Prime) (hd : d.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hd2 : d ≠ 2) (hd3 : d ≠ 3) (hcop : (d ^ 2).Coprime 2) (hpn : p ∣ n)
    (hdsq : d ^ 2 ∣ p + 1) : False :=
  hd3 (hkernel d hd hd2 (force_successor hn hkernel hp hp2 hp3 hpn hcop hdsq))

private theorem fermat_dvd_of_modular_zero {p d : ℕ} (h : (2 : ZMod p) ^ d + 1 = 0) :
    p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  exact h

private theorem fermat_root {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 0 < d) (ha : n.factorization 2 % (2 * d) = d) (hp2 : p.Coprime 2)
    (hfactor : p ∣ 2 ^ d + 1) : p ∣ n := by
  have hle : d ≤ n.factorization 2 := by simpa only [ha] using Nat.mod_le (n.factorization 2) (2*d)
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (hd.trans_le hle).ne'
  apply component_dvd hn Nat.prime_two h2n hp2
  simpa only [add_comm] using hfactor.trans (two_pow_add_one_dvd_of_odd_mul ha)

/-- If 3 is the only repeated odd prime and has exponent eleven, none of the
Fermat layers nine through nineteen is possible. -/
theorem exclude_layers_nine_to_nineteen {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hthree : n.factorization 3 = 11) (hk : 9 ≤ k) (hk' : k ≤ 19)
    (ha : n.factorization 2 % 2 ^ (k + 1) = 2 ^ k) : False := by
  have h67 : 67 ∣ n := force_from_three hn hthree (by decide) (by decide)
  have h661 : 661 ∣ n := force_from_three hn hthree (by decide) (by decide)
  have h331 : 331 ∣ n := force_successor hn hkernel (by norm_num : Nat.Prime 661)
    (by decide) (by decide) h661 (by decide) (by decide)
  have h83 : 83 ∣ n := force_successor hn hkernel (by norm_num : Nat.Prime 331)
    (by decide) (by decide) h331 (by decide) (by decide)
  interval_cases k
  · have hroot : 2424833 ∣ n :=
      fermat_root hn (d := 512) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 1259 ∣ n :=
      force_successor hn hkernel prime_2424833
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 1259) (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hnext h83 (by decide) (by decide)
  · have hroot : 6487031809 ∣ n :=
      fermat_root hn (d := 1024) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    exact forbid_two_successors hn hkernel prime_6487031809 (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hroot h83 (by decide) (by decide)
  · have hroot : 974849 ∣ n :=
      fermat_root hn (d := 2048) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    exact forbid_successor_square hn hkernel prime_974849 (by norm_num : Nat.Prime 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) hroot (by decide)
  · have hroot : 26017793 ∣ n :=
      fermat_root hn (d := 4096) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 43801 ∣ n :=
      force_successor hn hkernel prime_26017793
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_successor_square hn hkernel (by norm_num : Nat.Prime 43801) (by norm_num : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) hnext (by decide)
  · have hroot : 2663848877152141313 ∣ n :=
      fermat_root hn (d := 8192) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    exact forbid_two_successors hn hkernel prime_2663848877152141313 (by norm_num : Nat.Prime 331)
      (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hroot h331 (by decide) (by decide)
  · have hroot : 116928085873074369829035993834596371340386703423373313 ∣ n :=
      fermat_root hn (d := 16384) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 78068824171447136188657471 ∣ n :=
      force_successor hn hkernel prime_116928085873074369829035993834596371340386703423373313
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 68244480929 ∣ n :=
      force_successor hn hkernel prime_78068824171447136188657471
        (by decide) (by decide) hnext (by decide) (by decide)
    have hfinal : 72421 ∣ n :=
      force_successor hn hkernel prime_68244480929
        (by decide) (by decide) hmid (by decide) (by decide)
    exact forbid_successor_square hn hkernel (by norm_num : Nat.Prime 72421) (by norm_num : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) hfinal (by decide)
  · have hroot : 1214251009 ∣ n :=
      fermat_root hn (d := 32768) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    exact forbid_two_successors hn hkernel prime_1214251009 (by norm_num : Nat.Prime 67)
      (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hroot h67 (by decide) (by decide)
  · have hroot : 825753601 ∣ n :=
      fermat_root hn (d := 65536) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 3653777 ∣ n :=
      force_successor hn hkernel prime_825753601
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 149 ∣ n :=
      force_successor hn hkernel prime_3653777
        (by decide) (by decide) hnext (by decide) (by decide)
    exact forbid_successor_square hn hkernel (by norm_num : Nat.Prime 149) (by norm_num : Nat.Prime 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmid (by decide)
  · have hroot : 31065037602817 ∣ n :=
      fermat_root hn (d := 131072) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    exact forbid_three_and_successor hn hkernel hthree prime_31065037602817 (by norm_num : Nat.Prime 67)
      (by decide) (by decide) (by decide) (by decide) (by decide) hroot (by decide) (by decide)
  · have hroot : 13631489 ∣ n :=
      fermat_root hn (d := 262144) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 16829 ∣ n :=
      force_successor hn hkernel prime_13631489
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 16829) prime_13631489
      (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hnext hroot (by decide) (by decide)
  · have hroot : 646730219521 ∣ n :=
      fermat_root hn (d := 524288) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 323365109761 ∣ n :=
      force_successor hn hkernel prime_646730219521
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 161682554881 ∣ n :=
      force_successor hn hkernel prime_323365109761
        (by decide) (by decide) hnext (by decide) (by decide)
    have hfinal : 149 ∣ n :=
      force_successor hn hkernel prime_161682554881
        (by decide) (by decide) hmid (by decide) (by decide)
    exact forbid_successor_square hn hkernel (by norm_num : Nat.Prime 149) (by norm_num : Nat.Prime 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) hfinal (by decide)

private theorem double_dvd {a d : ℕ} (hd : 0 < d) (h : d ∣ a) (hbad : a % (2 * d) ≠ d) :
    2 * d ∣ a := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hbad
    have he : a = d + 2 * d * v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  apply lucas_certificate (a := 3) [(2, 23), (503, 1), (1063, 1)] (by decide)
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

private theorem prime_2252461 : Nat.Prime 2252461 := by
  apply lucas_certificate (a := 2) [(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (173, 1)] (by decide)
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

private theorem prime_52795084261 : Nat.Prime 52795084261 := by
  apply lucas_certificate (a := 11) [(2, 2), (3, 1), (5, 1), (15377, 1), (57223, 1)] (by decide)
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

private theorem prime_295319 : Nat.Prime 295319 := by
  apply lucas_certificate (a := 13) [(2, 1), (149, 1), (991, 1)] (by decide)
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

private theorem prime_1045429261 : Nat.Prime 1045429261 := by
  apply lucas_certificate (a := 6) [(2, 2), (3, 1), (5, 1), (59, 1), (295319, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_295319
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  apply lucas_certificate (a := 3) [(2, 24), (31, 1), (2252461, 1), (52795084261, 1), (1045429261, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2252461
    · exact prime_52795084261
    · exact prime_1045429261
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_16149761 : Nat.Prime 16149761 := by
  apply lucas_certificate (a := 6) [(2, 8), (5, 1), (11, 1), (31, 1), (37, 1)] (by decide)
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

private theorem prime_167772161 : Nat.Prime 167772161 := by
  apply lucas_certificate (a := 3) [(2, 25), (5, 1)] (by decide)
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

private theorem prime_291271 : Nat.Prime 291271 := by
  apply lucas_certificate (a := 15) [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (73, 1)] (by decide)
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

private theorem prime_3495253 : Nat.Prime 3495253 := by
  apply lucas_certificate (a := 2) [(2, 2), (3, 1), (291271, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_291271
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_13981013 : Nat.Prime 13981013 := by
  apply lucas_certificate (a := 2) [(2, 2), (3495253, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_3495253
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_27962027 : Nat.Prime 27962027 := by
  apply lucas_certificate (a := 2) [(2, 1), (13981013, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_13981013
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_204393464266227713 : Nat.Prime 204393464266227713 := by
  apply lucas_certificate (a := 3) [(2, 27), (7, 2), (131, 2), (1811, 1)] (by decide)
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

private theorem prime_76861124116481 : Nat.Prime 76861124116481 := by
  apply lucas_certificate (a := 7) [(2, 29), (5, 1), (11, 1), (19, 1), (137, 1)] (by decide)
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

private theorem prime_27536591 : Nat.Prime 27536591 := by
  apply lucas_certificate (a := 11) [(2, 1), (5, 1), (431, 1), (6389, 1)] (by decide)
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

private theorem prime_12810187352747 : Nat.Prime 12810187352747 := by
  apply lucas_certificate (a := 2) [(2, 1), (7, 2), (47, 1), (101, 1), (27536591, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_27536591
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_4789471 : Nat.Prime 4789471 := by
  apply lucas_certificate (a := 6) [(2, 1), (3, 1), (5, 1), (7, 1), (22807, 1)] (by decide)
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

private theorem prime_2404314443 : Nat.Prime 2404314443 := by
  apply lucas_certificate (a := 2) [(2, 1), (251, 1), (4789471, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4789471
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_28851773317 : Nat.Prime 28851773317 := by
  apply lucas_certificate (a := 5) [(2, 2), (3, 1), (2404314443, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2404314443
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_14425886659 : Nat.Prime 14425886659 := by
  apply lucas_certificate (a := 2) [(2, 1), (3, 1), (2404314443, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2404314443
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_151413703311361 : Nat.Prime 151413703311361 := by
  apply lucas_certificate (a := 33) [(2, 30), (3, 1), (5, 1), (7, 1), (17, 1), (79, 1)] (by decide)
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

private theorem prime_274069 : Nat.Prime 274069 := by
  apply lucas_certificate (a := 2) [(2, 2), (3, 2), (23, 1), (331, 1)] (by decide)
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

private theorem prime_9318347 : Nat.Prime 9318347 := by
  apply lucas_certificate (a := 2) [(2, 1), (17, 1), (274069, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_274069
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  apply lucas_certificate (a := 11) [(2, 36), (31, 1), (89, 1), (9318347, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9318347
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_2405286912458753 : Nat.Prime 2405286912458753 := by
  apply lucas_certificate (a := 3) [(2, 31), (7, 1), (53, 1), (3019, 1)] (by decide)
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

private theorem prime_38222840587 : Nat.Prime 38222840587 := by
  apply lucas_certificate (a := 3) [(2, 1), (3, 1), (7, 1), (67, 1), (439, 1), (30941, 1)] (by decide)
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

private theorem prime_133627050692153 : Nat.Prime 133627050692153 := by
  apply lucas_certificate (a := 3) [(2, 3), (19, 1), (23, 1), (38222840587, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_38222840587
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_1095981164658689 : Nat.Prime 1095981164658689 := by
  apply lucas_certificate (a := 3) [(2, 33), (7, 1), (11, 1), (1657, 1)] (by decide)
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

private theorem prime_516159053 : Nat.Prime 516159053 := by
  apply lucas_certificate (a := 2) [(2, 2), (29, 1), (31, 1), (143537, 1)] (by decide)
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

private theorem prime_1032318107 : Nat.Prime 1032318107 := by
  apply lucas_certificate (a := 2) [(2, 1), (516159053, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_516159053
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_536699 : Nat.Prime 536699 := by
  apply lucas_certificate (a := 2) [(2, 1), (149, 1), (1801, 1)] (by decide)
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

private theorem prime_140091319777 : Nat.Prime 140091319777 := by
  apply lucas_certificate (a := 10) [(2, 5), (3, 1), (2719, 1), (536699, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_536699
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  apply lucas_certificate (a := 5) [(2, 33), (3, 1), (13, 1), (140091319777, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_140091319777
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

private theorem prime_25409026523137 : Nat.Prime 25409026523137 := by
  apply lucas_certificate (a := 5) [(2, 34), (3, 1), (17, 1), (29, 1)] (by decide)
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

private theorem prime_12704513261569 : Nat.Prime 12704513261569 := by
  apply lucas_certificate (a := 11) [(2, 33), (3, 1), (17, 1), (29, 1)] (by decide)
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

theorem exclude_layers_twenty_one_to_twenty_three {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hthree : n.factorization 3 = 11) (hk : 21 ≤ k) (hk' : k ≤ 23)
    (ha : n.factorization 2 % 2 ^ (k + 1) = 2 ^ k) : False := by
  have h67 : 67 ∣ n := force_from_three hn hthree (by decide) (by decide)
  have h661 : 661 ∣ n := force_from_three hn hthree (by decide) (by decide)
  have h331 : 331 ∣ n := force_successor hn hkernel (by norm_num : Nat.Prime 661)
    (by decide) (by decide) h661 (by decide) (by decide)
  have h83 : 83 ∣ n := force_successor hn hkernel (by norm_num : Nat.Prime 331)
    (by decide) (by decide) h331 (by decide) (by decide)
  interval_cases k
  · have hroot : 4485296422913 ∣ n :=
      fermat_root hn (d := 2097152) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 10487 ∣ n :=
      force_successor hn hkernel prime_4485296422913
        (by decide) (by decide) hroot (by decide) (by decide)
    have hnext₂ : 81281 ∣ n :=
      force_successor hn hkernel prime_4485296422913
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 10487) (by norm_num : Nat.Prime 81281)
      (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hnext hnext₂ (by decide) (by decide)
  · have hroot : 64658705994591851009055774868504577 ∣ n :=
      fermat_root hn (d := 4194304) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 16149761 ∣ n :=
      force_successor hn hkernel prime_64658705994591851009055774868504577
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_two_successors hn hkernel prime_16149761 (by norm_num : Nat.Prime 67)
      (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hnext h67 (by decide) (by decide)
  · have hroot : 167772161 ∣ n :=
      fermat_root hn (d := 8388608) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 27962027 ∣ n :=
      force_successor hn hkernel prime_167772161
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 103 ∣ n :=
      force_successor hn hkernel prime_27962027
        (by decide) (by decide) hnext (by decide) (by decide)
    have hfinal : 13 ∣ n :=
      force_successor hn hkernel (by norm_num : Nat.Prime 103)
        (by decide) (by decide) hmid (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 13) (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hfinal h83 (by decide) (by decide)

theorem exclude_layers_twenty_five_to_thirty_two {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hthree : n.factorization 3 = 11) (hk : 25 ≤ k) (hk' : k ≤ 32)
    (ha : n.factorization 2 % 2 ^ (k + 1) = 2 ^ k) : False := by
  have h67 : 67 ∣ n := force_from_three hn hthree (by decide) (by decide)
  have h661 : 661 ∣ n := force_from_three hn hthree (by decide) (by decide)
  have h331 : 331 ∣ n := force_successor hn hkernel (by norm_num : Nat.Prime 661)
    (by decide) (by decide) h661 (by decide) (by decide)
  have h83 : 83 ∣ n := force_successor hn hkernel (by norm_num : Nat.Prime 331)
    (by decide) (by decide) h331 (by decide) (by decide)
  interval_cases k
  · have hroot : 204393464266227713 ∣ n :=
      fermat_root hn (d := 33554432) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 293 ∣ n :=
      force_successor hn hkernel prime_204393464266227713
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_successor_square hn hkernel (by norm_num : Nat.Prime 293) (by norm_num : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) hnext (by decide)
  · have hroot : 76861124116481 ∣ n :=
      fermat_root hn (d := 67108864) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 12810187352747 ∣ n :=
      force_successor hn hkernel prime_76861124116481
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 37 ∣ n :=
      force_successor hn hkernel prime_12810187352747
        (by decide) (by decide) hnext (by decide) (by decide)
    have hfinal : 19 ∣ n :=
      force_successor hn hkernel (by norm_num : Nat.Prime 37)
        (by decide) (by decide) hmid (by decide) (by decide)
    have hmid₂ : 28851773317 ∣ n :=
      force_successor hn hkernel prime_12810187352747
        (by decide) (by decide) hnext (by decide) (by decide)
    have hfinal₂ : 14425886659 ∣ n :=
      force_successor hn hkernel prime_28851773317
        (by decide) (by decide) hmid₂ (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 19) prime_14425886659
      (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hfinal hfinal₂ (by decide) (by decide)
  · have hroot : 151413703311361 ∣ n :=
      fermat_root hn (d := 134217728) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 251 ∣ n :=
      force_successor hn hkernel prime_151413703311361
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 251) (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hnext h83 (by decide) (by decide)
  · have hroot : 1766730974551267606529 ∣ n :=
      fermat_root hn (d := 268435456) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 139 ∣ n :=
      force_successor hn hkernel prime_1766730974551267606529
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 139) prime_1766730974551267606529
      (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hnext hroot (by decide) (by decide)
  · have hroot : 2405286912458753 ∣ n :=
      fermat_root hn (d := 536870912) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 133627050692153 ∣ n :=
      force_successor hn hkernel prime_2405286912458753
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 199 ∣ n :=
      force_successor hn hkernel prime_133627050692153
        (by decide) (by decide) hnext (by decide) (by decide)
    exact forbid_successor_square hn hkernel (by norm_num : Nat.Prime 199) (by norm_num : Nat.Prime 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmid (by decide)
  · have hroot : 1095981164658689 ∣ n :=
      fermat_root hn (d := 1073741824) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 1032318107 ∣ n :=
      force_successor hn hkernel prime_1095981164658689
        (by decide) (by decide) hroot (by decide) (by decide)
    exact forbid_successor_square hn hkernel prime_1032318107 (by norm_num : Nat.Prime 23)
      (by decide) (by decide) (by decide) (by decide) (by decide) hnext (by decide)
  · have hroot : 46931635677864055013377 ∣ n :=
      fermat_root hn (d := 2147483648) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    exact forbid_two_successors hn hkernel prime_46931635677864055013377 (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hroot h83 (by decide) (by decide)
  · have hroot : 25409026523137 ∣ n :=
      fermat_root hn (d := 4294967296) (by decide) ha (by decide)
        (fermat_dvd_of_modular_zero (by reduce_mod_char))
    have hnext : 12704513261569 ∣ n :=
      force_successor hn hkernel prime_25409026523137
        (by decide) (by decide) hroot (by decide) (by decide)
    have hmid : 13 ∣ n :=
      force_successor hn hkernel prime_12704513261569
        (by decide) (by decide) hnext (by decide) (by decide)
    exact forbid_two_successors hn hkernel (by norm_num : Nat.Prime 13) (by norm_num : Nat.Prime 83)
      (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hmid h83 (by decide) (by decide)

private theorem lift_through_excluded_layers {a start count : ℕ}
    (hstart : 2 ^ start ∣ a)
    (hexclude : ∀ j < count, a % 2 ^ (start + j + 1) ≠ 2 ^ (start + j)) :
    2 ^ (start + count) ∣ a := by
  have ht : ∀ j ≤ count, 2 ^ (start + j) ∣ a := by
    intro j
    induction j with
    | zero => intro _; exact hstart
    | succ j ih =>
      intro hj
      rw [show start + (j + 1) = (start + j) + 1 by omega, pow_succ, mul_comm]
      apply double_dvd (by positivity) (ih (by omega))
      simpa only [pow_succ, Nat.mul_comm] using hexclude j (by omega)
  exact ht count (by omega)

/-- With 3 as the only repeated odd prime and exponent eleven, 512 divisibility
of v₂(n) leaves only layers twenty, twenty-four, and thirty-three or higher. -/
theorem remaining_exponent_cases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hkernel : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hthree : n.factorization 3 = 11) (ha : 512 ∣ n.factorization 2) :
    n.factorization 2 % 2 ^ 21 = 2 ^ 20 ∨
      n.factorization 2 % 2 ^ 25 = 2 ^ 24 ∨ 2 ^ 33 ∣ n.factorization 2 := by
  have h20 : 2 ^ 20 ∣ n.factorization 2 := by
    apply lift_through_excluded_layers (start := 9) (count := 11) ha
    intro j hj
    exact exclude_layers_nine_to_nineteen hn hkernel hthree (k := 9 + j)
      (by omega) (by omega)
  by_cases hlayer20 : n.factorization 2 % 2 ^ 21 = 2 ^ 20
  · exact Or.inl hlayer20
  have h21 : 2 ^ 21 ∣ n.factorization 2 :=
    double_dvd (by norm_num) h20 hlayer20
  have h24 : 2 ^ 24 ∣ n.factorization 2 := by
    apply lift_through_excluded_layers (start := 21) (count := 3) h21
    intro j hj
    exact exclude_layers_twenty_one_to_twenty_three hn hkernel hthree (k := 21 + j)
      (by omega) (by omega)
  by_cases hlayer24 : n.factorization 2 % 2 ^ 25 = 2 ^ 24
  · exact Or.inr (Or.inl hlayer24)
  have h25 : 2 ^ 25 ∣ n.factorization 2 :=
    double_dvd (by norm_num) h24 hlayer24
  refine Or.inr (Or.inr ?_)
  apply lift_through_excluded_layers (start := 25) (count := 8) h25
  intro j hj
  exact exclude_layers_twenty_five_to_thirty_two hn hkernel hthree (k := 25 + j)
    (by omega) (by omega)

end OMA.FurtherFermatLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4_H1_R1

/-- Bound the exponents in layer twenty. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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

    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 → padicValNat 2 n ≤ A

/-- Bound the exponents in layer twenty-four. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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

    padicValNat 2 n % 2 ^ 25 = 2 ^ 24 → padicValNat 2 n ≤ A

/-- Bound the exponents in layers thirty-three and above. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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

    2 ^ 33 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hkernel hthree hs₁ hs₂ hs₃ hfive hsize hs₄ _ h512
  have h512div : 512 ∣ n.factorization 2 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.factorization_def n Nat.prime_two] using h512
  have hcases := OMA.FurtherFermatLayers.remaining_exponent_cases hn
    (fun p hp h₂ hsq => (hkernel p).mp ⟨hp, h₂, hsq⟩) hthree h512div
  rw [Nat.factorization_def n Nat.prime_two] at hcases
  rcases hcases with h20 | h24 | h33
  · exact (hA n hn hkernel hthree hs₁ hs₂ hs₃ hfive hsize hs₄ h20).trans
      (le_max_left A (max B C))
  · exact (hB n hn hkernel hthree hs₁ hs₂ hs₃ hfive hsize hs₄ h24).trans
      ((le_max_left B C).trans (le_max_right A (max B C)))
  · exact (hC n hn hkernel hthree hs₁ hs₂ hs₃ hfive hsize hs₄ h33).trans
      ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4_H1_R1
