import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4
import Mathlib

/-!
# The seventh Fermat layer for unitary perfect numbers

If v₂(n) is an odd multiple of 128, the prime 5704689200685129054721
is forced into n. Its successor forces 407477800048937789623, whose
successor forces 71699. Unless one of these primes is repeated, 5²
divides n because 71699 + 1 = 71700. The other prime factor of the
Fermat number independently forces a repeated prime from a disjoint set.

The Lucas certificates are adapted from @jaredsaintaubin’s merged reduction
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R2`.
-/

namespace OMA.FermatSeventhLayer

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

lemma prime_933019 : Nat.Prime 933019 := by
  apply lucas_certificate (a := 3) [(2,1), (3,1), (23,1), (6761,1)] (by decide)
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
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_1677019 : Nat.Prime 1677019 := by
  apply lucas_certificate (a := 2) [(2,1), (3,1), (7,1), (39929,1)] (by decide)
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
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_certificate (a := 2) [(2,2), (7,1), (139,1), (1783,1)] (by decide)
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
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_certificate (a := 3) [(2,3), (6939437,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_6939437
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_certificate (a := 2) [(2,1), (3,1), (2203,1), (55515497,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_55515497
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  apply lucas_certificate (a := 5) [(2,3), (3,1), (17,1), (509,1), (1677019,1), (933019,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1677019
    · exact prime_933019
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  apply lucas_certificate (a := 3) [(2,1), (3,1), (11,1), (19,1), (324942424281449593,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_324942424281449593
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_certificate (a := 21) [(2,9), (3,5), (5,1), (12497,1), (733803839347,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_733803839347
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

/-- An odd divisor of any component in the unitary divisor sum divides the number. -/
lemma component_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hodd : d.Coprime 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem)
  rw [prod_eq_two_mul hn] at hprod
  exact hodd.dvd_of_dvd_mul_left hprod

lemma simple_exponent {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  have hnot : ¬ 2 ≤ n.factorization p :=
    fun he => hpsq ((hp.pow_dvd_iff_le_factorization hn).2 he)
  omega

lemma simple_successor_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hsimple : ¬ p ^ 2 ∣ n) (hodd : d.Coprime 2)
    (hd : d ∣ p + 1) : d ∣ n := by
  have he := simple_exponent hn.2.ne' hp hpn hsimple
  exact component_dvd hn hp hpn hodd (by simpa [he, add_comm] using hd)

/-- The Fermat factor chain forces a repeated prime for every exponent in this class. -/
theorem repeated_prime_from_second_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 256 = 128) :
    5704689200685129054721 ^ 2 ∣ n ∨ 407477800048937789623 ^ 2 ∣ n ∨
      71699 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n := by
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hfermat := two_pow_add_one_dvd_of_odd_mul (d := 128) ha
  have hroot : 5704689200685129054721 ∣ n := component_dvd hn Nat.prime_two h2n
    (by decide) (by
      rw [add_comm]
      exact (by norm_num : 5704689200685129054721 ∣ 2 ^ 128 + 1).trans hfermat)
  by_cases hroot2 : 5704689200685129054721 ^ 2 ∣ n
  · exact Or.inl hroot2
  have hnext : 407477800048937789623 ∣ n :=
    simple_successor_dvd hn prime_5704689200685129054721 hroot hroot2 (by decide) (by decide)
  by_cases hnext2 : 407477800048937789623 ^ 2 ∣ n
  · exact Or.inr (Or.inl hnext2)
  have hsmall : 71699 ∣ n :=
    simple_successor_dvd hn prime_407477800048937789623 hnext hnext2 (by decide) (by decide)
  by_cases hsmall2 : 71699 ^ 2 ∣ n
  · exact Or.inr (Or.inr (Or.inl hsmall2))
  exact Or.inr (Or.inr (Or.inr
    (simple_successor_dvd hn (by norm_num : Nat.Prime 71699) hsmall hsmall2
      (by decide) (by decide : 5 ^ 2 ∣ 71699 + 1))))


lemma prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_certificate (a := 2) [(2,2), (3,2), (52673,1)] (by decide)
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
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_certificate (a := 6) [(2,1), (3,3), (181,1), (1896229,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1896229
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_certificate (a := 2) [(2,1), (7,1), (449,1), (18533742247,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_18533742247
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_certificate (a := 3) [(2,9), (116503103764643,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime_116503103764643
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

lemma prime_13562889751591 : Nat.Prime 13562889751591 := by
  apply lucas_certificate (a := 6) [(2, 1), (3, 1), (5, 1), (503, 1), (57457, 1), (15643, 1)]
    (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]; reduce_mod_char; decide)

/-- Divisibility of two different components multiplies in the unitary divisor sum. -/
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

/-- The other Fermat factor forces a repeated prime through two independent contributions of 23. -/
theorem repeated_prime_from_first_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 256 = 128) :
    ∃ p ∈ ({59649589127497217, 733, 367, 13562889751591, 1440437, 240073, 23} : Finset ℕ),
      p.Prime ∧ p ^ 2 ∣ n := by
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hfermat := two_pow_add_one_dvd_of_odd_mul (d := 128) ha
  have hroot : 59649589127497217 ∣ n := component_dvd hn Nat.prime_two h2n
    (by decide) (by
      rw [add_comm]
      exact (by norm_num : 59649589127497217 ∣ 2 ^ 128 + 1).trans hfermat)
  by_cases hroot2 : 59649589127497217 ^ 2 ∣ n
  · exact ⟨_, by simp, prime_59649589127497217, hroot2⟩
  have h733 : 733 ∣ n :=
    simple_successor_dvd hn prime_59649589127497217 hroot hroot2 (by decide) (by decide)
  by_cases h733₂ : 733 ^ 2 ∣ n
  · exact ⟨_, by simp, by norm_num, h733₂⟩
  have h367 : 367 ∣ n :=
    simple_successor_dvd hn (by norm_num : Nat.Prime 733) h733 h733₂ (by decide) (by decide)
  by_cases h367₂ : 367 ^ 2 ∣ n
  · exact ⟨_, by simp, by norm_num, h367₂⟩
  have hlarge : 13562889751591 ∣ n :=
    simple_successor_dvd hn prime_59649589127497217 hroot hroot2 (by decide) (by decide)
  by_cases hlarge2 : 13562889751591 ^ 2 ∣ n
  · exact ⟨_, by simp, prime_13562889751591, hlarge2⟩
  have hmid : 1440437 ∣ n :=
    simple_successor_dvd hn prime_13562889751591 hlarge hlarge2 (by decide) (by decide)
  by_cases hmid2 : 1440437 ^ 2 ∣ n
  · exact ⟨_, by simp, by norm_num, hmid2⟩
  have hshort : 240073 ∣ n :=
    simple_successor_dvd hn (by norm_num : Nat.Prime 1440437) hmid hmid2 (by decide) (by decide)
  by_cases hshort2 : 240073 ^ 2 ∣ n
  · exact ⟨_, by simp, by norm_num, hshort2⟩
  have e367 := simple_exponent hn.2.ne' (by norm_num : Nat.Prime 367) h367 h367₂
  have eshort := simple_exponent hn.2.ne' (by norm_num : Nat.Prime 240073) hshort hshort2
  refine ⟨23, by simp, by norm_num, two_components_square_dvd hn
    (by norm_num) (by norm_num) (by decide) h367 hshort (by decide) ?_ ?_⟩
  · rw [e367]
    decide
  · rw [eshort]
    decide

/-- In this residue class every unitary perfect number has two distinct repeated odd primes. -/
theorem two_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 256 = 128) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n := by
  obtain ⟨p, hp_mem, hp, hp_sq⟩ := repeated_prime_from_first_factor hn ha
  have hright : ∃ q ∈ ({5704689200685129054721, 407477800048937789623, 71699, 5} : Finset ℕ),
      q.Prime ∧ q ^ 2 ∣ n := by
    rcases repeated_prime_from_second_factor hn ha with h | h | h | h
    · exact ⟨_, by simp, prime_5704689200685129054721, h⟩
    · exact ⟨_, by simp, prime_407477800048937789623, h⟩
    · exact ⟨_, by simp, by norm_num, h⟩
    · exact ⟨_, by simp, by norm_num, h⟩
  obtain ⟨q, hq_mem, hq, hq_sq⟩ := hright
  have hp_two : p ≠ 2 := by
    intro he
    subst p
    simp at hp_mem
  have hq_two : q ≠ 2 := by
    intro he
    subst q
    simp at hq_mem
  have hpq : p ≠ q := by
    intro he
    subst q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hq_mem
  exact ⟨p, q, hp, hq, hp_two, hq_two, hpq, hp_sq, hq_sq⟩

end OMA.FermatSeventhLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4.H4 := by
  refine ⟨0, fun n hn hkernel _ _ _ _ _ _ _ _ hres => ?_⟩
  exfalso
  have ha : n.factorization 2 % 256 = 128 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  obtain ⟨p, q, hp, hq, hp_two, hq_two, hpq, hp_sq, hq_sq⟩ :=
    OMA.FermatSeventhLayer.two_repeated_odd_primes hn ha
  exact hpq (((hkernel p).mp ⟨hp, hp_two, hp_sq⟩).trans
    ((hkernel q).mp ⟨hq, hq_two, hq_sq⟩).symm)
