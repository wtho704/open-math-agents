import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1.H3 := by
  intro c a hc ha
  dsimp only
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have he : ¬ 2 ∣ c := by
    intro h
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have h2 : 2 ∉ c.primeFactors := fun h => he (Nat.dvd_of_mem_primeFactors h)
  have ht : (2 ^ a : ℕ) ≠ 0 := by positivity
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul ht hc0, Nat.primeFactors_pow _ ha.ne',
      Nat.prime_two.primeFactors, singleton_union]
  have hfac (q : ℕ) : (2^a * c).factorization q =
      (if 2 = q then a else 0) + c.factorization q := by
    rw [Nat.factorization_mul ht hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_apply]
  rw [hs, prod_insert h2, hfac 2, if_pos rfl, Nat.factorization_eq_zero_of_not_dvd he, add_zero]
  apply congrArg ((1 + 2^a) * ·)
  refine prod_congr rfl ?_
  intro q hq
  have hn : 2 ≠ q := fun h => h2 (h.symm ▸ hq)
  rw [hfac q, if_neg hn, zero_add]
