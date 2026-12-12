import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1
import Mathlib

open Finset

private lemma prime_count_bound (S : Finset ℕ) (m g : ℕ) (hg : 0 < g)
    (h : ∀ p ∈ S, Nat.Prime p ∧ m ≤ p ∧ p ∣ g) :
    m ^ S.card ≤ g := by
  have hs : S ⊆ g.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2.2,hg.ne'⟩
  calc
    _ = ∏ _p ∈ S, m := (prod_const m).symm
    _ ≤ ∏ p ∈ S, p := prod_le_prod (by intros; omega) fun p hp => (h p hp).2.1
    _ ≤ g := Nat.le_of_dvd hg ((prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd g))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1.H1 := by
  intro n q d hn hq hd
  apply prime_count_bound _ _ _ (Nat.gcd_pos_of_pos_left _ hn)
  intro p hp
  obtain ⟨hpf,ho⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpf
  letI : Fact p.Prime := ⟨hpr⟩
  have hpow : (q : ZMod p)^d = 1 := by rw [← ho, pow_orderOf_eq_one]
  have hne : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at hpow
    exact zero_ne_one hpow
  have hdl : d ≤ p-1 := by
    rw [← ho]
    exact Nat.le_of_dvd (by have := hpr.one_lt; omega) (ZMod.orderOf_dvd_card_sub_one hne)
  refine ⟨hpr,by omega,Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpf) ?_⟩
  rw [← Nat.modEq_iff_dvd' (one_lt_pow₀ hq hd.ne').le, ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one, Nat.cast_pow, hpow]
