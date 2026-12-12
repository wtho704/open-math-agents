import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro n x s hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  obtain ⟨hps, hpx⟩ := Nat.dvd_gcd_iff.mp hpg
  have hne : p ≠ 2 := by
    unfold s at hps
    obtain ⟨q, hq, hd⟩ := hp.prime.exists_mem_finset_dvd hps
    obtain ⟨hqf, hq2, _⟩ := Finset.mem_filter.mp hq
    exact ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqf)).mp hd).symm ▸ hq2
  have : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p) ^ 2 = -1 := by
    have ht := (ZMod.natCast_eq_zero_iff (1 + x ^ 2) p).mpr hpx
    push_cast at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_one hz
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr hne
  exact ⟨p, hp, by omega, hps, hpx⟩
