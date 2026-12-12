import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H2_R1.H1 := by
  intro n hn p hp r hr hpr
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  rw [← hprod]
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact h.symm ▸ hp
    · exact (Finset.mem_singleton.mp h).symm ▸ hr
  simpa [hpr] using Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
