import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1.H1 := by
  intro n hn p hp
  obtain ⟨hn0, he⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0.ne'] at he
  rw [← he, Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
