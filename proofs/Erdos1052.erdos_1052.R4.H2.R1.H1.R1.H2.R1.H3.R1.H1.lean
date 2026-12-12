import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Restrict the product to factors divisible by p. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro S f p
  rw [← Finset.prod_const]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ f (Finset.filter_subset (fun q => p ∣ f q) S))
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => (Finset.mem_filter.mp hq).2)
