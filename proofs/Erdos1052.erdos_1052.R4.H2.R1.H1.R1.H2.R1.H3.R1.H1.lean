import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro S f p
  let T := S.filter fun q => p ∣ f q
  calc
    _ = ∏ _q ∈ T, p := (Finset.prod_const p).symm
    _ ∣ ∏ q ∈ T, f q := Finset.prod_dvd_prod_of_dvd _ _ fun q h => (Finset.mem_filter.mp h).2
    _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
