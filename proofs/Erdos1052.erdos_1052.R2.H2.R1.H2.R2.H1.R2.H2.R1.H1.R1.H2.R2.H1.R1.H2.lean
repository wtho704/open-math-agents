import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A second occurrence forces a square of q in the right hand side. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro S b u hS heq q hq x hx y hy hqx hqy
  obtain ⟨hpr,hb,h2⟩ := hS q hq
  have h3 : 3 ≤ q := by have := hpr.two_le; omega
  by_contra hne
  have hsub : ({x,y} : Finset ℕ) ⊆ S := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hsq : q*q ∣ 2*b*∏ p ∈ S, p := by
    rw [← heq]
    apply dvd_mul_of_dvd_right
    apply dvd_trans (mul_dvd_mul (show q ∣ 1+x by rwa [add_comm]) (show q ∣ 1+y by rwa [add_comm]))
    simpa [hne] using Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r) hsub
  rw [← Finset.mul_prod_erase S (fun x => x) hq, mul_left_comm] at hsq
  have hr := Nat.dvd_of_mul_dvd_mul_left hpr.pos hsq
  rcases hpr.dvd_mul.mp hr with h | h
  · rcases hpr.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact hb h
  · obtain ⟨p,hp,hdiv⟩ := (hpr.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨hne',hp'⟩ := Finset.mem_erase.mp hp
    exact hne' ((Nat.prime_dvd_prime_iff_eq hpr (hS p hp').1).mp hdiv).symm

