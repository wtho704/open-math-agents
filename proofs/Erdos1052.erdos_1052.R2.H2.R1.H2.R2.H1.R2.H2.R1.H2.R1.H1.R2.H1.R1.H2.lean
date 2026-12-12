import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! If two shifted primes contributed d, its square would divide a
product whose d-part is squarefree. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro q e a hq S hp he r hr t ht hne d hd h2 hq' h1 h2'
  have hsub : ({r,t} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hr (Finset.singleton_subset_iff.mpr ht)
  have hsq : d*d ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p := by
    apply dvd_trans _ he
    apply dvd_trans (mul_dvd_mul (show d ∣ 1+r by rwa [add_comm]) (show d ∣ 1+t by rwa [add_comm]))
    simpa [hne] using Finset.prod_dvd_prod_of_subset _ _ (fun i => 1+i) hsub
  have h2n : ¬ d ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h)
  have hqn : ¬ d ∣ q := fun h => hq' ((Nat.prime_dvd_prime_iff_eq hd hq).mp h)
  have hn : ¬ d ∣ 2 * (2 ^ a * q ^ e) := by
    intro h
    rcases hd.dvd_mul.mp h with h | h
    · exact h2n h
    exact (hd.dvd_mul.mp h).elim (fun u => h2n (hd.dvd_of_dvd_pow u))
      (fun u => hqn (hd.dvd_of_dvd_pow u))
  have hprod : d ∣ ∏ p ∈ S, p :=
    (hd.dvd_mul.mp (dvd_trans (dvd_mul_right _ d) hsq)).resolve_left hn
  obtain ⟨u,hu,hdu⟩ := (hd.prime.dvd_finsetProd_iff _).mp hprod
  have hmem : d ∈ S := ((Nat.prime_dvd_prime_iff_eq hd (hp u hu)).mp hdu).symm ▸ hu
  rw [← Finset.mul_prod_erase S (fun p => p) hmem,mul_left_comm] at hsq
  have herase := (hd.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hd.pos hsq)).resolve_left hn
  obtain ⟨v,hv,hdiv⟩ := (hd.prime.dvd_finsetProd_iff _).mp herase
  obtain ⟨hne',hv'⟩ := Finset.mem_erase.mp hv
  exact hne' ((Nat.prime_dvd_prime_iff_eq hd (hp v hv')).mp hdiv).symm
