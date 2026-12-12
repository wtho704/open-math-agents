import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! For each collision at an odd prime, remove one entry and
divide the coefficient by that prime. The squarefree product is kept fixed. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1.H1 := by
  classical
  intro c b S hc hS hdiv
  let good := fun T : Finset ℕ => ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
    ∀ r : ℕ, r.Prime → r ∣ 1+p → r ∣ 1+q → r = 2
  have aux : ∀ k : ℕ, 0 < k → ∀ R : Finset ℕ,
      (∏ p ∈ R, (1+p)) ∣ 2^b*k*∏ p ∈ S,p →
      ∃ T ⊆ R, R.card ≤ T.card + k ∧ good T := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk R hR
      by_cases hg : good R
      · exact ⟨R,Finset.Subset.refl _,by omega,hg⟩
      unfold good at hg
      push Not at hg
      obtain ⟨p,hp,q,hq,hne,r,hr,hdp,hdq,hr2⟩ := hg
      have hrk : r ∣ k := by
        have hsub : ({p,q} : Finset ℕ) ⊆ R :=
          Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
        have hsq : r*r ∣ 2^b*k*∏ t ∈ S,t := by
          apply dvd_trans _ hR
          apply dvd_trans (mul_dvd_mul hdp hdq)
          simpa [hne] using Finset.prod_dvd_prod_of_subset _ _ (fun x => 1+x) hsub
        have hd : r ∣ 2^b*k := by
          by_cases h : r ∈ S
          · rw [← Finset.mul_prod_erase S (fun x => x) h, mul_left_comm] at hsq
            have hr' := Nat.dvd_of_mul_dvd_mul_left hr.pos hsq
            apply (hr.dvd_mul.mp hr').resolve_right
            intro he
            obtain ⟨x,hx,hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp he
            obtain ⟨hneq,hx'⟩ := Finset.mem_erase.mp hx
            exact hneq ((Nat.prime_dvd_prime_iff_eq hr (hS x hx')).mp hdiv).symm
          · apply (hr.dvd_mul.mp (dvd_trans (dvd_mul_right r r) hsq)).resolve_right
            intro he
            obtain ⟨x,hx,hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp he
            exact h (((Nat.prime_dvd_prime_iff_eq hr (hS x hx)).mp hdiv).symm ▸ hx)
        exact (hr.dvd_mul.mp hd).resolve_left
          (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)))
      have hlt := Nat.div_lt_self hk hr.one_lt
      have hpos := Nat.div_pos (Nat.le_of_dvd hk hrk) hr.pos
      have hd : (∏ x ∈ R.erase p, (1+x)) ∣ 2^b*(k/r)*∏ x ∈ S,x := by
        apply Nat.dvd_of_mul_dvd_mul_left hr.pos
        rw [← mul_assoc, mul_left_comm r (2^b),Nat.mul_div_cancel' hrk]
        apply dvd_trans _ hR
        rw [← Finset.mul_prod_erase R _ hp]
        exact mul_dvd_mul hdp dvd_rfl
      obtain ⟨T,hT,ht,hg⟩ := ih (k/r) hlt hpos (R.erase p) hd
      refine ⟨T,hT.trans (Finset.erase_subset _ _),?_,hg⟩
      rw [Finset.card_erase_of_mem hp] at ht
      omega
  exact aux c hc S hdiv
