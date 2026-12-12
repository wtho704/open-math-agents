import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Count odd factors with multiplicity across the whole product.
Every shifted prime that is not a power of two contributes at least one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro S q e k hq hp hd r hr
  let L := ∏ p ∈ S, (1+p)
  let I := L.primeFactors.erase 2
  let f (n : ℕ) := ∑ p ∈ I, n.factorization p
  have hL : L ≠ 0 := (Finset.prod_pos (s := S) (f := fun p : ℕ => 1+p)
    (fun p _ => by omega)).ne'
  have hR : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos fun p h => (hp p h).pos).ne'
  have hq0 := hq.pos
  have hupper : (∑ p ∈ S, f (1+p)) ≤ e + S.card := by
    have h1 : (∑ p ∈ S, f (1+p)) = f L := by
      unfold f L
      rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_comm]
      simp only [Finsupp.finsetSum_apply]
    have h2 : f L ≤ f (2^k*q^e*∏ p ∈ S, p) := by
      apply Finset.sum_le_sum
      intro p h
      exact (Nat.factorization_prime_le_iff_dvd hL (by positivity)).mpr hd p
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h))
    have h3 : f (2^k*q^e*∏ p ∈ S, p) = f (2^k) + f (q^e) + ∑ p ∈ S, f p := by
      unfold f
      rw [Nat.factorization_mul (by positivity) hR,Nat.factorization_mul (by positivity)
        (by positivity),Nat.factorization_prod (fun p h => (hp p h).ne_zero)]
      simp only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := S)]
    have heq (p j : ℕ) (h : p.Prime) : f (p^j) = if p ∈ I then j else 0 := by
      simp [f,h.factorization_pow,Finsupp.single_apply]
    have hzero : f (2^k) = 0 := by rw [heq 2 k Nat.prime_two]; simp [I]
    have hq' : f (q^e) ≤ e := by rw [heq q e hq]; split <;> omega
    have hS : (∑ p ∈ S, f p) ≤ S.card := by
      calc
        _ ≤ ∑ _ ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro p h
          have := heq p 1 (hp p h)
          rw [pow_one] at this
          rw [this]
          split <;> omega
        _ = S.card := by simp
    rw [h1]
    apply h2.trans
    rw [h3,hzero,zero_add]
    exact Nat.add_le_add hq' hS
  have hlower (p : ℕ) (h : p ∈ S) : ((p+1).primeFactors.erase 2).card ≤ f (1+p) := by
    let J := (p+1).primeFactors.erase 2
    have sub : J ⊆ I := by
      intro d hmem
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hmem
      obtain ⟨hpr,hdv,_⟩ := Nat.mem_primeFactors.mp hmem
      rw [add_comm] at hdv
      exact Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr
        ⟨hpr,dvd_trans hdv (Finset.dvd_prod_of_mem (fun p => 1+p) h),hL⟩⟩
    calc
      J.card = ∑ _ ∈ J, 1 := by simp
      _ ≤ ∑ d ∈ J, (1+p).factorization d := by
        apply Finset.sum_le_sum
        intro d hmem
        obtain ⟨hpr,hdv,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hmem)
        exact hpr.factorization_pos_of_dvd (by omega) (by rwa [add_comm])
      _ ≤ _ := Finset.sum_le_sum_of_subset sub
  let M (p : ℕ) := ∃ m : ℕ, p+1 = 2^m
  have hrest : (S.erase r).card ≤ (∑ p ∈ S.erase r, f (1+p)) + (S.filter M).card := by
    have hsum : (∑ p ∈ S.erase r, if M p then 1 else 0) ≤ (S.filter M).card := by
      rw [Finset.sum_boole]
      exact Finset.card_le_card (Finset.filter_subset_filter (p := M) (Finset.erase_subset _ _))
    apply le_trans _ (Nat.add_le_add_left hsum _)
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ S.erase r, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p h
        by_cases hm : M p
        · rw [if_pos hm]; omega
        rw [if_neg hm,add_zero]
        apply le_trans _ (hlower p (Finset.mem_of_mem_erase h))
        apply Finset.card_pos.mpr
        by_contra he
        apply hm
        refine ⟨(p+1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd
          (by omega) ?_⟩
        intro d hpr hdiv
        by_contra hne
        exact he ⟨d,Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr
          ⟨hpr,hdiv,by omega⟩⟩⟩
  have hcard := Finset.pred_card_le_card_erase (s := (r+1).primeFactors) (a := 2)
  have hfin := hlower r hr
  rw [← Finset.add_sum_erase S _ hr] at hupper
  rw [Finset.card_erase_of_mem hr] at hrest
  change (r+1).primeFactors.card ≤ (S.filter M).card + e + 2
  omega
