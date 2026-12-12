import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The reduced coefficient divides the prime product, and its
largest prime cannot be lost through the shifted factors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1.H1 := by
  intro S hS a b ha hb hp he
  let A := a / a.gcd b
  let B := b / a.gcd b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hcop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have hA : A ≠ 0 := (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg).ne'
  have heq : A*(∏ p ∈ S, (p+1)) = B*(∏ p ∈ S, p) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_right_comm A, mul_right_comm B]
    unfold A B
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    exact he
  have hdiv : A ∣ ∏ p ∈ S,p := hcop.dvd_of_dvd_mul_left (by rw [← heq]; exact dvd_mul_right _ _)
  let m := S.max' hS
  have hm : m ∈ S := Finset.max'_mem _ _
  have hmpr := (hp m hm).1
  apply le_antisymm
  · apply Finset.max_le
    intro p h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨q,hq,hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp (dvd_trans hd hdiv)
    have heqp := (Nat.prime_dvd_prime_iff_eq hpr (hp q hq).1).mp hpq
    exact WithBot.coe_le_coe.mpr (heqp.le.trans (Finset.le_max' S q hq))
  apply Finset.le_max
  refine Nat.mem_primeFactors.mpr ⟨hmpr,?_,hA⟩
  have hd : m ∣ A*(∏ p ∈ S, (p+1)) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hm) _
  rcases hmpr.dvd_mul.mp hd with h | h
  · exact h
  obtain ⟨q,hq,hdiv⟩ := (hmpr.prime.dvd_finsetProd_iff _).mp h
  have hqm : q ≤ m := Finset.le_max' S q hq
  have hl := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  obtain ⟨i,hi⟩ := hmpr.odd_of_ne_two (hp m hm).2
  obtain ⟨j,hj⟩ := (hp q hq).1.odd_of_ne_two (hp q hq).2
  have hEq : q = m := by omega
  rw [hEq] at hdiv
  have h1 : m ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hdiv (dvd_refl m)
  exact (hmpr.ne_one (Nat.eq_one_of_dvd_one h1)).elim

