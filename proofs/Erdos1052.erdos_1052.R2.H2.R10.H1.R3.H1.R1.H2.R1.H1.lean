import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A greatest odd prime in the set cannot divide any of the shifted
primes. It must divide the coefficient. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1.H1 := by
  intro D V hD hp he p hmem
  let m := V.max' ⟨p,hmem⟩
  have hm : m ∈ V := Finset.max'_mem _ _
  have hmpr := (hp m hm).1
  have hd : m ∣ D * (∏ q ∈ V, (q+1)) :=
    dvd_trans (Finset.dvd_prod_of_mem (fun q => q) hm) he
  apply le_trans (Finset.le_max' V p hmem)
  apply Nat.le_of_dvd hD
  rcases hmpr.dvd_mul.mp hd with h | h
  · exact h
  obtain ⟨q,hq,hdiv⟩ := (hmpr.prime.dvd_finsetProd_iff _).mp h
  have hqm : q ≤ m := Finset.le_max' V q hq
  have hl := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  obtain ⟨i,hi⟩ := hmpr.odd_of_ne_two (hp m hm).2
  obtain ⟨j,hj⟩ := (hp q hq).1.odd_of_ne_two (hp q hq).2
  have hEq : q = m := by omega
  rw [hEq] at hdiv
  have h1 : m ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hdiv (dvd_refl m)
  exact (hmpr.ne_one (Nat.eq_one_of_dvd_one h1)).elim
