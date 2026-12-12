import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! There is exactly one copy of q on the right, so it divides precisely
one of the two factors on the left. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1.H3 := by
  intro x b p R hR he hp hpn q hq
  obtain ⟨hpr,hb,h2⟩ := hR q hq
  rw [← Finset.mul_prod_erase R (fun r => r) hq, mul_left_comm (2*b) q, mul_assoc q] at he
  constructor
  · intro hleft hright
    have hsq := mul_dvd_mul hright hleft
    rw [he] at hsq
    have hr := Nat.dvd_of_mul_dvd_mul_left hpr.pos hsq
    rcases hpr.dvd_mul.mp hr with h | h
    · rcases hpr.dvd_mul.mp h with h | h
      · rcases hpr.dvd_mul.mp h with h | h
        · exact h2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hpr.ne_one)
        · exact hb h
      · obtain ⟨r,hr,hqr⟩ := (hpr.prime.dvd_finsetProd_iff _).mp h
        obtain ⟨hne,hr'⟩ := Finset.mem_erase.mp hr
        exact hne ((Nat.prime_dvd_prime_iff_eq hpr (hR r hr').1).mp hqr).symm
    · have heqp := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
      exact hpn (heqp ▸ hq)
  · intro hnd
    have hd : q ∣ x * (1+p) := by rw [he]; exact dvd_mul_right _ _
    exact (hpr.dvd_mul.mp hd).resolve_left hnd
