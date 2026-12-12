import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The valuation of sixteen to the power r plus one at seventeen is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H1 := by
  intro r ho hr hl
  let _ : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hnd : ¬ 17 ∣ r := fun h =>
    (show r ≠ 17 by omega) ((hr.dvd_iff_eq (by decide : 17 ≠ 1)).mp h)
  have he : padicValNat 17 (2^(4*r)+1) = 1 := by
    have h := padicValNat.pow_add_pow (by decide : Odd (17:ℕ))
      (by decide : 17 ∣ 16 + 1) (by decide : ¬ 17 ∣ 16) ho
    rw [one_pow,show 16+1 = (17:ℕ) by decide,padicValNat.self (by decide : 1 < (17:ℕ)),
        padicValNat.eq_zero_of_not_dvd hnd,add_zero] at h
    rw [pow_mul]
    exact h
  have hd : 17^1 ∣ 2^(4*r)+1 := (padicValNat_dvd_iff 1 _).mpr (Or.inr he.ge)
  rw [pow_one] at hd
  obtain ⟨b,hb⟩ := hd
  refine ⟨b,hb,?_⟩
  intro h
  have hd2 : 17^2 ∣ 2^(4*r)+1 := by
    rw [hb,pow_two]
    exact Nat.mul_dvd_mul_left _ h
  rcases (padicValNat_dvd_iff 2 _).mp hd2 with h0|h2
  · exact Nat.succ_ne_zero _ h0
  · rw [he] at h2; exact Nat.not_succ_le_self 1 h2
