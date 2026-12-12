import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  intro p a d hp hp2 ha hd hmin
  have : Fact p.Prime := ⟨hp⟩
  have hiff (k : ℕ) : p ∣ 1 + 2^k ↔ (2 : ZMod p)^k = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [add_comm, add_eq_zero_iff_eq_neg]
  have hd0 : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, pow_zero] at hd
    have h2 := Nat.le_of_dvd (by decide : 0 < 1+1) hd
    have := hp.two_le
    omega
  have hneg := (hiff d).mp hd
  -- A shorter period for the square would give a smaller exponent for -1.
  have period (k : ℕ) (hk : ((2 : ZMod p)^2)^k = 1) : d ∣ k := by
    have hper : ((2 : ZMod p)^2)^d = 1 := by
      rw [pow_right_comm, hneg, neg_sq, one_pow]
    have hrem : ((2 : ZMod p)^(k%d))^2 = 1 := by
      rw [pow_right_comm]
      have hm : ((2 : ZMod p)^2)^(d * (k/d)) = 1 := by rw [pow_mul, hper, one_pow]
      conv_lhs => rw [← mul_one (((2 : ZMod p)^2)^(k%d)), ← hm, ← pow_add, Nat.mod_add_div]
      exact hk
    rw [Nat.dvd_iff_mod_eq_zero]
    have hl := Nat.mod_lt k hd0
    rcases sq_eq_one_iff.mp hrem with he | he
    · by_contra hne
      apply hmin (d-k%d) (by omega)
      rw [hiff]
      calc
        (2 : ZMod p) ^ (d-k%d) = 2^(d-k%d) * 2^(k%d) := by rw [he, mul_one]
        _ = -1 := by rw [← pow_add, Nat.sub_add_cancel hl.le, hneg]
    · exact (hmin _ hl ((hiff _).mpr he)).elim
  have hnz : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  apply Nat.dvd_gcd
  · apply period
    rw [pow_right_comm, (hiff a).mp ha, neg_sq, one_pow]
  · exact period _ (ZMod.pow_card_sub_one_eq_one (pow_ne_zero 2 hnz))
