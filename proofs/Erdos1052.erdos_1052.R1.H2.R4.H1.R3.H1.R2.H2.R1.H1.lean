import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H2_R1.H1 := by
  intro p a d hp hp2 ha hd hmin
  have : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := 2
  let t := orderOf u
  have hu : u ≠ 0 := by
    have hn : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa [u] using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  have hchar (j : ℕ) : p ∣ 1 + 2 ^ j ↔ u ^ j = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, ← add_eq_zero_iff_eq_neg, add_comm (u ^ j)]
    simp [u]
  have ht : t ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht (by have := hp.two_le; omega)
  have htwice (j : ℕ) (hj : p ∣ 1 + 2 ^ j) : t ∣ j * 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, (hchar j).mp hj]
    norm_num
  have hdt : d < t := by
    by_contra! h
    apply hmin (d - t) (by omega)
    apply (hchar _).mpr
    have hpow : u ^ (d - t) * u ^ t = u ^ d := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [show u ^ t = 1 from pow_orderOf_eq_one u, mul_one] at hpow
    exact hpow.trans ((hchar d).mp hd)
  have hd0 : 0 < d := by
    by_contra! hn
    have h0 : d = 0 := by omega
    rw [h0, pow_zero] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have he : t = d * 2 := by
    obtain ⟨b, hb⟩ := htwice d hd
    have hb' : b < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left t h
      omega
    interval_cases b <;> simp at hb <;> omega
  have had := htwice a ha
  rw [he] at had ht
  exact Nat.dvd_gcd (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) had)
    (dvd_trans (dvd_mul_right _ _) ht)
