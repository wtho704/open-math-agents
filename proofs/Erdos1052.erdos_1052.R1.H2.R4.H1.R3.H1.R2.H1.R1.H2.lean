import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1
import Mathlib

private theorem least_exp_dvd (p a d : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : p ∣ 1 + 2 ^ a) (hd : p ∣ 1 + 2 ^ d)
    (hmin : ∀ j < d, ¬ p ∣ 1 + 2 ^ j) : ∃ t, a = d * t ∧ Odd t := by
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
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) had
  refine ⟨m, hm, ?_⟩
  by_contra hnot
  obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hnot
  have heq := (hchar a).mp ha
  rw [hm, pow_mul, (hchar d).mp hd, hb, ← two_mul, pow_mul] at heq
  norm_num at heq
  apply hu
  change (2 : ZMod p) = 0
  rw [← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1.H2 := by
  intro n p a s u hn hp hp2 hae ha hu hd hmin
  obtain ⟨m, hm, ho⟩ := least_exp_dvd p a (2 ^ s * u) hp hp2 ha hd hmin
  have hdiv : 2 ^ (2 ^ s) + 1 ∣ 1 + 2 ^ a := by
    rw [hm, mul_assoc, pow_mul, add_comm 1]
    simpa only [one_pow] using (hu.mul ho).nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1
  have hap : a ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at ha
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ha)
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ← hae]
    exact hap
  have hb : 1 + 2 ^ a ∣ 2 * n := by
    rw [hae, ← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  have hc : Nat.Coprime 2 (2 ^ (2 ^ s) + 1) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have h2 : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
    omega
  exact hc.symm.dvd_of_dvd_mul_left (hdiv.trans hb)
