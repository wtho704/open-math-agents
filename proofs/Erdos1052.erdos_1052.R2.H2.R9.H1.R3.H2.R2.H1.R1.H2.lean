import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

-- For a Mersenne prime above three, two has a power of odd
-- exponent equal to one. Hence no power of two is negative one.
private lemma no_negative (p m a : ℕ) (hp : p.Prime) (h3 : 3 < p) (hm : p+1 = 2^m) :
    ¬ p ∣ 2^a+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hprime : m.Prime := Nat.Prime.of_mersenne (by
    change Nat.Prime (2^m - 1)
    simpa [← hm] using hp)
  have hodd := hprime.odd_of_ne_two (by
    intro h
    rw [h] at hm
    norm_num at hm
    omega)
  have hpow : (2 : ZMod p)^m = 1 := by
    simpa using congrArg (fun i : ℕ => (i : ZMod p)) hm.symm
  intro hd
  have hneg : (2 : ZMod p)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have he : (-1 : ZMod p) = 1 := by
    calc
      (-1 : ZMod p) = (-1)^m := hodd.neg_one_pow.symm
      _ = ((2 : ZMod p)^m)^a := by rw [← hneg,pow_right_comm]
      _ = 1 := by rw [hpow,one_pow]
  have hz : (2 : ZMod p) = 0 := by linear_combination -he
  have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2_H1_R1.H2 := by
  intro C D B a hC S hS hB heq q hq
  by_contra! h
  have h3 : 3 < q := by omega
  have hqP := (hS q hq).1
  have mers (p : ℕ) (hp : p ∈ S) (hl : B < p) : ∃ m : ℕ, p+1 = 2^m := by
    by_contra! hn
    exact hl.not_ge (hB p hp hn)
  obtain ⟨m, hm⟩ := mers q hq (by omega)
  have hd : q ∣ (2^a+1)*C*(∏ r ∈ S, (1+r)) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hq) _
  rcases hqP.dvd_mul.mp hd with hL | hR
  · rcases hqP.dvd_mul.mp hL with h1 | h2
    · exact no_negative q m a hqP h3 hm h1
    · have := Nat.le_of_dvd hC h2
      omega
  obtain ⟨r,hr,hrq⟩ := ((Nat.prime_iff.mp hqP).dvd_finsetProd_iff (fun x => 1+x)).mp hR
  have hl := Nat.le_of_dvd (by omega : 0 < 1+r) hrq
  obtain ⟨k,hk⟩ := mers r hr (by omega)
  rw [add_comm, hk] at hrq
  have := Nat.le_of_dvd (by decide : 0 < 2) (hqP.dvd_of_dvd_pow hrq)
  omega
