import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The exponent of a Mersenne prime greater than three is odd. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1.H1 := by
  intro q a hq hd h
  by_contra! hgt
  let m := (q+1).primeFactorsList.length
  have hm : q+1 = 2^m := Nat.eq_prime_pow_of_unique_prime_dvd
    (by omega) (fun {d} hp hpd => h d hp (by rwa [add_comm]))
  have hm1 : m ≠ 1 := by intro he; rw [he] at hm; omega
  have hm2 : m ≠ 2 := by intro he; rw [he] at hm; omega
  have hp : Nat.Prime (2^m-1) := by rwa [← hm,Nat.add_sub_cancel]
  have hodd := (Nat.prime_of_pow_sub_one_prime hm1 hp).2.odd_of_ne_two hm2
  have hpow : (2 : ZMod q)^m = 1 := by
    have h' := congrArg (Nat.cast : ℕ → ZMod q) hm
    simpa using h'.symm
  have hpow' : (2 : ZMod q)^a = -1 := by
    have h' := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hneg : (-1 : ZMod q) = 1 := by
    calc
      _ = (-1 : ZMod q)^m := by simp [hodd.neg_pow]
      _ = (2 : ZMod q)^(a*m) := by rw [pow_mul,hpow']
      _ = 1 := by rw [mul_comm,pow_mul,hpow,one_pow]
  have hzero : ((2:ℕ) : ZMod q) = 0 := by push_cast; linear_combination -hneg
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  omega
