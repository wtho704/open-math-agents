import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2_H2_R1.H1 := by
  intro q a hq ha hr
  by_contra! hgt
  have hpf : (1+q).primeFactors = {2} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show 1+q ≠ 1 by omega)
      rw [← hr p hp hd]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
    · intro p hp
      exact hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  let m := (1+q).factorization 2
  have hm : 1 + q = 2 ^ m := by
    simpa only [hpf, Finset.prod_singleton] using
      (Nat.prod_primeFactors_pow_factorization (show 1+q ≠ 0 by omega))
  have hn : m ≠ 1 := by
    intro h
    rw [h,pow_one] at hm
    omega
  have hn2 : m ≠ 2 := by
    intro h
    rw [h] at hm
    norm_num at hm
    omega
  have hmp := (Nat.prime_of_pow_sub_one_prime hn (show (2 ^ m - 1).Prime by
    rw [← hm, Nat.add_sub_cancel_left]
    exact hq)).2
  have h1 : (2 : ZMod q) ^ m = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod q)) hm
    simpa using h.symm
  have h2 : (2 : ZMod q) ^ a = -1 := by
    rw [← add_eq_zero_iff_eq_neg]
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have he : (1 : ZMod q) = -1 := by
    calc
      _ = ((2 : ZMod q)^m)^a := by rw [h1,one_pow]
      _ = ((2 : ZMod q)^a)^m := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = _ := by rw [h2, (hmp.odd_of_ne_two hn2).neg_one_pow]
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, add_eq_zero_iff_eq_neg]
    exact he)
  exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide) hd)
