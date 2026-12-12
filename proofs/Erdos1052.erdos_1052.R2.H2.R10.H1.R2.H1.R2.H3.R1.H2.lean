import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1.H2 := by
  intro n q hn hq hq3 hodd hd p
  have hpow : q + 1 = 2 ^ p := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [hodd, mul_one] at h
    change 2 ^ (q + 1).factorization 2 = q + 1 at h
    change q + 1 = 2 ^ Nat.log 2 (q + 1)
    rw [← h, Nat.log_pow (by decide : 1 < 2)]
  have hm : mersenne p = q := by
    unfold mersenne
    rw [← hpow, Nat.add_sub_cancel]
  have hp : p.Prime := Nat.Prime.of_mersenne (hm.symm ▸ hq)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have horder : orderOf (2 : ZMod q) = p := by
    apply orderOf_eq_prime
    · have ht := congrArg (fun t : ℕ => (t : ZMod q)) hpow.symm
      simpa using ht
    · intro he
      have he' : (1 : ZMod q) + 1 = 1 + 0 := by rw [one_add_one_eq_two, he, add_zero]
      exact one_ne_zero (add_left_cancel he')
  have hqd : q ∣ ordCompl[2] n :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hd fun h =>
      (show 2 ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h)
  have hmap := orderOf_map_dvd (ZMod.castHom hqd (ZMod q)).toMonoidHom (2 : ZMod (ordCompl[2] n))
  have hpd : p ∣ orderOf (2 : ZMod (ordCompl[2] n)) := by
    change orderOf (ZMod.castHom hqd (ZMod q) 2) ∣ orderOf (2 : ZMod (ordCompl[2] n)) at hmap
    rw [map_ofNat, horder] at hmap
    exact hmap
  have : NeZero (ordCompl[2] n) := ⟨(Nat.ordCompl_pos 2 hn.ne').ne'⟩
  have hu : IsUnit (2 : ZMod (ordCompl[2] n)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (ordCompl[2] n)).mpr
      (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, (orderOf_pos_iff.mpr hu.isOfFinOrder).ne'⟩, hpow⟩
