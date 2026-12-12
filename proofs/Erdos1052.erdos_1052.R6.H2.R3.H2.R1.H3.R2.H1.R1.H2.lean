import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1
import Mathlib

open Finset

-- If a prime can be followed backwards, its predecessor is strictly smaller.
-- Retain every intermediate point for the later Fermat obstruction.
private lemma from_root {M : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hend : ∀ p ∈ S, (p + 1) / 2 ∉ S → p ≤ M) (p : ℕ) (h : p ∈ S) :
    ∃ r ∈ S, r ≤ M ∧ ∃ k : ℕ, p = 2^k * (r-1) + 1 ∧
      ∀ i ≤ k, 2^i * (r-1) + 1 ∈ S := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨hprime, hodd⟩ := hp p h
    have hp2 := hprime.two_le
    by_cases hq : (p + 1) / 2 ∈ S
    · obtain ⟨r, hr, hrm, k, he, hs⟩ := ih ((p+1)/2) (by omega) hq
      have he' : p = 2^(k+1) * (r-1) + 1 := by
        rw [pow_succ, Nat.mul_right_comm]
        obtain ⟨n, hn⟩ := hodd
        omega
      refine ⟨r, hr, hrm, k+1, he', ?_⟩
      intro i hi
      rcases lt_or_eq_of_le hi with hi | rfl
      · exact hs i (by omega)
      · rwa [← he']
    · refine ⟨p, h, hend p h hq, 0, ?_, ?_⟩
      · simp [Nat.sub_add_cancel hprime.pos]
      · intro i hi
        have : i = 0 := by omega
        simpa [this, Nat.sub_add_cancel hprime.pos] using h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1.H2 := by
  intro M
  refine ⟨2^M * M + 2, ?_⟩
  intro S hp hend
  suffices S ⊆ range (2^M * M + 2) by simpa using card_le_card this
  intro p h
  obtain ⟨r, hr, hrm, k, he, hs⟩ := from_root hp hend p h
  obtain ⟨hrp, hro⟩ := hp r hr
  have hr2 := hrp.two_le
  have hk : k < r - 1 := by
    by_contra! hge
    have hx := (hp _ (hs (r-1) hge)).1
    have hm := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hro)
    rw [Nat.totient_prime hrp] at hm
    have hmod := (hm.mul_right (r-1)).add_right 1
    rw [one_mul, Nat.sub_add_cancel hrp.pos] at hmod
    have hd : r ∣ 2^(r-1)*(r-1)+1 :=
      Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)))
    have heq := (Nat.prime_dvd_prime_iff_eq hrp hx).mp hd
    have hpow : 2 ≤ 2^(r-1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r-1)
    have := Nat.mul_le_mul_right (r-1) hpow
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ M)
  have := Nat.mul_le_mul hpow (by omega : r-1 ≤ M)
  exact mem_range.mpr (by omega)
