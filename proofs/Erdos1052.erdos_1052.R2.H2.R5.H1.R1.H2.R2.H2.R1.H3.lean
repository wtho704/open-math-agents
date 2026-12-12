import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1.H3 := by
  intro x b p R hs he hp hn q hq
  obtain ⟨hd, hb, h2⟩ := hs q hq
  have h2' : ¬ q ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h)
  have hqp : ¬ q ∣ p := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq hd hp).mp h
    exact hn (h' ▸ hq)
  have hrest : ¬ q ∣ ∏ r ∈ R.erase q, r := by
    intro h
    obtain ⟨r, hr, hdiv⟩ := (hd.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    exact hne ((Nat.prime_dvd_prime_iff_eq hd (hs r hm).1).mp hdiv).symm
  have hmul : x * (1+p) = q * ((2*b)*(∏ r ∈ R.erase q, r)*p) := by
    rw [he, ← mul_prod_erase R (fun i => i) hq]
    ring
  constructor
  · intro h1 hx
    have hsq : q * q ∣ x * (1+p) := mul_dvd_mul hx h1
    rw [hmul] at hsq
    exact hd.not_dvd_mul (hd.not_dvd_mul (hd.not_dvd_mul h2' hb) hrest) hqp
      ((Nat.mul_dvd_mul_iff_left hd.pos).mp hsq)
  · intro hx
    have hdiv : q ∣ x * (1+p) := by rw [hmul]; exact dvd_mul_right _ _
    exact (hd.dvd_mul.mp hdiv).resolve_left hx
