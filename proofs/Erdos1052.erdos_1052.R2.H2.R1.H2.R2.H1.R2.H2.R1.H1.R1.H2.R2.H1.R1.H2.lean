import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H1_R1
import Mathlib

open Finset

private lemma one_successor (S : Finset ℕ) (b d : ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p)
    (h : (∏ p ∈ S, (1+p)) ∣ b * ∏ p ∈ S, p)
    (hd : Nat.Prime d) (hb : ¬d ∣ b) (r t : ℕ) (hr : r ∈ S) (ht : t ∈ S)
    (hdr : d ∣ r+1) (hdt : d ∣ t+1) : r = t := by
  by_contra hne
  have hsub : ({r,t} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with hx | hx
    · exact hx.symm ▸ hr
    · exact (mem_singleton.mp hx).symm ▸ ht
  have hsq : d^2 ∣ b * ∏ p ∈ S, p := by
    refine Dvd.dvd.trans ?_ ((prod_dvd_prod_of_subset _ _ (fun p => 1+p) hsub).trans h)
    rw [prod_pair hne, sq, add_comm 1 r, add_comm 1 t]
    exact mul_dvd_mul hdr hdt
  have hp := ((hd.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_left hsq
  have hn : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hm => (hs p hm).ne_zero
  have hle := (hd.pow_dvd_iff_le_factorization hn).mp hp
  have hu : (∏ p ∈ S, p).factorization d ≤ 1 := by
    rw [Nat.factorization_prod_apply (g := fun p => p) (fun p hm => (hs p hm).ne_zero)]
    calc
      _ = ∑ p ∈ S, if p = d then 1 else 0 := by
        apply sum_congr rfl
        intro p hm
        rw [(hs p hm).factorization, Finsupp.single_apply]
      _ ≤ 1 := by simp; split <;> simp
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro S b u hs he p hp r hr t ht hdr hdt
  obtain ⟨hd, hb, hn⟩ := hs p hp
  have h2 : ¬ p ∣ 2 := fun h => hn ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h)
  exact one_successor S (2*b) p (fun x hx => (hs x hx).1)
    (he ▸ dvd_mul_left _ u) hd (hd.not_dvd_mul h2 hb) r t hr ht hdr hdt
