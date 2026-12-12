import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1
import Mathlib

open Finset

private lemma prime_count_bound (S : Finset ℕ) (m g : ℕ) (hg : 0 < g)
    (h : ∀ p ∈ S, Nat.Prime p ∧ m ≤ p ∧ p ∣ g) :
    m ^ S.card ≤ g := by
  have hs : S ⊆ g.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2.2,hg.ne'⟩
  calc
    _ = ∏ _p ∈ S, m := (prod_const m).symm
    _ ≤ ∏ p ∈ S, p := prod_le_prod (by intros; omega) fun p hp => (h p hp).2.1
    _ ≤ g := Nat.le_of_dvd hg ((prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd g))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro d m C hd hm hc
  let S := d.primeFactors.filter fun p => m ≤ p ∧ p ≤ 2*m
  have hb : (m+1)^(S.erase m).card ≤ d.gcd ((2*m).choose m) := by
    apply prime_count_bound _ _ _ (Nat.gcd_pos_of_pos_left _ hd)
    intro p hp
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    obtain ⟨hpf,hlo,hhi⟩ := mem_filter.mp hmem
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hmp : m < p := by omega
    refine ⟨hpr,hmp,Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpf) ?_⟩
    rw [two_mul]
    exact hpr.dvd_choose_add hmp hmp (by omega)
  have hl := (Nat.pow_le_pow_iff_right (by omega : 1 < m+1)).mp (hb.trans hc)
  have hk : S.card ≤ (S.erase m).card + 1 := by
    by_cases h : m ∈ S
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  exact hk.trans (Nat.add_le_add_right hl 1)
