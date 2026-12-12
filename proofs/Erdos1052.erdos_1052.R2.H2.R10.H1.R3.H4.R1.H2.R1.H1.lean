import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1.H1 := by
  intro S h a b ha _hb hs he
  let m := S.max' h
  have hm : m ∈ S := max'_mem S h
  have hp := (hs m hm).1
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have hc : (a / a.gcd b) * (∏ p ∈ S, (p+1)) =
      (b / a.gcd b) * ∏ p ∈ S, p := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), he]
  have hd : a / a.gcd b ∣ ∏ p ∈ S, p := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [← hc]
    exact dvd_mul_right _ _
  have hn : ¬m ∣ ∏ p ∈ S, (p + 1) := by
    intro hdiv
    obtain ⟨p, hmem, hpd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
    have h1 : m ≤ p + 1 := Nat.le_of_dvd (by omega) hpd
    have h2 : p ≤ m := le_max' S p hmem
    obtain ⟨u,hu'⟩ := hp.odd_of_ne_two (hs m hm).2
    obtain ⟨v,hv⟩ := (hs p hmem).1.odd_of_ne_two (hs p hmem).2
    have hm' : p = m := by omega
    rw [hm'] at hpd
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl m)).mp hpd)
  have hmdiv : m ∣ (a / a.gcd b) * ∏ p ∈ S, (p+1) := by
    rw [hc]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) hm) _
  have hm' : m ∈ (a / a.gcd b).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hmdiv).resolve_right hn, hu.ne'⟩
  have hsub : (a / a.gcd b).primeFactors ⊆ S := by
    intro p hmem
    have hpn := Nat.prime_of_mem_primeFactors hmem
    obtain ⟨q, hq, hdiv⟩ := (hpn.prime.dvd_finsetProd_iff _).mp
      ((Nat.dvd_of_mem_primeFactors hmem).trans hd)
    exact ((Nat.prime_dvd_prime_iff_eq hpn (hs q hq).1).mp hdiv).symm ▸ hq
  have hnu : (a / a.gcd b).primeFactors.Nonempty := ⟨m, hm'⟩
  have hmax : (a / a.gcd b).primeFactors.max' hnu = m := by
    apply le_antisymm
    · exact le_max' S _ (hsub (max'_mem _ hnu))
    · exact le_max' _ _ hm'
  rw [← coe_max' hnu, hmax, show m = S.max' h from rfl]
  rfl
