import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Finset

private lemma large_odd_part (a p : ℕ) (hp : p.Prime) (hd : p ∣ 2^a+1) (hn : p ≠ 3) :
    2 ≤ ordCompl[2] (1+p) := by
  by_contra! h
  have ho : ordCompl[2] (1+p) = 1 := by
    have := Nat.ordCompl_pos 2 (show 1 + p ≠ 0 by omega)
    omega
  let k := (1+p).factorization 2
  have he : 2^k = 1+p := by
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    rw [ho, mul_one] at hmul
    exact hmul
  have hk : k.Prime := by
    apply Nat.Prime.of_mersenne
    rw [show mersenne k = p by unfold mersenne; omega]
    exact hp
  have hk2 : k ≠ 2 := by
    intro h2
    rw [h2] at he
    norm_num at he
    omega
  have ha : (2 : ZMod p)^a = -1 := by
    rw [← add_eq_zero_iff_eq_neg]
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hk' : (2 : ZMod p)^k = 1 := by
    have hx := congrArg (fun t : ℕ => (t : ZMod p)) he
    simpa using hx
  have heq : (-1 : ZMod p) = 1 := by
    calc
      _ = (-1 : ZMod p)^k := (hk.odd_of_ne_two hk2).neg_one_pow.symm
      _ = ((2 : ZMod p)^a)^k := by rw [ha]
      _ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hk', one_pow]
  have h2 : p ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff 2 p).mp
    have hx : (1 : ZMod p) + 1 = 0 := by nth_rw 1 [← heq]; simp
    simpa [one_add_one_eq_two] using hx
  have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  have h4 : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk.two_le
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro a d c _hd hc
  let Q := c.primeFactors.erase 3
  have hb (T : Finset ℕ) (hT : T ⊆ Q) :
      T.card + 1 ≤ ordCompl[2] (∏ p ∈ T, (1+p)) := by
    induction T using Finset.induction_on with
    | empty => norm_num
    | @insert p T hp ih =>
      obtain ⟨hne, hm⟩ := mem_erase.mp (hT (mem_insert_self _ _))
      have hval := large_odd_part a p (Nat.prime_of_mem_primeFactors hm)
        ((Nat.dvd_of_mem_primeFactors hm).trans hc) hne
      have hrec := ih (fun x hx => hT (mem_insert_of_mem hx))
      rw [card_insert_of_notMem hp, prod_insert hp, Nat.ordCompl_mul]
      exact (show T.card + 1 + 1 ≤ 2 * (T.card+1) by omega).trans (Nat.mul_le_mul hval hrec)
  have hdvd : (∏ p ∈ Q, (1+p)) ∣ (1+d) * ∏ p ∈ c.primeFactors, (1+p) :=
    dvd_mul_of_dvd_right (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)) _
  have hpos : (1+d) * (∏ p ∈ c.primeFactors, (1+p)) ≠ 0 :=
    mul_ne_zero (by omega) (prod_ne_zero_iff.mpr fun _ _ => by omega)
  have hle := (hb Q (Subset.refl _)).trans
    (Nat.le_of_dvd (Nat.ordCompl_pos 2 hpos) (Nat.ordCompl_dvd_ordCompl_of_dvd hdvd 2))
  have hcard : c.primeFactors.card ≤ Q.card + 1 := by
    calc
      _ ≤ (insert 3 Q).card := by
        apply card_le_card
        intro p hp
        by_cases hx : p = 3
        · exact mem_insert.mpr (.inl hx)
        · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hx,hp⟩))
      _ ≤ _ := card_insert_le _ _
  exact (hcard.trans hle).trans (Nat.le_succ _)
