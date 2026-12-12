import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1
import Mathlib

open Finset

private lemma prime_not_three (u : ℕ) (h : 3 < u) (h9 : ¬ 9 ∣ u) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∣ u := by
  by_cases hd : 3 ∣ u
  · obtain ⟨v, rfl⟩ := hd
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    refine ⟨p, hp, ?_, dvd_mul_of_dvd_right hd 3⟩
    intro he
    subst p
    obtain ⟨w, rfl⟩ := hd
    exact h9 ⟨w, by ring⟩
  · obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
    exact ⟨p, hp, by rintro rfl; contradiction, hp'⟩

private lemma fresh_factor (b : ℕ) (hb : 2 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ p % 9 = 1 ∧ p ∣ 1 + (b ^ 3) ^ 3 ∧ ¬ p ∣ 1 + b ^ 3 := by
  let x := b ^ 3
  let u := x ^ 2 + 1 - x
  have hx : 8 ≤ x := by exact Nat.pow_le_pow_left hb 3
  have hs : x ≤ x ^ 2 + 1 := by nlinarith
  have hu : 3 < u := by unfold u; rw [Nat.lt_sub_iff_add_lt]; nlinarith
  have h9 : ¬ 9 ∣ u := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold u
    rw [Nat.cast_sub hs, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    exact (show ∀ z : ZMod 9, z ^ 2 + 1 - z ≠ 0 by decide) _
  obtain ⟨p, hp, hp3, hd⟩ := prime_not_three u hu h9
  have : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := b
  have hz : (y ^ 3) ^ 2 + 1 - y ^ 3 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff] at hd
    unfold u at hd
    rw [Nat.cast_sub hs, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
    simpa only [x, y, Nat.cast_pow] using hd
  have hcube : (y ^ 3) ^ 3 = -1 := by
    linear_combination (y ^ 3 + 1) * hz
  have he18 : y ^ 18 = 1 := by
    rw [show 18 = 3 * 3 * 2 by decide, pow_mul, pow_mul, hcube]
    norm_num
  have he6 : y ^ 6 ≠ 1 := by
    intro he
    have hsq : (y ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact he
    have hy : y ^ 3 = 2 := by linear_combination hsq - hz
    have h3 : (3 : ZMod p) = 0 := by rw [hy] at hsq; linear_combination hsq
    have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num; exact h3)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3)
  have hy : y ≠ 0 := by
    intro he
    rw [he] at he18
    norm_num at he18
  have horder (d : ℕ) (hd : d ∣ 18) (hn : ¬ d ∣ 6) : 9 ∣ d := by
    have hle := Nat.le_of_dvd (by decide : 0 < 18) hd
    interval_cases d <;> norm_num at *
  have hdp : 9 ∣ p - 1 :=
    (horder (orderOf y) (orderOf_dvd_of_pow_eq_one he18)
      (mt orderOf_dvd_iff_pow_eq_one.mp he6)).trans
        (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy))
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hdp).symm
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
    change 1 + (y ^ 3) ^ 3 = 0
    rw [hcube]; ring
  · intro hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hd
    have hneg : y ^ 3 = -1 := by rw [← add_eq_zero_iff_eq_neg, add_comm]; exact hd
    apply he6
    rw [show 6 = 3 * 2 by decide, pow_mul, hneg]
    norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1.H1 := by
  intro q e k hq ho hd
  let F (N : ℕ) := N.primeFactors.filter (fun p => p % 9 = 1)
  have hmono {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : F a ⊆ F b :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono h hb)
  have grow (j : ℕ) : j ≤ (F (1 + q ^ (3 ^ (j + 1)))).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let b := q ^ (3 ^ j)
      have hb : 2 ≤ b := one_lt_pow₀ hq.one_lt (by positivity)
      obtain ⟨p, hp, hr, hnew, hold⟩ := fresh_factor b hb
      have hpow : q ^ (3 ^ (j + 1)) = b ^ 3 := by rw [pow_succ, pow_mul]
      rw [hpow] at ih
      rw [pow_succ 3 (j+1), pow_mul, hpow]
      have hdvd : 1 + b ^ 3 ∣ 1 + (b ^ 3) ^ 3 := by
        simpa using (show Odd 3 by decide).nat_add_dvd_pow_add_pow 1 (b ^ 3)
      have hm : p ∉ F (1 + b ^ 3) :=
        fun h => hold (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1
      have hsub : insert p (F (1 + b ^ 3)) ⊆ F (1 + (b ^ 3) ^ 3) := by
        apply Finset.insert_subset
        · exact mem_filter.mpr ⟨hp.mem_primeFactors hnew (by positivity), hr⟩
        · exact hmono hdvd (by positivity)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hm] at hc
      exact (Nat.succ_le_succ ih).trans hc
  apply (grow k).trans
  apply Finset.card_le_card
  apply hmono _ (by positivity)
  obtain ⟨r, hr⟩ := hd
  rw [hr] at ho ⊢
  rw [pow_mul]
  simpa only [one_pow] using (Nat.odd_mul.mp ho).2.nat_add_dvd_pow_add_pow 1 (q ^ 3 ^ (k + 1))
