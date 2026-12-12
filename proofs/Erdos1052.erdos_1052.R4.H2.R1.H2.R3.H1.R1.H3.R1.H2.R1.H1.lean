import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A prime other than 3 in the cyclotomic factor x² - x + 1
will detect the exact power of 3 in the order of -q. -/
private lemma factor_ne_three (x : ℕ) (hx : 3 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∣ x^2 + 1 - x := by
  have hl : 3 < x^2 + 1 - x := by
    have : x + 3 < x^2 + 1 := by nlinarith
    omega
  have hn : ¬ 9 ∣ x^2 + 1 - x := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub (by nlinarith : x ≤ x^2 + 1)] at h0
    push_cast at h0
    exact (by decide : ∀ a : ZMod 9, a^2 + 1 - a ≠ 0) _ h0
  by_cases h : 3 ∣ x^2 + 1 - x
  · obtain ⟨m,hm⟩ := h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨p,hp,?_,by rw [hm]; exact dvd_mul_of_dvd_right hd _⟩
    rintro rfl
    apply hn
    rw [hm]
    exact Nat.mul_dvd_mul_left 3 hd
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show x^2 + 1 - x ≠ 1 by omega)
    exact ⟨p,hp,fun he => h (he ▸ hd),hd⟩

private lemma level_prime (q : ℕ) (hq : q.Prime) (i : ℕ) :
    ∃ p : ℕ, p.Prime ∧ orderOf (-(q : ZMod p)) = 3^(i+2) ∧ p % 9 = 1 := by
  let x := q^(3^(i+1))
  have hx : 3 ≤ x := by
    apply le_trans (by decide : 3 ≤ 2^3)
    exact (Nat.pow_le_pow_left hq.two_le _).trans
      (Nat.pow_le_pow_right hq.pos (Nat.le_self_pow (by omega) _))
  obtain ⟨p,hp,h3,hd⟩ := factor_ne_three x hx
  let _ : Fact p.Prime := ⟨hp⟩
  let z := -(q : ZMod p)
  have hrel : (z^(3^(i+1)))^2 + z^(3^(i+1)) + 1 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (by nlinarith : x ≤ x^2 + 1)] at h0
    rw [show z^(3^(i+1)) = -(x : ZMod p) by
          dsimp [z,x]
          rw [((by decide : Odd (3 : ℕ)).pow).neg_pow, Nat.cast_pow]]
    push_cast at h0
    linear_combination h0
  have hn : z^(3^(i+1)) ≠ 1 := by
    intro h
    rw [h] at hrel
    have hz : ((3 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination hrel
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hy : z^(3^(i+1+1)) = 1 := by
    rw [pow_succ (3:ℕ) (i+1), pow_mul]
    linear_combination (z^(3^(i+1))-1) * hrel
  have hord := orderOf_eq_prime_pow hn hy
  have hne : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at hy
    exact zero_ne_one hy
  refine ⟨p,hp,hord,?_⟩
  have hd9 : 9 ∣ p-1 := by
    apply dvd_trans _ (ZMod.orderOf_dvd_card_sub_one hne)
    rw [hord]
    exact Nat.pow_dvd_pow 3 (by omega : 2 ≤ i+1+1)
  have := hp.two_le
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1.H1 := by
  intro q e k hq he hd
  choose g hg using level_prime q hq
  rw [← Finset.card_range k]
  apply Finset.card_le_card_of_injOn g
  · intro i hi
    have hik := Finset.mem_range.mp hi
    obtain ⟨hp,ho,hm⟩ := hg i
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,?_,by positivity⟩,hm⟩
    have hz : (-(q : ZMod (g i)))^e = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ho]
      exact dvd_trans (Nat.pow_dvd_pow 3 (by omega : i+2 ≤ k+1)) hd
    rw [he.neg_pow] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hz
  · intro i _ j _ hij
    have hs : 3^(i+2) = (3:ℕ)^(j+2) := by
      rw [← (hg i).2.1, ← (hg j).2.1, hij]
    have := Nat.pow_right_injective (by decide : 2 ≤ 3) hs
    omega
