import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f912377cac6dc5ebf11814cafd84622372288e62/proofs/Erdos1052.erdos_1052.R2.H2.R5.H1.R2.H1.R2.H1.lean (via LTS Wiki)
-- Use the accepted order calculation in a parallel branch.
private lemma divisor_order : ∀ p : ℕ, p.Prime → 3 < p → ∃ q : ℕ,
    q.Prime ∧ q ∣ 2 ^ p + 1 ∧ orderOf (-2 : ZMod q) = p := by
  intro p hp hp3
  have ho := hp.odd_of_ne_two (by omega)
  have hdiv : 3 ∣ 2 ^ p + 1 := by
    simpa using ho.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m, hm⟩ := hdiv
  have hlarge : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have hqd : q ∣ 2 ^ p + 1 := hm ▸ dvd_mul_of_dvd_right hqm 3
  have hq3 : q ≠ 3 := by
    intro heq
    subst q
    obtain ⟨k, hk⟩ := hqm
    have h9 : 9 ∣ 2 ^ p + 1 := ⟨k, by omega⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h9
    push_cast at hz
    have expand (n : ℕ) : (-2 : ZMod 9) ^ n = 1 - 3 * n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, Nat.cast_succ]
        have nine : (9 : ZMod 9) = 0 := by decide
        linear_combination (n : ZMod 9) * nine
    have e := expand p
    rw [ho.neg_pow] at e
    have zero : ((3 * p : ℕ) : ZMod 9) = 0 := by
      push_cast
      linear_combination e + hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 zero
    have h3p : 3 ∣ p := by omega
    exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).1 h3p)
  refine ⟨q, hq, hqd, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime
  · have hz := (ZMod.natCast_eq_zero_iff _ _).2 hqd
    push_cast at hz
    rw [ho.neg_pow]
    linear_combination -hz
  · intro he
    have hz : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -he
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).1
      ((ZMod.natCast_eq_zero_iff _ _).1 hz))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R1.H1 := by
  intro p hp hp3
  obtain ⟨q,hq,hdiv,hord⟩ := divisor_order p hp hp3
  have h2 : q ≠ 2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 hp.ne_zero)).mp hdiv)
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hz : (-2 : ZMod q) ≠ 0 := by
    intro h
    have h' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using neg_eq_zero.mp h)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have hd : p ∣ q-1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have he : 2 ∣ q-1 := by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two h2
    exact ⟨t, by omega⟩
  have hcop := Nat.coprime_primes Nat.prime_two hp |>.mpr (by omega)
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd he hd
  have hpos := hq.two_le
  refine ⟨q,k,hq,?_,?_,hdiv⟩
  · by_contra! h
    rw [show k = 0 by omega, mul_zero] at hk
    omega
  · rw [mul_right_comm]
    omega
