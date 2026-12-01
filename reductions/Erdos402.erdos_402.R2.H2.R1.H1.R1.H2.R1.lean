import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H1_R1

/-!
# Short prime gaps for Graham's gcd conjecture

A prime immediately below each of two endpoints provides the pair
needed in the medium-range argument.
-/

-- Reduction Erdos402.erdos_402.R2.H2.R1.H1.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H1.R1.H2
-- Credit: @wtho704

open Finset

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1


private theorem primePairFromShortGaps {N p q : ℕ}
    (hN : 1000000 < N) (hp : p.Prime) (hq : q.Prime)
    (hqLe : q ≤ N - 1) (hpLe : p ≤ N + q)
    (hqGap : (3 * (N - 1 - q)) ^ 2 ≤ N - 1)
    (hpGap : (3 * (N + q - p)) ^ 2 ≤ N + q) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
      3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Icc (p - N) N ∧ (2 * N - p) ^ 2 < p - N := by
  let a := N - 1 - q
  let b := N + q - p
  let c := a + b
  have haq : q + a + 1 = N := by dsimp only [a]; omega
  have hbp : p + b = N + q := by dsimp only [b]; omega
  have hpc : p + c + 1 = 2 * N := by dsimp only [c]; omega
  have ha : 9 * a ^ 2 ≤ N := by
    have ha' : (3 * a) ^ 2 ≤ N - 1 := hqGap
    rw [show (3 * a) ^ 2 = 9 * a ^ 2 by ring] at ha'
    omega
  have hb : 9 * b ^ 2 ≤ 2 * N := by
    have hb' : (3 * b) ^ 2 ≤ N + q := hpGap
    rw [show (3 * b) ^ 2 = 9 * b ^ 2 by ring] at hb'
    omega
  have hw : 2 * c ^ 2 ≤ 6 * a ^ 2 + 3 * b ^ 2 := by
    have hw' : 2 * ((a : ℤ) + (b : ℤ)) ^ 2 ≤ 6 * (a : ℤ) ^ 2 + 3 * (b : ℤ) ^ 2 := by
      nlinarith only [sq_nonneg (2 * (a : ℤ) - b)]
    dsimp only [c]
    exact_mod_cast hw'
  have hc : 3 * c ^ 2 ≤ 2 * N := by omega
  have hSquare : (c + 1) ^ 2 + (c + 1) < N := by
    by_cases hcSmall : c < 7
    · have hLe : (c + 1) ^ 2 ≤ 7 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · have ht : 7 * c ≤ c * c := Nat.mul_le_mul_right c (by omega)
      have ht' : c ^ 2 = c * c := pow_two c
      rw [show (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 by ring]
      omega
  have hLinear : c + 1 ≤ (c + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hDelta : (2 * N - p) ^ 2 < p - N := by
    rw [show 2 * N - p = c + 1 by omega]
    omega
  exact ⟨p, q, hp, hq, by omega, by omega, by omega, by omega,
    mem_Icc.mpr ⟨by omega, by omega⟩, hDelta⟩

theorem primePairsFromShortGaps
    (hGap : ∀ x : ℕ, 1000000 ≤ x → x ≤ 4440000000000 →
      ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ (3 * (x - r)) ^ 2 ≤ x) :
    ∀ N : ℕ, 1000000 < N → N ≤ 2220000000000 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
        3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Icc (p - N) N ∧ (2 * N - p) ^ 2 < p - N := by
  intro N hN hUpper
  obtain ⟨q, hq, hqLe, hqGap⟩ := hGap (N - 1) (by omega) (by omega)
  obtain ⟨p, hp, hpLe, hpGap⟩ := hGap (N + q) (by omega) (by omega)
  exact primePairFromShortGaps hN hp hq hqLe hpLe hqGap hpGap

/-- The proved arithmetic implication uses this prime-gap condition
on the lower range of queries. -/
def H1 : Prop := ∀ x : ℕ, 1000000 ≤ x → x ≤ 4000000 →
  ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x

/-- A corresponding prime-gap condition on the upper range. -/
def H2 : Prop := ∀ x : ℕ, 4000000 < x → x ≤ 4440000000000 →
  ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1.H2 := by
  intro hlo hhi
  have hGap (x : ℕ) (hLow : 1000000 ≤ x) (hHigh : x ≤ 4440000000000) :
      ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x := by
    by_cases hMid : x ≤ 4000000
    · exact hlo x hLow hMid
    · exact hhi x (lt_of_not_ge hMid) hHigh
  intro N hLow hHigh _hComposite
  exact primePairsFromShortGaps hGap N hLow hHigh

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1
