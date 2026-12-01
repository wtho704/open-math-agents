import GrahamShortGaps

/-! The prime-pair conclusion from the Graham reduction through two million. -/

open Finset

namespace GrahamPrimeGaps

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

theorem primePairsUpTo2000000 (N : ℕ) (hLower : 1000000 < N) (hUpper : N ≤ 2000000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
      3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Icc (p - N) N ∧ (2 * N - p) ^ 2 < p - N := by
  obtain ⟨q, hq, hqLe, hqGap⟩ := shortGapsUpTo4000000 (N - 1) (by omega) (by omega)
  obtain ⟨p, hp, hpLe, hpGap⟩ := shortGapsUpTo4000000 (N + q) (by omega) (by omega)
  exact primePairFromShortGaps hLower hp hq hqLe hpLe hqGap hpGap

end GrahamPrimeGaps

#print axioms GrahamPrimeGaps.primePairsUpTo2000000
