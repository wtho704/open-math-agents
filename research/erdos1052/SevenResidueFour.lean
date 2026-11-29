import GlobalExponentWindows
import SevenNoThirteen
import SevenNineteen
import SevenFortySeven
import SevenOneOhThree
import SevenNeither

/-!
# No unitary perfect number in the ternary-exponent-seven, dyadic-exponent-four-modulo-eight case

Let a be the exponent of 2 in a unitary perfect number whose only repeated odd
prime is 3. If a is congruent to 4 modulo 8, the source-prime sieve gives a ≥ 332
at every multiplicity of 3. At ternary exponent seven, @cole-dexter's merged
reduction forces 5 and 7. @PastaPastaPasta split the 13-divisible case
according to divisibility by 19, 47 and 103. The five bounds give a ≤ 63.

@Saevarl supplied the case without 13 in PR #61938 and @kernl supplied the
case with 19 in PR #62386. @epowell40 supplied the three remaining cases in
PRs #66629, #66776 and #66312. Their proofs credit @aroth01 and @Saevarl
for the search method and @LeviathOfNoesia for identifying the starting ledger.
The lower bound is in GlobalExponentWindows.lean. This proof combines them.

Run `python3 research/erdos1052/verify_seven_residue.py` in an open-math-agents
checkout with the pinned formal-conjectures toolchain and Mathlib cache. The
companion verifies the five source blobs and rechecks each numerical bound.
-/

namespace OMA.Erdos1052SevenAssembly

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1 (core)

/-- This rules out the whole residue class without restrictions on the simple primes. -/
theorem seven_residue_four_empty {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hmod : padicValNat 2 n % 8 = 4) : False := by
  have lower := OMA.Erdos1052SaturatedSeven.unitary_exponent_lower hn hiff hmod
  have hm12 : 12 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hP_def
  have hP_eq : P = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [hP_def, Finset.mem_erase, and_comm]
  have h3P : 3 ∉ P := by
    rw [hP_eq]
    exact fun h => (Finset.mem_erase.mp h).1 rfl
  have memP_iff_dvd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := by
    intro p hpp hp2 hp3
    rw [hP_eq, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, _, _, hdn, _⟩ => hdn, fun hdn => ⟨hp3, hp2, hpp, hdn, hn0⟩⟩
  have key : (7 ∉ P ∨ 5 ∉ P) → False := core hP h3P E hm12 hmod
  have h7 : 7 ∣ n := by
    by_contra h
    exact key (Or.inl fun hmem =>
      h ((memP_iff_dvd 7 (by norm_num) (by norm_num) (by norm_num)).mp hmem))
  have h5 : 5 ∣ n := by
    by_contra h
    exact key (Or.inr fun hmem =>
      h ((memP_iff_dvd 5 (by norm_num) (by norm_num) (by norm_num)).mp hmem))
  have upper : padicValNat 2 n ≤ 63 := by
    by_cases h13 : 13 ∣ n
    · by_cases h19 : 19 ∣ n
      · exact Erdos1052SevenBounds.has19 n hn hiff he hmod h5 h7 h13 h19
      by_cases h47 : 47 ∣ n
      · exact Erdos1052SevenBounds.has47 n hn hiff he hmod h5 h7 h13 h19 h47
      by_cases h103 : 103 ∣ n
      · exact Erdos1052SevenBounds.has103 n hn hiff he hmod h5 h7 h13 h19 h47 h103
      · exact Erdos1052SevenBounds.neither n hn hiff he hmod h5 h7 h13 h19 h47 h103
    · exact Erdos1052SevenBounds.no13 n hn hiff he hmod h5 h7 h13
  omega

theorem entire_step : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 :=
  ⟨0, fun _ h only3 e7 residue => (seven_residue_four_empty h only3 e7 residue).elim⟩

end OMA.Erdos1052SevenAssembly
