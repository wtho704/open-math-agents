import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import TowerCollisionCertificates

/-!
# A sieve for binary exponents of unitary perfect numbers

In the branch of Erdős 1052 where three is the only repeated odd prime
and its exponent is 764, write the binary exponent as 8m with m odd.
The odd cofactor m avoids every prime power in the certificate table.
More than 20.2 percent of all odd cofactors are excluded in each period.

The divisor inequality and the prime-weight recurrence are from
@Pixelstorm44's upstream reduction #55485. TowerCollisionCertificates
supplies the 184 explicit prime powers and the period count. Compile that
file first and include its .olean directory on LEAN_PATH alongside the
upstream reduction modules.
-/

namespace Erdos1052TowerCertificates

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- The cofactors m that actually occur in this branch of the unitary perfect problem. -/
def Occurs (m : ℕ) : Prop :=
  Odd m ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) ∧
    n.factorization 3 = 764 ∧ padicValNat 2 n = 8*m

private theorem common_weights :
    ∃ W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ,
      (∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
        (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
        (∀ r : ℕ, r.Prime → 3 < r → W g b c r = g r + W g b c (r+1))) ∧
      ∀ m, Occurs m → DivisorBudgets W m := by
  refine ⟨_,fun g b c => ⟨weight_two g b c,weight_three g b c,
      fun _ _ hx hy => weight_mul g b c hx hy,
      fun _ pr hi => (weight_successor g b c pr hi).symm⟩,?_⟩
  · intro m h
    obtain ⟨odd,n,perfect,support,three,two⟩ := h
    exact divisor_budgets_of_fits _ (fun d hd => fits_divisors perfect support three odd two hd)

theorem unitary_cofactor_excludes_power {m q j : ℕ} (hm : Occurs m)
    (table : (q,j) ∈ certifiedPowers) : ¬ q^j ∣ m := by
  obtain ⟨W,laws,budgets⟩ := common_weights
  exact forbidden_prime_power W laws (budgets m hm) table

open scoped Classical in
theorem unitary_cofactor_density (a : ℕ) :
    1000 * ((Finset.Ico a (a+2*firstPrimes.prod)).filter Occurs).card <
      798 * firstPrimes.prod := by
  classical
  obtain ⟨W,laws,budgets⟩ := common_weights
  have sub : ((Finset.Ico a (a+2*firstPrimes.prod)).filter Occurs)
      ⊆ ((Finset.Ico a (a+2*firstPrimes.prod)).filter (fun m => Odd m ∧ DivisorBudgets W m)) := by
    intro m hm
    obtain ⟨range,occurs⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨range,occurs.1,budgets m occurs⟩
  exact (Nat.mul_le_mul_left 1000 (Finset.card_le_card sub)).trans_lt (cofactor_density W laws a)

end Erdos1052TowerCertificates
