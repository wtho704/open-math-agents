import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1

/-!
# Large seed primes and large primes congruent to 31 modulo 32

H1 is a divisibility theorem about arbitrary finite prime sets and any natural F.
For fixed c and K, primes of F above a uniform bound can be charged one-for-one
to members of the support above K congruent to 31 modulo 32. Its proof consumes
the odd parts of prime successors in increasing order. A genuinely composite
successor cost lowers the number of unmarked prime factors, and unary costs
outside the exceptional class stay in finite closures.

H2 asks for the remaining arithmetic bound only on members of this one residue
class. The other fifteen odd residue classes can have arbitrarily large members.
A prime congruent to 31 modulo 32 cannot itself divide 2^a+1. This changes which
prime factors have to be controlled. @ubuwaits supplied the divisibility of the
seed and the odd successor product in Erdos1052.erdos_1052.R2.H2.R2.
-/
-- Credit: @wtho704

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R2

/-- Transfer the upper tail of any unpaid factor to a single residue class of the support. -/
def H1 : Prop :=
  ∀ c K : ℕ, 0 < c → ∃ B : ℕ, ∀ (F : ℕ) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime) →
    F * (∏ p ∈ S, ordCompl[2] (1+p)) ∣ c * ∏ p ∈ S, p →
    (F.primeFactors.filter (fun p => B < p)).card ≤
      (S.filter (fun p => K < p ∧ p % 32 = 31)).card

/-- Control the second largest exceptional simple prime in the balanced completions. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      Nat.gcd (2^a+1) (∏ q ∈ S, ordCompl[2] (1+q)) ≤ Nat.sqrt c →
      (S.filter (fun p => K < p ∧ p % 32 = 31)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1.H2 := by
  intro transfer exceptional c hc powerful
  obtain ⟨K, hK⟩ := exceptional c hc powerful
  obtain ⟨B, hB⟩ := transfer c K hc.pos
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hinter hS balance hgcd
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0<a) hc S balance
  exact (hB (2^a+1) S (fun p hp => (hS p hp).1) budget).trans
    (hK a S ha hcard hinter hS balance hgcd)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R2

