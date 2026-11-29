import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1

/-!
# Forced fifth prime and exact cancellation for the prime-17 gap

Write C = 2^57 and let R=(256/459)∏(1+1/p). The first hypothesis asks
whether any admissible support with C/(C+1) ≤ R < 1 must begin with
5, 7, 11, 13, 31. The second concerns only primes at least 32, with an
explicit new odd-part budget 66495 and initial ratio 1048576/1130415.
In the first case removing the five prescribed primes divides the original
cross-products by their common factor 63. This gives the exact remaining
problem, with no loss in the threshold and no maximum prime. The two finite
certificate forests have 21645 and 26675 states respectively.

The prime-17 question is due to @intellicoins1 (#70284). This split follows
the chain and row method of @hkvst (#87843, notes #367708 and #376831),
@adammcarter's path bound, and @sobrien032's prefix work (#363488, #367831).
The complete signed classification by @wtho704 is in desk note #401265.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
open Finset

def H1 : Prop := ∀ U : Finset ℕ,
    (∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547}:Finset ℕ)) →
    (∏ p ∈ U, ((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏ p ∈ U,p) →
    256*(∏ p ∈ U,(p+1)) < 459*(∏ p ∈ U,p) →
    2^57*459*(∏ p ∈ U,p) ≤ (2^57+1)*256*(∏ p ∈ U,(p+1)) →
    ({5,7,11,13,31}:Finset ℕ) ⊆ U ∧
      ∀ p ∈ U, p ∉ ({5,7,11,13,31}:Finset ℕ) → 32 ≤ p

def H2 : Prop := ∀ V : Finset ℕ,
    (∀ p ∈ V, p.Prime ∧ 32 ≤ p ∧ p ∉ ({17,23,137,547}:Finset ℕ)) →
    (∏ p ∈ V, ((p+1)/2^((p+1).factorization 2))) ∣ 66495*(∏ p ∈ V,p) →
    1048576*(∏ p ∈ V,(p+1)) < 1130415*(∏ p ∈ V,p) →
    (2^57+1)*1048576*(∏ p ∈ V,(p+1)) < 2^57*1130415*(∏ p ∈ V,p)

theorem cancel_five (h1 : H1) (h2 : H2) (U : Finset ℕ)
    (pr : ∀ p ∈ U, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547}:Finset ℕ))
    (ledger : (∏ p ∈ U, ((p+1)/2^((p+1).factorization 2))) ∣ 27*(∏ p ∈ U,p))
    (short : 256*(∏ p ∈ U,(p+1)) < 459*(∏ p ∈ U,p)) :
    (2^57+1)*256*(∏ p ∈ U,(p+1)) < 2^57*459*(∏ p ∈ U,p) := by
  by_contra! near
  obtain ⟨sub,low⟩ := h1 U pr ledger short near
  let S : Finset ℕ := {5,7,11,13,31}
  let V := U \ S
  have sv (f : ℕ → ℕ) : (∏ p ∈ V,f p)*(∏ p ∈ S,f p) = ∏ p ∈ U,f p :=
    Finset.prod_sdiff (f:=f) sub
  have pv : ∀ p ∈ V, p.Prime ∧ 32 ≤ p ∧ p ∉ ({17,23,137,547}:Finset ℕ) := by
    intro p hp
    obtain ⟨hu,hs⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(pr p hu).1,low p hu hs,(pr p hu).2.2⟩
  have oddS : (∏ p ∈ S,((p+1)/2^((p+1).factorization 2))) = 63 := by decide +kernel
  have prodS : (∏ p ∈ S,p) = 155155 := by decide +kernel
  have succS : (∏ p ∈ S,(p+1)) = 258048 := by decide +kernel
  rw [← sv (fun p => ((p+1)/2^((p+1).factorization 2))),← sv (fun p : ℕ => p),oddS,prodS] at ledger
  rw [← sv (fun p => p+1),← sv (fun p : ℕ => p),succS,prodS] at short near
  have rv : (∏ p ∈ V,((p+1)/2^((p+1).factorization 2))) ∣ 66495*(∏ p ∈ V,p) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<63)
    convert ledger using 1 <;> ring
  have bv : 1048576*(∏ p ∈ V,(p+1)) < 1130415*(∏ p ∈ V,p) := by
    omega
  have nn := h2 V pv rv bv
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 U _ pr ledger short
  have h := cancel_five h1 h2 U pr ledger short
  let A : ℕ := 256*(∏ p ∈ U,(p+1))
  let B : ℕ := 459*(∏ p ∈ U,p)
  have pos : 0 < B := Nat.mul_pos (by decide : 0<459) (Finset.prod_pos fun p hp => (pr p hp).1.pos)
  have ih : A*(2^57+1) < 2^57*B := by
    simpa only [A,B,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  change (A:ℚ)/(B:ℚ) < 1-1/(2:ℚ)^90
  have rat : (A:ℚ)/(B:ℚ) < (2:ℚ)^57/(2^57+1) := by
    apply (div_lt_div_iff₀ (by exact_mod_cast pos) (by positivity)).mpr
    exact_mod_cast ih
  exact rat.trans (by norm_num)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
