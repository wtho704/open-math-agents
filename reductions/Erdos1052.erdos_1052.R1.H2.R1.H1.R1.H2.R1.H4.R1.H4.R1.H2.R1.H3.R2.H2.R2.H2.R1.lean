import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2

/-!
# Least-prime reduction of the repeated-257 branch

The support families come from #48459. The structural hypothesis combines
the exact least-prime alternatives from desk note #249728 with stronger
exponent restrictions and the existence of a large prime supplying 257.
The remaining hypotheses each address one of the three prescribed supports.

Exact lower-weight comparisons in the reduction exclude the other supports
where they are incompatible and make the extra pairs disjoint in the two
607 families.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)

/-- The exponent restrictions and the least additional simple prime in each family. -/
def H1 : Prop :=
  ∀ (a e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ((2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) →
    24 ≤ a → 32 ≤ e → a % 16 = 8 → e % 1024 = 0 → {3, 5, 7, 19, 31, 223} ⊆ P → 13 ∉ P → 257 ∉ P →
    1928 ≤ a ∧ (e % 2048 = 1024 ∨ e % 524288 = 0) ∧ (e = 1024 ∨ 5120 ≤ e) ∧
    (∃ r ∈ P,
      (if 524288 ≤ e then 2147483648 else if e = 1024 then 4194304 else 20971520) ≤ r ∧
      257 ∣ r + 1) ∧
    ({3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P →
      ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ∈ ([7933, 8191] : List ℕ) ∧
        ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ≤ q) ∧
    ({3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P →
      ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([8191, 8221] : List ℕ) ∧
        ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q) ∧
    ({3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P →
      ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([7927, 8191] : List ℕ) ∧
        ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q)

/-- The bound for the 607 family containing 3967. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ((2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) →
    (e % 2048 = 1024 ∨ e % 524288 = 0) → (e = 1024 ∨ 5120 ≤ e) → 32 ≤ e →
    a % 16 = 8 → 1928 ≤ a → (∃ r ∈ P,
      (if 524288 ≤ e then 2147483648 else if e = 1024 then 4194304 else 20971520) ≤ r ∧
      257 ∣ r + 1) →
    {3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P → Disjoint P {13, 257, 991, 4111} →
    ¬ (7933 ∈ P ∧ 8191 ∈ P) →
    ∀ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ∈ ([7933, 8191] : List ℕ) →
      (∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ≤ q) → a ≤ A

/-- The bound for the 607 family containing 4111. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ((2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) →
    (e % 2048 = 1024 ∨ e % 524288 = 0) → (e = 1024 ∨ 5120 ≤ e) → 32 ≤ e →
    a % 16 = 8 → 1928 ≤ a → (∃ r ∈ P,
      (if 524288 ≤ e then 2147483648 else if e = 1024 then 4194304 else 20971520) ≤ r ∧
      257 ∣ r + 1) →
    {3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P → Disjoint P {13, 257, 991, 3967} →
    ¬ (8191 ∈ P ∧ 8221 ∈ P) →
    ∀ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([8191, 8221] : List ℕ) →
      (∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q) → a ≤ A

/-- The bound for the 991 family containing both 1783 and 4111. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ((2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) →
    (e % 2048 = 1024 ∨ e % 524288 = 0) → (e = 1024 ∨ 5120 ≤ e) → 32 ≤ e →
    a % 16 = 8 → 1928 ≤ a → (∃ r ∈ P,
      (if 524288 ≤ e then 2147483648 else if e = 1024 then 4194304 else 20971520) ≤ r ∧
      257 ∣ r + 1) →
    {3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P → Disjoint P {13, 257, 607} →
    ∀ p ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([7927, 8191] : List ℕ) →
      (∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q) → a ≤ A

section

private theorem exclude_prime {a e r : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (hS : S ⊆ P) (hw : (2 : ℚ) ≤ ∏ p ∈ insert r S, (1 + 1 / (p : ℚ))) :
    r ∉ P := fun hr => lower_kill hP (by norm_num) E
      (Finset.insert_subset_iff.mpr ⟨hr, hS⟩) hw

private theorem exclude_pair {a e r s : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (hS : S ⊆ P)
    (hw : (2 : ℚ) ≤ ∏ p ∈ insert r (insert s S), (1 + 1 / (p : ℚ))) :
    ¬ (r ∈ P ∧ s ∈ P) := fun ⟨hr, hs⟩ => lower_kill hP (by norm_num) E
      (Finset.insert_subset_iff.mpr ⟨hr, Finset.insert_subset_iff.mpr ⟨hs, hS⟩⟩) hw

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2.H2 := by
  rintro hSupport ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  let A := max 8 (max A2 (max A3 A4))
  have hA2' : A2 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3' : A3 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA4' : A4 ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A, ?_⟩
  intro n hn hRepeated he hm h3 h5 h7 h13 h19 h31 h223 cases
  by_cases ha : 24 ≤ padicValNat 2 n
  · have hn0 := hn.2.ne'
    have hz : Nat.Prime 257 := by norm_num
    have hzsquare := ((hRepeated 257).mpr rfl).2.2
    have he2 := (hz.pow_dvd_iff_le_factorization hn0).mp hzsquare
    have he32 : 32 ≤ n.factorization 257 := by omega
    have hzmem := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 257 two_ne_zero).trans hzsquare, hn0⟩
    have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p = 1 := by
      intro p hp hp2 hpz
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
      by_contra hbad
      exact hpz ((hRepeated p).mp ⟨hpp, hp2,
        (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzmem (by decide) hsimple
    rw [Nat.factorization_def n Nat.prime_two] at E
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257} : Finset ℕ))
    have mem_of_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 257)
        (hd : p ∣ n) : p ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩⟩,
        fun he => hz (Finset.mem_singleton.mp he)⟩
    have hp13 : 13 ∉ P := fun hp => h13 (Nat.dvd_of_mem_primeFactors
      (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
    have hp257 : 257 ∉ P := by simp [P]
    have hp3 := mem_of_dvd (by norm_num) (by decide) (by decide) h3
    have hp5 := mem_of_dvd (by norm_num) (by decide) (by decide) h5
    have hp7 := mem_of_dvd (by norm_num) (by decide) (by decide) h7
    have hp19 := mem_of_dvd (by norm_num) (by decide) (by decide) h19
    have hp31 := mem_of_dvd (by norm_num) (by decide) (by decide) h31
    have hp223 := mem_of_dvd (by norm_num) (by decide) (by decide) h223
    have hBase : {3, 5, 7, 19, 31, 223} ⊆ P := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hp3, hp5, hp7, hp19, hp31, hp223⟩
    obtain ⟨ha1928, heGap, heSmall, hSupplier, hLeast3967, hLeast4111, hLeast991⟩ :=
      hSupport (padicValNat 2 n) (n.factorization 257) P hP E ha he32 hm he hBase hp13 hp257
    rcases cases with ⟨h607, h3967 | h4111⟩ | ⟨h991, h1783, h4111⟩
    · have hp607 := mem_of_dvd (by norm_num) (by decide) (by decide) h607
      have hp3967 := mem_of_dvd (by norm_num) (by decide) (by decide) h3967
      have hCore : {3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hp3, hp5, hp7, hp19, hp31, hp223, hp607, hp3967⟩
      obtain ⟨p, hp, hmenu, hmin⟩ := hLeast3967 hCore
      have hno991 : 991 ∉ P :=
        exclude_prime (r := 991) hP E hCore (by decide +kernel)
      have hno4111 : 4111 ∉ P :=
        exclude_prime (r := 4111) hP E hCore (by decide +kernel)
      have hDisj : Disjoint P {13, 257, 991, 4111} := by
        rw [Finset.disjoint_left]
        intro q hqP hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact hp13 hqP
        · exact hp257 hqP
        · exact hno991 hqP
        · exact hno4111 hqP
      have hDisjointExtra : ¬ (7933 ∈ P ∧ 8191 ∈ P) :=
        exclude_pair (r := 7933) (s := 8191) hP E hCore (by decide +kernel)
      exact (hA2 _ _ P hP E heGap heSmall he32 hm ha1928 hSupplier hCore hDisj hDisjointExtra
        p hp hmenu hmin).trans hA2'
    · have hp607 := mem_of_dvd (by norm_num) (by decide) (by decide) h607
      have hp4111 := mem_of_dvd (by norm_num) (by decide) (by decide) h4111
      have hCore : {3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hp3, hp5, hp7, hp19, hp31, hp223, hp607, hp4111⟩
      obtain ⟨p, hp, hmenu, hmin⟩ := hLeast4111 hCore
      have hno991 : 991 ∉ P :=
        exclude_prime (r := 991) hP E hCore (by decide +kernel)
      have hno3967 : 3967 ∉ P :=
        exclude_prime (r := 3967) hP E hCore (by decide +kernel)
      have hDisj : Disjoint P {13, 257, 991, 3967} := by
        rw [Finset.disjoint_left]
        intro q hqP hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact hp13 hqP
        · exact hp257 hqP
        · exact hno991 hqP
        · exact hno3967 hqP
      have hDisjointExtra : ¬ (8191 ∈ P ∧ 8221 ∈ P) :=
        exclude_pair (r := 8191) (s := 8221) hP E hCore (by decide +kernel)
      exact (hA3 _ _ P hP E heGap heSmall he32 hm ha1928 hSupplier hCore hDisj hDisjointExtra
        p hp hmenu hmin).trans hA3'
    · have hp991 := mem_of_dvd (by norm_num) (by decide) (by decide) h991
      have hp1783 := mem_of_dvd (by norm_num) (by decide) (by decide) h1783
      have hp4111 := mem_of_dvd (by norm_num) (by decide) (by decide) h4111
      have hCore : {3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hp3, hp5, hp7, hp19, hp31, hp223, hp991, hp1783, hp4111⟩
      obtain ⟨p, hp, hmenu, hmin⟩ := hLeast991 hCore
      have hno607 : 607 ∉ P :=
        exclude_prime (r := 607) hP E hCore (by decide +kernel)
      have hDisj : Disjoint P {13, 257, 607} := by
        rw [Finset.disjoint_left]
        intro q hqP hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hp13 hqP
        · exact hp257 hqP
        · exact hno607 hqP
      exact (hA4 _ _ P hP E heGap heSmall he32 hm ha1928 hSupplier hCore hDisj
        p hp hmenu hmin).trans hA4'
  · exact (show padicValNat 2 n ≤ 8 by omega).trans (le_max_left _ _)

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R1
