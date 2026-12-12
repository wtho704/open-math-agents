import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The unitary product formula, following the argument
of @Timochouk from the LTS Wiki. -/

namespace FiniteUnitary

-- The unitary divisor sum is multiplicative on coprime arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L17 (via LTS Wiki)
theorem usig_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Nat.Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Nat.Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun u hu v hv huv =>
    hxy.mul_injOn_divisors hu hv huv), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := (Nat.mem_divisors.mp ha).1
  have hby := (Nat.mem_divisors.mp hb).1
  have e1 : Nat.Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (Nat.div_dvd_of_dvd hby)
  have e2 : Nat.Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (Nat.div_dvd_of_dvd hax)
  have key : Nat.Coprime (a * b) (x * y / (a * b)) ↔
      Nat.Coprime a (x / a) ∧ Nat.Coprime b (y / b) := by
    rw [← Nat.div_mul_div_comm hax hby, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Nat.Coprime a (x / a) <;> by_cases h2 : Nat.Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L41 (via LTS Wiki)
theorem usig_one : (∑ d ∈ (1 : ℕ).divisors, if Nat.Coprime d (1 / d) then d else 0) = 1 := by
  simp

-- On a prime power only the trivial divisors `1` and `p ^ k` are unitary.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L45 (via LTS Wiki)
theorem usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Nat.Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range j,
      (if Nat.Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega), Nat.coprime_self]
    exact hp.one_lt.ne'
  rw [Finset.sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

-- Product formula: the unitary divisor sum is the product of `1 + p ^ a` over `p ^ a ∥ n`.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L62 (via LTS Wiki)
theorem usig_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  refine (Nat.multiplicative_factorization
    (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
    (fun x y hxy => usig_mul_of_coprime hxy) usig_one hn).trans ?_
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
  exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)

-- A unitary perfect number has unitary divisor sum `2 n`.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L73 (via LTS Wiki)
theorem usig_of_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
    ← Finset.sum_filter, hset, hs,
    Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

-- The prime powers exactly dividing `n` multiply back to `n`.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L92 (via LTS Wiki)
theorem prod_ppow_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

-- Balance equation: `∏ (1 + p ^ a) = 2 n` over `p ^ a ∥ n` for a unitary perfect `n`.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H3.lean#L98 (via LTS Wiki)
theorem balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← usig_eq_prod h.2.ne']
  exact usig_of_perfect h

end FiniteUnitary

-- Two shifted terms cannot both contribute an odd prime of exponent one.
private lemma unique_source (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hfac : n.factorization p = 1)
    (a : ℕ) (ha : a ∈ n.primeFactors) (b : ℕ) (hb : b ∈ n.primeFactors)
    (hpa : p ∣ 1+a^n.factorization a) (hpb : p ∣ 1+b^n.factorization b) :
    a = b := by
  have hprime := (Nat.mem_primeFactors.mp hp).1
  by_contra hne
  have hsub : ({a,b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb
  have hd : p^2 ∣ 2*n := by
    rw [← FiniteUnitary.balance_eq hn, pow_two]
    apply dvd_trans (mul_dvd_mul hpa hpb)
    simpa [hne] using Finset.prod_dvd_prod_of_subset _ _
      (fun q => 1 + q ^ n.factorization q) hsub
  have hnd : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
  have hl := (hprime.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, hfac] at hl
  omega


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro n hn
  let S := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
  let P := fun p : ℕ => ∀ q ∈ S, ¬ q ∣ p + 1
  let w := fun p : ℕ => 1 / ((p : ℚ) - 1)
  let T := S.filter fun p => ¬ P p
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨hm,hm3,he⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm,by omega,he⟩
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < (p : ℚ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (hs p hp).1.one_lt)
  have get (p : ℕ) (hp : p ∈ T) : ∃ q ∈ S, q ∣ p+1 := by
    have h := (Finset.mem_filter.mp hp).2
    unfold P at h
    push Not at h
    exact h
  choose! g hg using get
  have hinj : Set.InjOn g (T : Set ℕ) := by
    intro a ha b hb he
    have ham := (Finset.mem_filter.mp ha).1
    have hbm := (Finset.mem_filter.mp hb).1
    obtain ⟨hp,hpa⟩ := hg a ha
    have hpb := (hg b hb).2
    rw [← he] at hpb
    apply unique_source n hn (g a) (Finset.mem_filter.mp hp).1
      (hs _ hp).2.1 (hs _ hp).2.2 a (Finset.mem_filter.mp ham).1 b (Finset.mem_filter.mp hbm).1
    · rwa [(hs _ ham).2.2,pow_one,add_comm]
    · rwa [(hs _ hbm).2.2,pow_one,add_comm]
  have hsub : T.image g ⊆ S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (hg p hp).1
  have hsum : 2 * (∑ p ∈ T, w p) ≤ ∑ p ∈ S, w p := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q hq _ => div_nonneg zero_le_one (hpos _ hq).le))
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hq,hd⟩ := hg p hp
    have hsp := (Finset.mem_filter.mp hp).1
    obtain ⟨a,ha⟩ := (hs p hsp).1.odd_of_ne_two (hs p hsp).2.1
    obtain ⟨b,hb⟩ := (hs _ hq).1.odd_of_ne_two (hs _ hq).2.1
    obtain ⟨k,hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    have hle : 2 * g p ≤ p+1 := by
      rw [hk,mul_comm]
      exact Nat.mul_le_mul_left _ hk2
    have hr : (2 : ℚ) * g p ≤ (p : ℚ)+1 := by exact_mod_cast hle
    unfold w
    rw [← mul_div_assoc,div_le_div_iff₀ (hpos _ hsp) (hpos _ hq)]
    linarith
  have h := Finset.sum_filter_add_sum_filter_not S P w
  change (∑ p ∈ S, w p) ≤ 2 * ∑ p ∈ S.filter P, w p
  unfold T at hsum
  linarith
