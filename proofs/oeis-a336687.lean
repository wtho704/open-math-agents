import OMAStatements.S_oeis_a336687
import Mathlib

-- Credit: @wtho704

/-!
Songjia Ren, Proof of a Conjecture in A336687 (2026).
https://oeis.org/A336687/a336687.pdf

Explicit prime-power bounds put every fixed point below 160000. The kernel
checks the possible values of its two divisor counts.
-/

namespace OMA.Ren336687

open ArithmeticFunction Finset

/-- Factors above one in the uniform bound for the fourth power of the divisor count. -/
private def tauBudget (p : ℕ) : ℚ :=
  if p = 2 then 81 / 2 else
  if p = 3 then 256 / 27 else
  if p = 5 then 81 / 25 else
  if p = 7 then 16 / 7 else
  if p = 11 then 16 / 11 else
  if p = 13 then 16 / 13 else 1

private def tauExceptional : Finset ℕ := {2, 3, 5, 7, 11, 13}

private lemma tauBudget_ge_one (p : ℕ) : 1 ≤ tauBudget p := by
  unfold tauBudget
  split_ifs <;> norm_num

private lemma tauBudget_eq_one {p : ℕ} (hp : p ∉ tauExceptional) : tauBudget p = 1 := by
  simp [tauExceptional] at hp
  simp [tauBudget, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]

private lemma tau_step {a : ℕ} (ha : 5 ≤ a) :
    ((a : ℚ) + 2) ^ 4 ≤ 2 * ((a : ℚ) + 1) ^ 4 := by
  have h : (5 : ℚ) ≤ a := by exact_mod_cast ha
  have hratio : (a : ℚ) + 2 ≤ (7 / 6) * ((a : ℚ) + 1) := by linarith
  have hscale : (7 / 6 : ℚ) ^ 4 ≤ 2 := by norm_num
  calc
    _ ≤ ((7 / 6) * ((a : ℚ) + 1)) ^ 4 := by gcongr
    _ = (7 / 6 : ℚ) ^ 4 * ((a : ℚ) + 1) ^ 4 := mul_pow _ _ _
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
private lemma tau_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((a : ℚ) + 1) ^ 4 ≤ tauBudget p * (p : ℚ) ^ a := by
  by_cases hlarge : 17 ≤ p
  · have hb : p ∉ tauExceptional := by simp [tauExceptional]; omega
    rw [tauBudget_eq_one hb, one_mul]
    have h : (a : ℚ) + 1 ≤ (2 : ℚ) ^ a := by
      exact_mod_cast (show a + 1 ≤ 2 ^ a by simpa using Nat.choose_succ_le_two_pow a 1)
    calc
      _ ≤ ((2 : ℚ) ^ a) ^ 4 := by gcongr
      _ = (16 : ℚ) ^ a := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ _ := by gcongr; exact_mod_cast (show 16 ≤ p by omega)
  · induction a with
    | zero => simpa using tauBudget_ge_one p
    | succ a ih =>
      by_cases ha : 5 ≤ a
      · rw [Nat.cast_succ, pow_succ (p : ℚ)]
        have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
        calc
          ((a : ℚ) + 1 + 1) ^ 4 = ((a : ℚ) + 2) ^ 4 := by ring
          _ ≤ 2 * ((a : ℚ) + 1) ^ 4 := tau_step ha
          _ ≤ (p : ℚ) * (tauBudget p * (p : ℚ) ^ a) := by gcongr
          _ = _ := by ring
      · have hp2 := hp.two_le
        interval_cases a <;> interval_cases p <;> norm_num at hp <;> norm_num [tauBudget]

/-- The geometric sum of the powers up to the indicated exponent. -/
private def geometric (p a : ℕ) : ℚ := ∑ i ∈ range (a + 1), (p : ℚ) ^ i

private lemma geometric_succ (p a : ℕ) :
    geometric p (a + 1) = (p : ℚ) * geometric p a + 1 := by
  unfold geometric
  rw [sum_range_succ' (f := fun i => (p : ℚ) ^ i) (a + 1)]
  simp [pow_succ', mul_sum, add_comm]

private lemma geometric_mono (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    geometric p a ≤ geometric p b := by
  unfold geometric
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hab 1))
    (fun _ _ _ => by positivity)

private lemma geometric_ge_one (p a : ℕ) : 1 ≤ geometric p a := by
  have h := geometric_mono p (Nat.zero_le a)
  simpa [geometric] using h

private lemma geometric_growth (p a : ℕ) (c : ℚ)
    (hrate : 1 ≤ (c - 1) * ((p : ℚ) * geometric p a)) (hpow : c ^ 8 ≤ (p : ℚ)) :
    (geometric p (a + 1)) ^ 8 ≤ (p : ℚ) ^ 9 * (geometric p a) ^ 8 := by
  have hg := geometric_ge_one p a
  have hstep : geometric p (a + 1) ≤ c * ((p : ℚ) * geometric p a) := by
    rw [geometric_succ]
    linarith only [hrate]
  calc
    _ ≤ (c * ((p : ℚ) * geometric p a)) ^ 8 := by
      gcongr
      exact (le_of_lt zero_lt_one).trans (geometric_ge_one p _)
    _ = c ^ 8 * ((p : ℚ) ^ 8 * (geometric p a) ^ 8) := by simp only [mul_pow]
    _ ≤ (p : ℚ) * ((p : ℚ) ^ 8 * (geometric p a) ^ 8) := by gcongr
    _ = _ := by ring

private lemma geometric_bound (p start : ℕ) (C : ℚ)
    (hinit : ∀ a ≤ start, (geometric p a) ^ 8 ≤ C * (p : ℚ) ^ (9 * a))
    (hstep : ∀ a, start ≤ a →
      (geometric p (a + 1)) ^ 8 ≤ (p : ℚ) ^ 9 * (geometric p a) ^ 8)
    (a : ℕ) : (geometric p a) ^ 8 ≤ C * (p : ℚ) ^ (9 * a) := by
  induction a with
  | zero => exact hinit 0 (Nat.zero_le _)
  | succ a ih =>
    by_cases ha : start ≤ a
    · calc
        _ ≤ (p : ℚ) ^ 9 * (geometric p a) ^ 8 := hstep a ha
        _ ≤ (p : ℚ) ^ 9 * (C * (p : ℚ) ^ (9 * a)) := by gcongr
        _ = _ := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
    · exact hinit _ (by omega)

private def sigmaBudget (p : ℕ) : ℚ := if p = 2 then 22 else if p = 3 then 10 / 3 else 1

private lemma sigmaBudget_ge_one (p : ℕ) : 1 ≤ sigmaBudget p := by
  unfold sigmaBudget
  split_ifs <;> norm_num

private lemma sigmaBudget_eq_one {p : ℕ} (hp : p ∉ ({2, 3} : Finset ℕ)) :
    sigmaBudget p = 1 := by
  simp at hp
  simp [sigmaBudget, hp.1, hp.2]

private lemma sigma_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (geometric p a) ^ 8 ≤ sigmaBudget p * (p : ℚ) ^ (9 * a) := by
  by_cases h2 : p = 2
  · subst p
    simp only [sigmaBudget]
    refine geometric_bound 2 2 22 ?_ ?_ a
    · intro b hb
      interval_cases b <;> norm_num [geometric, sum_range_succ]
    · intro b hb
      have hg : 7 ≤ geometric 2 b := by
        have h := geometric_mono 2 hb
        norm_num [geometric, sum_range_succ] at h ⊢
        exact h
      apply geometric_growth 2 b (15 / 14)
      · linarith only [hg]
      · norm_num
  by_cases h3 : p = 3
  · subst p
    simp only [sigmaBudget, if_neg (by decide : (3 : ℕ) ≠ 2)]
    refine geometric_bound 3 1 (10 / 3) ?_ ?_ a
    · intro b hb
      interval_cases b <;> norm_num [geometric, sum_range_succ]
    · intro b hb
      have hg : 4 ≤ geometric 3 b := by
        have h := geometric_mono 3 hb
        norm_num [geometric, sum_range_succ] at h ⊢
        exact h
      apply geometric_growth 3 b (13 / 12)
      · linarith only [hg]
      · norm_num
  have hp2 := hp.two_le
  have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have hlarge : (5 : ℚ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
  rw [sigmaBudget_eq_one (by simp [h2, h3])]
  refine geometric_bound p 0 1 ?_ ?_ a
  · intro b hb
    have h : b = 0 := by omega
    simp [h, geometric]
  · intro b _
    apply geometric_growth p b (6 / 5)
    · have hg := geometric_ge_one p b
      have hr : (5 : ℚ) * 1 ≤ (p : ℚ) * geometric p b := by gcongr
      linarith only [hr]
    · exact (by norm_num : (6 / 5 : ℚ) ^ 8 ≤ 5).trans hlarge

private lemma productBudget_le (s extra : Finset ℕ) (budget : ℕ → ℚ)
    (hge : ∀ p, 1 ≤ budget p) (hrest : ∀ p ∉ extra, budget p = 1) :
    (∏ p ∈ s, budget p) ≤ ∏ p ∈ extra, budget p := by
  calc
    _ = ∏ p ∈ s ∩ extra, budget p := by
      symm
      apply prod_subset inter_subset_left
      intro p hp hnot
      exact hrest p (fun he => hnot (mem_inter.mpr ⟨hp, he⟩))
    _ ≤ _ := prod_le_prod_of_subset_of_one_le inter_subset_right
        (fun p _ => (zero_le_one : (0 : ℚ) ≤ 1).trans (hge p)) (fun p _ _ => hge p)

private lemma primePower_product {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact_mod_cast h

private theorem tau_bound (n : ℕ) : n.divisors.card ^ 4 ≤ 5100 * n := by
  by_cases hn : n = 0
  · simp [hn]
  have hfac : (n.divisors.card : ℚ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℚ) + 1) := by
    exact_mod_cast Nat.card_divisors hn
  have hb : (∏ p ∈ n.primeFactors, tauBudget p) ≤ 5100 :=
    (productBudget_le _ _ _ tauBudget_ge_one (fun _ => tauBudget_eq_one)).trans
      (by norm_num [tauExceptional, tauBudget])
  have hq : (n.divisors.card : ℚ) ^ 4 ≤ 5100 * (n : ℚ) := by
    rw [hfac, ← prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (tauBudget p * (p : ℚ) ^ n.factorization p) :=
        prod_le_prod (fun _ _ => by positivity)
          (fun p hp => tau_prime_power (Nat.prime_of_mem_primeFactors hp) _)
      _ = (∏ p ∈ n.primeFactors, tauBudget p) * (n : ℚ) := by
        rw [prod_mul_distrib, primePower_product hn]
      _ ≤ _ := by gcongr
  exact_mod_cast hq

private theorem sigma_bound (n : ℕ) : sigma 1 n ^ 8 ≤ 74 * n ^ 9 := by
  by_cases hn : n = 0
  · simp [hn]
  have hprod : sigma 1 n = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), p ^ i := by
    simpa only [Nat.mul_one] using
      (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)
  have hfac : (sigma 1 n : ℚ) = ∏ p ∈ n.primeFactors, geometric p (n.factorization p) := by
    unfold geometric
    exact_mod_cast hprod
  have hb : (∏ p ∈ n.primeFactors, sigmaBudget p) ≤ 74 :=
    (productBudget_le _ {2, 3} _ sigmaBudget_ge_one (fun _ => sigmaBudget_eq_one)).trans
      (by norm_num [sigmaBudget])
  have hg : ∀ p a, 0 ≤ (geometric p a) ^ 8 := fun p a => by positivity
  have hq : (sigma 1 n : ℚ) ^ 8 ≤ 74 * (n : ℚ) ^ 9 := by
    rw [hfac, ← prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (sigmaBudget p * (p : ℚ) ^ (9 * n.factorization p)) :=
        prod_le_prod (fun p _ => hg p _) (fun _ hp => sigma_prime_power (Nat.prime_of_mem_primeFactors hp) _)
      _ = (∏ p ∈ n.primeFactors, sigmaBudget p) * (n : ℚ) ^ 9 := by
        rw [prod_mul_distrib, ← primePower_product hn, ← prod_pow]
        congr 1
        refine prod_congr rfl fun p _ => ?_
        rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := by gcongr
  exact_mod_cast hq

private abbrev tau (n : ℕ) : ℕ := n.divisors.card

private abbrev sig (n : ℕ) : ℕ := sigma 1 n

private lemma lt_of_pow_le_bound {a b k c : ℕ} (ha : a ^ k ≤ c) (hb : c < b ^ k) :
    a < b :=
  lt_of_not_ge (fun h => hb.not_ge ((Nat.pow_le_pow_left h k).trans ha))

/-- The product equation and the uniform bounds leave only a finite range to search. -/
private lemma fixed_point_lt {m : ℕ} (hm : 0 < m)
    (h : m = tau (sig m) * sig (tau m)) : m < 160000 := by
  have hpower : m ^ 32 ≤ 5100 ^ 17 * 74 ^ 5 * m ^ 18 := by
    calc
      m ^ 32 = (tau (sig m) * sig (tau m)) ^ 32 := congrArg (fun x : ℕ => x ^ 32) h
      _ = (tau (sig m) ^ 4) ^ 8 * ((sig (tau m)) ^ 8) ^ 4 := by ring
      _ ≤ (5100 * sig m) ^ 8 * (74 * (tau m) ^ 9) ^ 4 := by
        gcongr
        · exact tau_bound (sig m)
        · exact sigma_bound (tau m)
      _ = 5100 ^ 8 * (sig m) ^ 8 * (74 ^ 4 * ((tau m) ^ 4) ^ 9) := by ring
      _ ≤ 5100 ^ 8 * (74 * m ^ 9) * (74 ^ 4 * (5100 * m) ^ 9) := by
        gcongr
        · exact sigma_bound m
        · exact tau_bound m
      _ = _ := by ring
  have hcancel : m ^ 14 ≤ 5100 ^ 17 * 74 ^ 5 := by
    have hpos : 0 < m ^ 18 := pow_pos hm _
    have hmul : m ^ 14 * m ^ 18 ≤ 5100 ^ 17 * 74 ^ 5 * m ^ 18 := by
      rwa [← pow_add]
    exact Nat.le_of_mul_le_mul_right hmul hpos
  exact lt_of_pow_le_bound hcancel (by decide : 5100 ^ 17 * 74 ^ 5 < 160000 ^ 14)

private lemma tau_lt {m : ℕ} (hm : m < 160000) : tau m < 170 := by
  apply lt_of_pow_le_bound (k := 4)
    ((tau_bound m).trans (Nat.mul_le_mul_left _ hm.le))
  decide

private lemma tau_sig_power_le (m : ℕ) : tau (sig m) ^ 32 ≤ 5100 ^ 8 * (74 * m ^ 9) := by
  calc
    _ = ((tau (sig m)) ^ 4) ^ 8 := by ring
    _ ≤ (5100 * sig m) ^ 8 := Nat.pow_le_pow_left (tau_bound (sig m)) 8
    _ = 5100 ^ 8 * (sig m) ^ 8 := mul_pow _ _ _
    _ ≤ _ := by gcongr; exact sigma_bound m

private lemma tau_sig_lt {m : ℕ} (hm : m < 160000) : tau (sig m) < 300 := by
  have hb : tau (sig m) ^ 32 ≤ 5100 ^ 8 * (74 * 160000 ^ 9) :=
    (tau_sig_power_le m).trans (by gcongr)
  exact lt_of_pow_le_bound hb (by decide : 5100 ^ 8 * (74 * 160000 ^ 9) < 300 ^ 32)

/-- At a fixed point, the second divisor count is bounded using only the first one. -/
private lemma tau_sig_candidate_bound {m : ℕ} (hm : 0 < m)
    (h : m = tau (sig m) * sig (tau m)) :
    tau (sig m) ^ 23 ≤ 5100 ^ 8 * 74 * sig (tau m) ^ 9 := by
  have hu : 0 < tau (sig m) := by
    change 0 < (sig m).divisors.card
    rw [← sigma_zero_apply]
    exact sigma_pos _ _ (sigma_pos _ _ hm.ne').ne'
  have hp : tau (sig m) ^ 23 * tau (sig m) ^ 9 ≤
      (5100 ^ 8 * 74 * sig (tau m) ^ 9) * tau (sig m) ^ 9 := by
    calc
      _ = tau (sig m) ^ 32 := by ring
      _ ≤ 5100 ^ 8 * (74 * m ^ 9) := tau_sig_power_le m
      _ = _ := by nth_rw 1 [h]; ring
  exact Nat.le_of_mul_le_mul_right hp (pow_pos hu _)

private def tauFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (n.primeFactorsList.count p + 1)

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.primeFactorsList.count p + 1), p ^ i

private lemma tauFast_eq (n : ℕ) : tauFast n = n.divisors.card := by
  by_cases hn : n = 0
  · simp [tauFast, hn]
  · simp only [tauFast, if_neg hn, Nat.primeFactorsList_count_eq]
    exact (Nat.card_divisors hn).symm

private lemma sigmaFast_eq (n : ℕ) : sigmaFast n = sigma 1 n := by
  by_cases hn : n = 0
  · simp [sigmaFast, hn]
  · simp only [sigmaFast, if_neg hn, Nat.primeFactorsList_count_eq]
    simpa only [Nat.mul_one] using
      (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn).symm

private abbrev listed (n : ℕ) : Prop := n = 1 ∨ n = 468 ∨ n = 3240

private def testPair (t u : ℕ) : Bool :=
  let divisorSum := sigmaFast t
  let m := u * divisorSum
  !decide (0 < m ∧ m < 160000 ∧ ¬ listed m ∧
    t ^ 4 ≤ 5100 * m ∧ u ^ 23 ≤ 5100 ^ 8 * 74 * divisorSum ^ 9 ∧
    tauFast m = t ∧ tauFast (sigmaFast m) = u)

private def testBlock (start : ℕ) : Bool :=
  (List.range' start 10).all fun t => (List.range 300).all (testPair t)

-- Independent blocks keep kernel reductions within the memory available to the checker.
set_option maxRecDepth 4096 in
private theorem testBlock_0 : testBlock 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_1 : testBlock 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_2 : testBlock 20 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_3 : testBlock 30 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_4 : testBlock 40 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_5 : testBlock 50 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_6 : testBlock 60 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_7 : testBlock 70 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_8 : testBlock 80 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_9 : testBlock 90 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_10 : testBlock 100 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_11 : testBlock 110 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_12 : testBlock 120 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_13 : testBlock 130 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_14 : testBlock 140 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_15 : testBlock 150 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem testBlock_16 : testBlock 160 = true := by decide +kernel

private lemma test_blocks {i : ℕ} (hi : i < 17) : testBlock (10 * i) = true := by
  interval_cases i
  · exact testBlock_0
  · exact testBlock_1
  · exact testBlock_2
  · exact testBlock_3
  · exact testBlock_4
  · exact testBlock_5
  · exact testBlock_6
  · exact testBlock_7
  · exact testBlock_8
  · exact testBlock_9
  · exact testBlock_10
  · exact testBlock_11
  · exact testBlock_12
  · exact testBlock_13
  · exact testBlock_14
  · exact testBlock_15
  · exact testBlock_16

private lemma test_pair_eq_true {t u : ℕ} (ht : t < 170) (hu : u < 300) :
    testPair t u = true := by
  let block := t / 10
  have hblock : block < 17 := by dsimp [block]; omega
  have hin : t ∈ List.range' (10 * block) 10 := List.mem_range'_1.mpr (by dsimp [block]; omega)
  have htests := test_blocks hblock
  have hrow := List.all_eq_true.mp htests t hin
  exact List.all_eq_true.mp hrow u (List.mem_range.mpr hu)

private theorem classification {m : ℕ} (hm : 0 < m) :
    m = tau (sig m) * sig (tau m) ↔ listed m := by
  constructor
  · intro heq
    have hlt := fixed_point_lt hm heq
    have htest := test_pair_eq_true (tau_lt hlt) (tau_sig_lt hlt)
    have hvalue : tau (sig m) * sigmaFast (tau m) = m := by
      rw [sigmaFast_eq]
      exact heq.symm
    have htBound := tau_bound m
    have huBound := tau_sig_candidate_bound hm heq
    by_contra hn
    simp only [testPair, hvalue] at htest
    simp [tauFast_eq, sigmaFast_eq, hm, hlt, hn, htBound] at htest
    exact htest.not_ge huBound
  · rintro (rfl | rfl | rfl)
    all_goals
      simp only [← tauFast_eq, ← sigmaFast_eq] <;> decide +kernel

end OMA.Ren336687

theorem OMA.solution : type_of% @OMA.S_oeis_a336687.main := by
  intro m hm
  exact OMA.Ren336687.classification (by omega)
