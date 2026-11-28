import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- A structural split for the uniform exponent bound in the 3^11 kernel.
-- The first step asks for a uniform count of Mersenne primes. The balance
-- witness itself is already supplied by the merged kernel_balance_one.
-- The second step bounds the sizes of odd primes for multipliers of bounded
-- complexity. The third treats the two-adic levels for each fixed multiplier.
-- The transfer from the first step uses the full odd-factor balance and the
-- forced primes 17 and 83. The original Mersenne analysis in the squarefree
-- odd-part case is due to S. W. Graham. Credit: @wtho704.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → padicValNat 2 n % 1048576 = 0 →
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      ((2 ^ (padicValNat 2 n) + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 11 * ∏ p ∈ P, p) ∧
      (P.filter (fun p => ((p+1).primeFactorsList.filter (· != 2)).length = 0)).card ≤ K

def H2 : Prop :=
  ∀ D : ℕ, ∃ Q : ℕ, ∀ n r m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → padicValNat 2 n % 1048576 = 0 →
    Odd m → padicValNat 2 n = 2 ^ r * m → m.primeFactorsList.length ≤ D →
    ∀ q : ℕ, q.Prime → q ∣ m → q ≤ Q

def H3 : Prop :=
  ∀ m : ℕ, ∃ R : ℕ, ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → padicValNat 2 n % 1048576 = 0 →
    Odd m → padicValNat 2 n = 2 ^ r * m → r ≤ R

theorem factor_transfer {a b m : ℕ} {P : Finset ℕ}
    (hSet : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hBal : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
       2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hab : a = b * m) (hbpos : 0 < b) (hOdd : Odd m) :
    m.primeFactorsList.length ≤
      (P.filter (fun p => ((p+1).primeFactorsList.filter (· != 2)).length = 0)).card + 6 := by
  classical
  let oddWeight (n : ℕ) := (n.primeFactorsList.filter (· != 2)).length
  let mersennes (S : Finset ℕ) := S.filter (fun p => oddWeight (p+1) = 0)

  have weight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      oddWeight (x * y) = oddWeight x + oddWeight y := by
    simpa [oddWeight] using ((Nat.perm_primeFactorsList_mul hx hy).filter (· != 2)).length_eq

  have weight_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : oddWeight p = 1 := by
    simp [oddWeight, Nat.primeFactorsList_prime hp, h2]

  have weight_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
      oddWeight (∏ p ∈ s, f p) = ∑ p ∈ s, oddWeight (f p) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [oddWeight]
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, weight_mul (hf p (by simp))
        (Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (by simp [hq]))),
        ih (fun q hq => hf q (by simp [hq])), Finset.sum_insert hp]

  have weight_two_pow (k : ℕ) : oddWeight (2 ^ k) = 0 := by
    simp [oddWeight, Nat.prime_two.primeFactorsList_pow]

  have weight_zero {n : ℕ} (hn : n ≠ 0) : oddWeight n = 0 ↔ ∃ k : ℕ, n = 2 ^ k := by
    constructor
    · intro h
      have he : n.primeFactorsList.filter (· != 2) = [] := List.length_eq_zero_iff.mp h
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {q} hq hd => ?_)⟩
      simpa using List.filter_eq_nil_iff.mp he q ((Nat.mem_primeFactorsList hn).mpr ⟨hq, hd⟩)
    · rintro ⟨k, rfl⟩
      exact weight_two_pow k

  have weight_pos_of_odd {n : ℕ} (hn : 1 < n) (ho : ¬2 ∣ n) : 0 < oddWeight n := by
    by_contra! h
    obtain ⟨k, hk⟩ := (weight_zero (by omega : n ≠ 0)).mp (by omega)
    cases k with
    | zero => simp_all
    | succ k =>
      apply ho
      rw [hk, pow_succ]
      exact dvd_mul_left 2 _

  /- An odd exponent multiplier supplies at least one additional odd prime
  factor for each of its prime factors, including repeated prime factors. -/
  have chain (x : ℕ) (hx : 1 < x) (he : 2 ∣ x) (L : List ℕ)
      (hL : ∀ p ∈ L, Odd p ∧ 1 < p) :
      L.length + 1 ≤ oddWeight (x ^ L.prod + 1) := by
    induction L with
    | nil =>
      simp only [List.length_nil, List.prod_nil, pow_one, zero_add]
      exact weight_pos_of_odd (by omega) (by omega)
    | cons p L ih =>
      obtain ⟨hop, hp⟩ := hL p (by simp)
      have hL' : ∀ q ∈ L, Odd q ∧ 1 < q := fun q hq => hL q (by simp [hq])
      have hd : 0 < L.prod := List.prod_pos (fun q hq => by have := (hL' q hq).2; omega)
      let y := x ^ L.prod
      have hy : 1 < y := Nat.one_lt_pow (by omega) hx
      have hye : 2 ∣ y := he.trans (dvd_pow_self x (by omega))
      have hle : y < y ^ p := by
        simpa using Nat.pow_lt_pow_right hy (show 1 < p from hp)
      obtain ⟨c, hc⟩ : y + 1 ∣ y ^ p + 1 := by simpa using hop.nat_add_dvd_pow_add_pow y 1
      have hc' : 1 < c := by
        rcases c with _ | c
        · simp at hc
        · cases c with
          | zero => simp at hc; omega
          | succ c => omega
      have hcOdd : ¬2 ∣ c := by
        intro h
        have h0 : 2 ∣ y ^ p := hye.trans (dvd_pow_self y (by omega))
        have h1 : 2 ∣ y ^ p + 1 := hc ▸ h.mul_left (y + 1)
        omega
      have hcWeight := weight_pos_of_odd hc' hcOdd
      have ha := ih hL'
      simp only [List.length_cons, List.prod_cons]
      rw [Nat.mul_comm p L.prod, pow_mul, show x ^ L.prod = y from rfl, hc,
        weight_mul (by omega) (by omega)]
      change L.length + 1 ≤ oddWeight (y + 1) at ha
      omega

  have exponent_lower_bound {x m : ℕ} (hx : 1 < x) (he : 2 ∣ x) (hm : Odd m) :
      m.primeFactorsList.length + 1 ≤ oddWeight (x ^ m + 1) := by
    have hm0 := hm.pos.ne'
    have h := chain x hx he m.primeFactorsList (by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactorsList hp
      refine ⟨hpr.odd_of_ne_two ?_, hpr.one_lt⟩
      rintro rfl
      exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp))
    rwa [Nat.prod_primeFactorsList hm0] at h

  /- The exponents of two cancel from the additive odd-factor balance. -/
  have weight_balance {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
      oddWeight (2 ^ a + 1) + 2 + ∑ p ∈ P, oddWeight (p + 1) = 11 + P.card := by
    have h := congrArg oddWeight E
    have hf : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
    have hg : ∀ p ∈ P, p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
    rw [weight_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hg),
      weight_mul (by positivity) (by decide),
      weight_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hf),
      weight_mul (by positivity) (by decide), weight_two_pow, zero_add,
      weight_prod P _ hg, weight_prod P _ hf] at h
    have h3 : oddWeight (3 ^ 11) = 11 := by
      change (((3 ^ 11 : ℕ).primeFactorsList).filter (· != 2)).length = 11
      rw [Nat.prime_three.primeFactorsList_pow]
      decide
    have hK : oddWeight (1 + 3 ^ 11) = 2 := by
      rw [show 1 + 3 ^ 11 = 2^2 * 67 * 661 by norm_num,
        weight_mul (by decide) (by decide), weight_mul (by decide) (by decide),
        weight_two_pow, weight_prime (by norm_num : Nat.Prime 67) (by decide),
        weight_prime (by norm_num : Nat.Prime 661) (by decide)]
    simpa only [h3, hK, Finset.sum_congr rfl (fun p hp => weight_prime (hP p hp).1 (hP p hp).2),
      Finset.sum_const, smul_eq_mul, mul_one] using h

  /- Every prime greater than 3 dividing the left side of the balance belongs to P. -/
  have forced_mem {a q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
      (hq : q.Prime) (hq3 : 3 < q)
      (hd : q ∣ (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1)) : q ∈ P := by
    rw [E] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow h)
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow h)
        omega
    · obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]

  have forced_suppliers {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) : 17 ∈ P ∧ 83 ∈ P := by
    have root {q : ℕ} (hq : q.Prime) (hg : 3 < q) (hd : q ∣ 1 + 3 ^ 11) : q ∈ P :=
      forced_mem hP E hq hg ((hd.mul_left _).mul_right _)
    have child {q p : ℕ} (hq : q.Prime) (hg : 3 < q) (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P :=
      forced_mem hP E hq hg ((hd.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hp)).mul_left _)
    have h67 := root (by norm_num : Nat.Prime 67) (by decide) (by decide)
    have h661 := root (by norm_num : Nat.Prime 661) (by decide) (by decide)
    have h331 := child (by norm_num : Nat.Prime 331) (by decide) h661 (by decide)
    exact ⟨child (by norm_num) (by decide) h67 (by decide), child (by norm_num) (by decide) h331 (by decide)⟩

  /- Two forced primes each contribute two odd factors to the balance:
  17+1 = 2·3² and 83+1 = 2²·3·7. -/
  have seed_upper_bound {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
      oddWeight (2 ^ a + 1) ≤ (mersennes P).card + 7 := by
    classical
    obtain ⟨h17, h83⟩ := forced_suppliers hP E
    have hb := weight_balance hP E
    let M := mersennes P
    have hM : M ⊆ P := Finset.filter_subset _ _
    have hm (p : ℕ) (hp : p ∈ P) : p ∈ M ↔ oddWeight (p + 1) = 0 := by
      simp [M, mersennes, hp]
    have counts : ∀ p ∈ P,
        (if p ∈ P \ M then 1 else 0) + (if p = 17 then 1 else 0) +
        (if p = 83 then 1 else 0) ≤ oddWeight (p + 1) := by
      intro p hp
      by_cases h17' : p = 17
      · subst p
        have h : oddWeight (17 + 1) = 2 := by
          rw [show (17:ℕ) + 1 = 2^1 * 3 * 3 by decide,
            weight_mul (by decide) (by decide), weight_mul (by decide) (by decide),
            weight_two_pow, weight_prime Nat.prime_three (by decide)]
        simp only [if_true, show (17 : ℕ) ≠ 83 by decide, if_false, add_zero]
        split <;> omega
      by_cases h83' : p = 83
      · subst p
        have h : oddWeight (83 + 1) = 2 := by
          rw [show (83:ℕ) + 1 = 2^2 * 3 * 7 by decide,
            weight_mul (by decide) (by decide), weight_mul (by decide) (by decide),
            weight_two_pow, weight_prime Nat.prime_three (by decide), weight_prime (by decide : Nat.Prime 7) (by decide)]
        simp only [h17', if_false, if_true, add_zero]
        split <;> omega
      simp only [h17', h83', if_false, add_zero]
      split
      · rename_i hs
        exact Nat.pos_of_ne_zero (fun h => (Finset.mem_sdiff.mp hs).2 ((hm p hp).mpr h))
      · exact Nat.zero_le _
    have hsum := Finset.sum_le_sum counts
    have hsub : P.filter (fun p => p ∈ P \ M) = P \ M := by ext; simp
    simp only [Finset.sum_add_distrib, Finset.sum_boole, hsub] at hsum
    have hcards := Finset.card_sdiff_add_card_eq_card hM
    have h17card : (P.filter (fun p => p = 17)).card = 1 := by simp [Finset.filter_eq', h17]
    have h83card : (P.filter (fun p => p = 83)).card = 1 := by simp [Finset.filter_eq', h83]
    rw [h17card, h83card] at hsum
    simp only [Nat.cast_id] at hsum
    change oddWeight (2 ^ a + 1) ≤ M.card + 7
    omega

  /- For a = b·m with b positive and m odd, Ω(m) ≤ M+6, where M is
  the number of Mersenne prime divisors in the simple odd part. -/
  have mersenne_obstruction {a b m : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
      (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
      (ha : a = b * m) (hb : 0 < b) (hm : Odd m) :
      m.primeFactorsList.length ≤ (mersennes P).card + 6 := by
    have lower := exponent_lower_bound (Nat.one_lt_pow (by omega : b ≠ 0) (by decide : 1 < 2))
      (dvd_pow_self 2 (by omega : b ≠ 0)) hm
    rw [← pow_mul, ← ha] at lower
    have upper := seed_upper_bound hP E
    omega

  exact mersenne_obstruction hSet hBal hab hbpos hOdd

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  classical
  rintro ⟨K, hK⟩ hSizes hFixed
  obtain ⟨Q, hQ⟩ := hSizes (K+6)
  choose R hR using hFixed
  let B := max 1 Q
  let N := B ^ (K+6)
  let U := (Finset.range (N+1)).sup R
  refine ⟨2 ^ U * N, fun n hn hkernel he h20 => ?_⟩
  obtain ⟨P, hP, _, E, hcount⟩ := hK n hn hkernel he h20
  by_cases ha : padicValNat 2 n = 0
  · simp [ha]
  obtain ⟨r, m, hm, har⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hlen : m.primeFactorsList.length ≤ K+6 :=
    (factor_transfer hP E har (by positivity) hm).trans (Nat.add_le_add_right hcount 6)
  have hsmall (q : ℕ) (hq : q ∈ m.primeFactorsList) : q ≤ B := by
    exact (hQ n r m hn hkernel he h20 hm har hlen q (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq)).trans (le_max_right 1 Q)
  have hmN : m ≤ N := by
    have h := List.prod_le_pow_card m.primeFactorsList B hsmall
    rw [Nat.prod_primeFactorsList hm.pos.ne'] at h
    exact h.trans (Nat.pow_le_pow_right (by dsimp [B]; omega) hlen)
  have hrU : r ≤ U := (hR m n r hn hkernel he h20 hm har).trans
    (Finset.le_sup (f := R) (Finset.mem_range.mpr (by omega : m < N+1)))
  rw [har]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hrU) hmN

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2
