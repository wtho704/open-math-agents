import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mersenne primes in the unitary-perfect balance with odd kernel 3^11

Here P consists of the odd prime divisors occurring to the first power.
The displayed balance equation is the conclusion of the upstream lemma
kernel_balance_one, specialized at 3 and exponent 11. The classical Mersenne
leaf analysis for a squarefree odd part is due to S. W. Graham (1989).
The forced primes 17 and 83 already occur in the upstream kernel reduction.
Credit: @wtho704
-/

namespace Erdos1052Mersenne

/-- The number of odd prime factors counted with multiplicity. -/
def oddWeight (n : ℕ) : ℕ := (n.primeFactorsList.filter (· != 2)).length

theorem weight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddWeight (x * y) = oddWeight x + oddWeight y := by
  simpa [oddWeight] using ((Nat.perm_primeFactorsList_mul hx hy).filter (· != 2)).length_eq

theorem weight_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : oddWeight p = 1 := by
  simp [oddWeight, Nat.primeFactorsList_prime hp, h2]

theorem weight_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    oddWeight (∏ p ∈ s, f p) = ∑ p ∈ s, oddWeight (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oddWeight]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, weight_mul (hf p (by simp))
      (Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (by simp [hq]))),
      ih (fun q hq => hf q (by simp [hq])), Finset.sum_insert hp]

theorem weight_two_pow (k : ℕ) : oddWeight (2 ^ k) = 0 := by
  simp [oddWeight, Nat.prime_two.primeFactorsList_pow]

theorem weight_zero {n : ℕ} (hn : n ≠ 0) : oddWeight n = 0 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    have he : n.primeFactorsList.filter (· != 2) = [] := List.length_eq_zero_iff.mp h
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {q} hq hd => ?_)⟩
    simpa using List.filter_eq_nil_iff.mp he q ((Nat.mem_primeFactorsList hn).mpr ⟨hq, hd⟩)
  · rintro ⟨k, rfl⟩
    exact weight_two_pow k

theorem weight_pos_of_odd {n : ℕ} (hn : 1 < n) (ho : ¬2 ∣ n) : 0 < oddWeight n := by
  by_contra! h
  obtain ⟨k, hk⟩ := (weight_zero (by omega : n ≠ 0)).mp (by omega)
  cases k with
  | zero => simp_all
  | succ k =>
    apply ho
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _

/-- An odd exponent multiplier supplies at least one additional odd prime
factor for each of its prime factors, including repeated prime factors. -/
private theorem chain (x : ℕ) (hx : 1 < x) (he : 2 ∣ x) (L : List ℕ)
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

theorem exponent_lower_bound {x m : ℕ} (hx : 1 < x) (he : 2 ∣ x) (hm : Odd m) :
    m.primeFactorsList.length + 1 ≤ oddWeight (x ^ m + 1) := by
  have hm0 := hm.pos.ne'
  have h := chain x hx he m.primeFactorsList (by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    refine ⟨hpr.odd_of_ne_two ?_, hpr.one_lt⟩
    rintro rfl
    exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp))
  rwa [Nat.prod_primeFactorsList hm0] at h

/-- The exponents of two cancel from the additive odd-factor balance. -/
theorem weight_balance {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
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
    rw [oddWeight, Nat.prime_three.primeFactorsList_pow]
    decide
  have hK : oddWeight (1 + 3 ^ 11) = 2 := by
    rw [show 1 + 3 ^ 11 = 2^2 * 67 * 661 by norm_num,
      weight_mul (by decide) (by decide), weight_mul (by decide) (by decide),
      weight_two_pow, weight_prime (by norm_num : Nat.Prime 67) (by decide),
      weight_prime (by norm_num : Nat.Prime 661) (by decide)]
  simpa only [h3, hK, Finset.sum_congr rfl (fun p hp => weight_prime (hP p hp).1 (hP p hp).2),
    Finset.sum_const, smul_eq_mul, mul_one] using h

/-- Every prime greater than 3 dividing the left side of the balance belongs to P. -/
private theorem forced_mem {a q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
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

private theorem forced_suppliers {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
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

/-- Mersenne primes in P, expressed without natural subtraction. -/
noncomputable def mersennes (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ k : ℕ, p + 1 = 2 ^ k)

/-- Two forced primes each contribute two odd factors to the balance:
17+1 = 2·3² and 83+1 = 2²·3·7. -/
theorem seed_upper_bound {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    oddWeight (2 ^ a + 1) ≤ (mersennes P).card + 7 := by
  classical
  obtain ⟨h17, h83⟩ := forced_suppliers hP E
  have hb := weight_balance hP E
  let M := mersennes P
  have hM : M ⊆ P := Finset.filter_subset _ _
  have hm (p : ℕ) (hp : p ∈ P) : p ∈ M ↔ oddWeight (p + 1) = 0 := by
    simp [M, mersennes, hp, weight_zero (Nat.succ_ne_zero p)]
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

/-- For a = b·m with b positive and m odd, Ω(m) ≤ M+6, where M is
the number of Mersenne prime divisors in the simple odd part. -/
theorem mersenne_obstruction {a b m : ℕ} {P : Finset ℕ}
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

/-- Under the even-exponent balance, the seed itself divides the squarefree
simple part. In particular, none of its odd factors can repeat. -/
theorem seed_squarefree {a : ℕ} {P : Finset ℕ} (ha : 0 < a) (he : Even a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) : Squarefree (2 ^ a + 1) := by
  have h2 : ¬2 ∣ 2 ^ a + 1 := by
    have := dvd_pow_self 2 (by omega : a ≠ 0)
    omega
  have hmod : (2 ^ a + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ := he
    rw [show a = 2*k by omega, pow_mul, Nat.add_mod, Nat.pow_mod]
    simp
  have h3 : ¬3 ∣ 2 ^ a + 1 := by omega
  have hc : (2 ^ a + 1).Coprime (2 ^ (a+1) * 3 ^ 11) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right _).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right _)
  have hd : 2 ^ a + 1 ∣ 2 ^ (a+1) * 3 ^ 11 * ∏ p ∈ P, p := by
    rw [← E]; exact (dvd_mul_right _ _).mul_right _
  have hs : Squarefree (∏ p ∈ P, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (hP p hp).1.squarefree)
    exact fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
  exact hs.squarefree_of_dvd (hc.dvd_of_dvd_mul_left hd)

/-- An odd prime in both the exponent and the seed divides the seed twice. -/
theorem shared_prime_square {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ a) (hs : q ∣ 2 ^ a + 1) : q ^ 2 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm q k, pow_mul] at hs ⊢
  let x := 2 ^ k
  change q ∣ x ^ q + 1 at hs
  change q ^ 2 ∣ x ^ q + 1
  let : Fact q.Prime := ⟨hq⟩
  have hf : (x : ZMod q) ^ q = x := by
    exact map_natCast (frobenius (ZMod q) q) x
  have hd' : q ∣ x + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hs ⊢
    push_cast at hs ⊢
    rwa [hf] at hs
  have hx : ¬q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hd')
  have hv := Nat.emultiplicity_pow_add_pow hq (hq.odd_of_ne_two hq2) hd' hx (hq.odd_of_ne_two hq2)
  rw [one_pow] at hv
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [hv]
  have h1 : ((1 : ℕ) : ℕ∞) ≤ emultiplicity q (x+1) :=
    pow_dvd_iff_le_emultiplicity.mp (by simpa using hd')
  have hq1 : ((1 : ℕ) : ℕ∞) ≤ emultiplicity q q :=
    pow_dvd_iff_le_emultiplicity.mp (by simp)
  exact add_le_add h1 hq1

theorem exponent_coprime_seed {a : ℕ} (ha : 0 < a) (hs : Squarefree (2 ^ a + 1)) :
    a.Coprime (2 ^ a + 1) := by
  apply Nat.coprime_of_dvd
  intro q hq hd hseed
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 (by omega : a ≠ 0)
    omega
  have h := shared_prime_square hq hq2 hd hseed
  exact Nat.squarefree_iff_prime_squarefree.mp hs q hq (by simpa [sq] using h)

/-- If b*m is the exponent and m is odd, every divisor of 2^b+1 is
coprime to m. This uses the actual odd multiplier at its exact level. -/
theorem odd_multiplier_coprime {b m : ℕ} {P : Finset ℕ}
    (hb : 0 < b) (he : Even b) (hm : Odd m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ (b*m) + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (b*m + 1) * 3 ^ 11 * ∏ p ∈ P, p) : m.Coprime (2 ^ b + 1) := by
  have hs := seed_squarefree (Nat.mul_pos hb hm.pos) (he.mul_right m) hP E
  have hc := exponent_coprime_seed (Nat.mul_pos hb hm.pos) hs
  have hd : 2 ^ b + 1 ∣ 2 ^ (b*m) + 1 := by
    rw [pow_mul]
    simpa using hm.nat_add_dvd_pow_add_pow (2 ^ b) 1
  exact Nat.Coprime.coprime_dvd_right hd (Nat.Coprime.coprime_dvd_left (dvd_mul_left m b) hc)

/-- All positive powers of F_r as odd multiplier are excluded, without
factoring F_r. In particular this applies to the unresolved exact level 20. -/
theorem fermat_power_exclusion (r j : ℕ) (hr : 0 < r) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    let F := 2 ^ (2 ^ r) + 1
    let a := 2 ^ r * F ^ (j+1)
    ¬ ((2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a+1) * 3 ^ 11 * ∏ p ∈ P, p) := by
  dsimp only
  intro E
  have hb : 0 < 2 ^ r := by positivity
  have h2 : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
  have he : Even (2 ^ r) := (even_iff_two_dvd).mpr h2
  have hF : Odd (2 ^ (2 ^ r) + 1) := by
    have := dvd_pow_self 2 hb.ne'
    exact Nat.odd_iff.mpr (by omega)
  have hc := odd_multiplier_coprime hb he (hF.pow (n := j+1)) hP E
  have hpos : 0 < 2 ^ (2 ^ r) := by positivity
  exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2 ^ (2 ^ r) + 1)
    (dvd_pow_self _ (Nat.succ_ne_zero j)) (dvd_refl _) hc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem fermat_coprime_factorial (r : ℕ) (hr : r = 20 ∨ r = 24) :
    Nat.Coprime (2^(2^r)+1) (Nat.factorial 12000) := by
  rcases hr with rfl | rfl <;>
    rw [Nat.coprime_iff_gcd_eq_one, Nat.factorial_eq_factorialBinarySplitting] <;> decide +kernel

/-- The finite odd-multiplier divisibility screens on the team board use
d ≤ 12000 at the two residual exact levels 20 and 24. None of those d > 1
divides any of the excluded multipliers F_r^j. -/
theorem passes_small_divisor_sieves (r j d : ℕ) (hr : r = 20 ∨ r = 24)
    (hd : 1 < d) (hu : d ≤ 12000) : ¬ d ∣ (2 ^ (2 ^ r) + 1) ^ j := by
  have hc := fermat_coprime_factorial r hr
  intro h
  exact Nat.not_coprime_of_dvd_of_dvd hd h (Nat.dvd_factorial (by omega) hu) (hc.pow_left j)

/-- A full arithmetic progression of exponents at each of the two residual
exact levels. Every odd multiplier passes every divisibility test with
2 ≤ d ≤ 12000, but none can satisfy the unitary-perfect balance. -/
theorem excluded_progression (r t : ℕ) (hr : r = 20 ∨ r = 24) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    let F := 2 ^ (2 ^ r) + 1
    let m := F * (1 + 2 * (Nat.factorial 12000) * t)
    let a := 2 ^ r * m
    (∀ d : ℕ, 1 < d → d ≤ 12000 → ¬d ∣ m) ∧
      ¬ ((2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a+1) * 3 ^ 11 * ∏ p ∈ P, p) := by
  dsimp only
  let L := Nat.factorial 12000
  let F := 2 ^ (2 ^ r) + 1
  have h1 : (1 + 2*L*t).Coprime L := by
    apply Nat.coprime_of_dvd
    intro q hq hh hqL
    have hd : q ∣ 2*L*t := (hqL.mul_left 2).mul_right t
    exact hq.not_dvd_one ((Nat.dvd_add_left hd).mp hh)
  have hg : F.Coprime L := fermat_coprime_factorial r hr
  constructor
  · intro d hd hu hdvd
    exact Nat.not_coprime_of_dvd_of_dvd hd hdvd (Nat.dvd_factorial (by omega) hu) (hg.mul_left h1)
  · intro E
    have hrp : 0 < r := by rcases hr with rfl | rfl <;> decide
    have hb : 0 < 2 ^ r := by positivity
    have he : Even (2 ^ r) := even_iff_two_dvd.mpr (dvd_pow_self 2 hrp.ne')
    have hF : Odd F := by
      have := dvd_pow_self 2 hb.ne'
      exact Nat.odd_iff.mpr (by dsimp [F]; omega)
    have ht : Odd (1 + 2*L*t) := ⟨L*t, by ring⟩
    have hc := odd_multiplier_coprime hb he (hF.mul ht) hP E
    have hgt : 1 < F := by
      have : 0 < 2^(2^r) := by positivity
      dsimp [F]
      omega
    exact Nat.not_coprime_of_dvd_of_dvd hgt (dvd_mul_right F _) (dvd_refl F) hc

end Erdos1052Mersenne
