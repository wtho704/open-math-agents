import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatAbs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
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
For a = 2^r m with m odd, write M for the number of Mersenne primes in P.
The theorem divisor_obstruction proves that m has at most M+7 positive
divisors. Six distinct prime factors of m force at least 57 Mersenne primes
in P. At levels 20 and 24, excluded_progression rules out a whole arithmetic
progression of odd multipliers passing all divisibility tests up to 12000.
Theorem block_exclusions counts the exact loss to the coprimality filter
in every complete period of each odd residue class of those tests.

Reference for the classical squarefree case:
https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf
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

/-- Three independent estimates suffice for a uniform bound on a family of
balanced exponents. They concern the number of Mersenne divisors, the size
of primes in an odd multiplier of bounded complexity, and the possible
two-adic levels for each fixed odd multiplier. -/
theorem uniform_bound_from_three_estimates (C : ℕ → Finset ℕ → Prop)
    (balance : ∀ a P, C a P → (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (mersenne_count : ∃ K : ℕ, ∀ a P, C a P → (mersennes P).card ≤ K)
    (prime_sizes : ∀ D : ℕ, ∃ Q : ℕ, ∀ r m P, Odd m → C (2^r*m) P →
      m.primeFactorsList.length ≤ D → ∀ q, q.Prime → q ∣ m → q ≤ Q)
    (fixed_multiplier : ∀ m : ℕ, ∃ R : ℕ, ∀ r P, Odd m → C (2^r*m) P → r ≤ R) :
    ∃ A : ℕ, ∀ a P, C a P → a ≤ A := by
  classical
  obtain ⟨K, hK⟩ := mersenne_count
  obtain ⟨Q, hQ⟩ := prime_sizes (K+6)
  choose R hR using fixed_multiplier
  let B := max 1 Q
  let N := B ^ (K+6)
  let U := (Finset.range (N+1)).sup R
  refine ⟨2 ^ U * N, fun a P hC => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  obtain ⟨hP, E⟩ := balance _ _ hC
  have hlen : m.primeFactorsList.length ≤ K+6 :=
    (mersenne_obstruction hP E rfl (by positivity) hm).trans (by have := hK _ _ hC; omega)
  have hsmall (q : ℕ) (hq : q ∈ m.primeFactorsList) : q ≤ B := by
    exact (hQ r m P hm hC hlen q (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq)).trans (le_max_right 1 Q)
  have hmN : m ≤ N := by
    have h := List.prod_le_pow_card m.primeFactorsList B hsmall
    rw [Nat.prod_primeFactorsList hm.pos.ne'] at h
    exact h.trans (Nat.pow_le_pow_right (by dsimp [B]; omega) hlen)
  have hrU : r ≤ U := (hR m r P hm hC).trans
    (Finset.le_sup (f := R) (Finset.mem_range.mpr (by omega : m < N+1)))
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hrU) hmN

private theorem divisors_double {m : ℕ} (hm : Odd m) :
    (2 * m).divisors = m.divisors ∪ m.divisors.image (fun d => 2 * d) := by
  ext d
  have hm0 := hm.pos.ne'
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors, mul_ne_zero (by decide : 2 ≠ 0) hm0,
    hm0, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro h
    by_cases hd : 2 ∣ d
    · obtain ⟨c, rfl⟩ := hd
      exact Or.inr ⟨c, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h, rfl⟩
    · exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)
  · rintro (hd | ⟨j, hj, rfl⟩)
    · exact hd.mul_left _
    · exact Nat.mul_dvd_mul_left 2 hj

private theorem disjoint_divisors_double {m : ℕ} (hm : Odd m) :
    Disjoint m.divisors (m.divisors.image (fun d => 2 * d)) := by
  rw [Finset.disjoint_left]
  intro d hd hm'
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm'
  exact hm.not_two_dvd_nat ((dvd_mul_right 2 e).trans (Nat.dvd_of_mem_divisors hd))

/-- A positive integer factor in the cyclotomic decomposition. -/
private noncomputable def cyc (x d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs

private theorem cyc_product {x n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    ∏ d ∈ n.divisors, cyc x d = x ^ n - 1 := by
  have h := congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  have hp : 1 ≤ x ^ n := Nat.pow_pos hx
  calc
    ∏ d ∈ n.divisors, cyc x d =
        (∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      (map_prod Int.natAbsHom _ _).symm
    _ = ((x : ℤ) ^ n - 1).natAbs := congrArg Int.natAbs h
    _ = x ^ n - 1 := by
      rw [← Nat.cast_pow, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.ofNat_sub hp]
      rfl

private theorem odd_cyc_product {x m : ℕ} (hx : 1 < x) (hm : Odd m) :
    ∏ d ∈ m.divisors, cyc x (2 * d) = x ^ m + 1 := by
  have h := cyc_product (x := x) (n := 2*m) (by omega) (Nat.mul_pos (by decide) hm.pos)
  rw [divisors_double hm, Finset.prod_union (disjoint_divisors_double hm),
    Finset.prod_image (by intro d _ e _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
    cyc_product (by omega) hm.pos] at h
  have hx' : 1 < x ^ m := Nat.one_lt_pow hm.pos.ne' hx
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x ^ m - 1)
  rw [h, mul_comm 2 m, pow_mul]
  simpa [Nat.mul_comm] using Nat.sq_sub_sq (x^m) 1

/-- For an even base, each odd-exponent divisor supplies one nontrivial odd
cyclotomic factor, without a primitive-divisor theorem or a squarefree assumption. -/
theorem divisor_lower_bound {x m : ℕ} (hx : 1 < x) (he : 2 ∣ x) (hm : Odd m) :
    m.divisors.card ≤ oddWeight (x ^ m + 1) := by
  have hprod := odd_cyc_product hx hm
  have hbig (d : ℕ) (hd : d ∈ m.divisors) : 1 < cyc x (2*d) := by
    have hd' := Nat.pos_of_mem_divisors hd
    have h := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := x) (by omega) (by omega)
    change 1 < ((Polynomial.cyclotomic (2*d) ℤ).eval (x : ℤ)).natAbs
    omega
  have hodd : ¬2 ∣ x ^ m + 1 := by
    have := he.trans (dvd_pow_self x hm.pos.ne')
    omega
  have hpos (d : ℕ) (hd : d ∈ m.divisors) : 1 ≤ oddWeight (cyc x (2*d)) := by
    apply weight_pos_of_odd (hbig d hd)
    intro h
    apply hodd
    rw [← hprod]
    exact h.trans (Finset.dvd_prod_of_mem (fun d => cyc x (2*d)) hd)
  rw [← hprod, weight_prod m.divisors _ (fun d hd => by have := hbig d hd; omega)]
  simpa using Finset.sum_le_sum hpos

/-- The odd part m has at most M+7 divisors, where M counts the Mersenne
prime divisors in the simple odd part of the unitary-perfect candidate. -/
theorem divisor_obstruction {a b m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (ha : a = b * m) (hb : 0 < b) (hm : Odd m) :
    m.divisors.card ≤ (mersennes P).card + 7 := by
  have lower := divisor_lower_bound (Nat.one_lt_pow (by omega : b ≠ 0) (by decide : 1 < 2))
    (dvd_pow_self 2 hb.ne') hm
  rw [← pow_mul, ← ha] at lower
  exact lower.trans (seed_upper_bound hP E)

private theorem two_pow_card_le_divisors {m : ℕ} (hm : m ≠ 0) :
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  calc
    2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
        (Nat.dvd_of_mem_primeFactors hp)
      omega
    _ = m.divisors.card := (Nat.card_divisors hm).symm

/-- Six distinct odd primes dividing the multiplier already require at least
57 distinct Mersenne primes in the simple part of the candidate. -/
theorem six_primes_force_57 {a b m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (ha : a = b * m) (hb : 0 < b) (hm : Odd m) (h6 : 6 ≤ m.primeFactors.card) :
    57 ≤ (mersennes P).card := by
  have h64 : 64 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by decide : 0 < 2) h6
  have hpow := two_pow_card_le_divisors hm.pos.ne'
  have hcount := divisor_obstruction hP E ha hb hm
  omega


/-- In each residue class for a modulus coprime to F, the multiplier-coprimality
test accepts exactly phi(F) entries in a block of F consecutive parameters. -/
theorem coprime_residue_count {F Q : ℕ} (hF : 0 < F) (hQ : F.Coprime Q) (s : ℕ) :
    ((Finset.range F).filter (fun k => (s+Q*k).Coprime F)).card = F.totient := by
  let f (k : ℕ) := (s+Q*k) % F
  have hf (k : ℕ) : f k ∈ Finset.range F := Finset.mem_range.mpr (Nat.mod_lt _ hF)
  have hinj : Set.InjOn f (Finset.range F : Set ℕ) := by
    intro i hi j hj h
    have h' : s+Q*i ≡ s+Q*j [MOD F] := h
    have h'' := Nat.ModEq.cancel_left_of_coprime hQ.gcd_eq_one (Nat.ModEq.add_left_cancel' s h')
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using h''
  have him : (Finset.range F).image f = Finset.range F :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr (fun k _ => hf k))
      (by rw [Finset.card_image_of_injOn hinj])
  have hcop (k : ℕ) : (f k).Coprime F ↔ (s+Q*k).Coprime F := by
    simp only [Nat.coprime_iff_gcd_eq_one]
    rw [(Nat.mod_modEq (s+Q*k) F).gcd_eq]
  change _ = ((Finset.range F).filter (fun v => F.Coprime v)).card
  apply Finset.card_bij (fun k _ => f k)
  · intro k hk
    exact Finset.mem_filter.mpr ⟨hf k, ((hcop k).mpr (Finset.mem_filter.mp hk).2).symm⟩
  · intro k hk j hj he
    exact hinj (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hj).1 he
  · intro j hj
    obtain ⟨hj', hjC⟩ := Finset.mem_filter.mp hj
    have hji : j ∈ (Finset.range F).image f := by rwa [him]
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hji
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, (hcop k).mp hjC.symm⟩, rfl⟩

theorem noncoprime_residue_count {F Q : ℕ} (hF : 0 < F) (hQ : F.Coprime Q) (s : ℕ) :
    ((Finset.range F).filter (fun k => ¬(s+Q*k).Coprime F)).card = F - F.totient := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range F) (fun k => (s+Q*k).Coprime F)
  rw [coprime_residue_count hF hQ s, Finset.card_range] at h
  omega

/-- At either residual exact level, each fixed odd residue class for the entire
small-divisor screen has exactly F-phi(F) multipliers failing the necessary
coprimality test in every full period. Each of those multipliers is impossible. -/
theorem block_exclusions (r s : ℕ) (hr : r = 20 ∨ r = 24) (hs : Odd s) :
    let F := 2 ^ (2 ^ r) + 1
    let Q := 2 * Nat.factorial 12000
    let m := fun k : ℕ => s + Q*k
    let bad := (Finset.range F).filter (fun k => ¬ (m k).Coprime F)
    bad.card = F - F.totient ∧ 0 < bad.card ∧
      ∀ k ∈ bad, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
        ¬ ((2 ^ (2 ^ r * m k) + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
          2 ^ (2 ^ r * m k + 1) * 3 ^ 11 * ∏ p ∈ P, p) := by
  let F := 2 ^ (2 ^ r) + 1
  let Q := 2 * Nat.factorial 12000
  have hrp : 0 < r := by rcases hr with rfl | rfl <;> decide
  have hb : 0 < 2 ^ r := by positivity
  have hbig : 1 < F := by
    have : 0 < 2 ^ (2 ^ r) := by positivity
    dsimp [F]
    omega
  have hF2 : ¬2 ∣ F := by
    have := dvd_pow_self 2 hb.ne'
    dsimp [F]
    omega
  have hQ : F.Coprime Q := ((Nat.prime_two.coprime_iff_not_dvd.mpr hF2).symm).mul_right
    (fermat_coprime_factorial r hr)
  have hn := noncoprime_residue_count (by omega : 0 < F) hQ s
  refine ⟨hn, ?_, ?_⟩
  · rw [hn]
    have := Nat.totient_lt F hbig
    omega
  · intro k hk P hP E
    have hm : Odd (s + Q*k) := by
      obtain ⟨i, hi⟩ := hs
      refine ⟨i + Nat.factorial 12000 * k, ?_⟩
      dsimp [Q]
      rw [hi]
      ring
    have he : Even (2 ^ r) := even_iff_two_dvd.mpr (dvd_pow_self 2 hrp.ne')
    exact (Finset.mem_filter.mp hk).2 (odd_multiplier_coprime hb he hm hP E)

end Erdos1052Mersenne
