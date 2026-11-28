import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.NatAbs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat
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

At all levels r ≥ 20, a prime divisor of the seed which is not 1 modulo 11
forces a distinct prime above 100 whose successor has two odd factors.
This uses the short Cunningham chain of the second kind and its residues
modulo 11. Combining those primes with the divisor count gives
τ(m) + b + [5 divides m] ≤ M + 6, where b counts, with multiplicity,
the prime factors of m congruent to 2, 3 or 4 modulo 5. In particular,
six distinct primes force at least 58 Mersenne divisors, and at least 64
when those six primes are all congruent to 2, 3 or 4 modulo 5.
The last lemmas test the separate proposed uncharged leaf 2·2^(2^r)−1
in @Rexarrior’s desk note 219027 using proper factors of F5 through F19.

For r ≥ 20 the exact extra cost from modulo 13 is the number of d|m with
3 ∤ φ(d). In the Euler product for this count, p=3 contributes 2 when
present, each p=2 mod 3 contributes v_p(m)+1, and all other primes give 1.
Six distinct eligible primes force M ≥ 121, and seven force M ≥ 249.
For r ≥ 33, all seed primes outside the class 1 modulo 1181895 force
distinct branching vertices. The six factors of 1181895 use the same 28
links of the chain. An unbranched seed prime is 1 modulo 1181895·2^(r+1).

For any integer base x ≥ 2, every arithmetic progression of odd m contains
arbitrarily long runs on which gcd(m,x^m+1)>1. Each block repeats through
an entire arithmetic progression of starting positions. This still happens
in the class 1 modulo 2(x+1)B! for any B. The full coprimality condition
is not eventually periodic, even after restricting to odd multipliers.
The companion Erdos1052UnitaryBridge.lean applies both kinds of restriction
directly to the reviewed unitary-divisor definition and kernel balance.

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
noncomputable def cyc (x d : ℕ) : ℕ :=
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

abbrev balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p+1) =
    2 ^ (a+1) * 3 ^ 11 * ∏ p ∈ P, p

def forks (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun p => 100 < p ∧ 2 ≤ oddWeight (p+1))

/-- Along a single-successor chain the predecessor of a given vertex is unique. -/
inductive Straight (P : Finset ℕ) (q : ℕ) : ℕ → Prop where
  | start : Straight P q q
  | step {u v : ℕ} : Straight P q u → u ∈ P → u+1 = 2*v → Straight P q v

theorem straight_trans {P : Finset ℕ} {u v w : ℕ}
    (h : Straight P u v) (j : Straight P v w) : Straight P u w := by
  induction j with
  | start => exact h
  | step _ hp he ih => exact .step ih hp he

theorem seed_fresh {a q p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (E : balance a P)
    (hq : q.Prime) (hbig : 3 < q) (hd : q ∣ 2^a+1) (hp : p ∈ P) : ¬q ∣ p+1 := by
  intro hi
  have hs : Squarefree (∏ x ∈ P, x) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun x hx => (hP x hx).1.squarefree)
    exact fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hP x hx).1 (hP y hy).1).mpr hxy)
  have hc : q.Coprime (2^(a+1)*3^11) :=
    (((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).pow_right _).mul_right
      (((Nat.coprime_primes hq Nat.prime_three).mpr (by omega)).pow_right _)
  have h : q^2 ∣ (2^a+1)*(1+3^11)*∏ x ∈ P, (x+1) := by
    rw [sq]
    exact Nat.mul_dvd_mul (hd.mul_right _) (hi.trans (Finset.dvd_prod_of_mem (fun t => t+1) hp))
  rw [show (2^a+1)*(1+3^11)*∏ x ∈ P, (x+1) = _ from E] at h
  exact Nat.squarefree_iff_prime_squarefree.mp hs q hq (by simpa [sq] using (hc.pow_left 2).dvd_of_dvd_mul_left h)

theorem straight_roots_eq {P : Finset ℕ} {q r z : ℕ}
    (hq : ∀ p ∈ P, ¬q ∣ p+1) (hr : ∀ p ∈ P, ¬r ∣ p+1)
    (u : Straight P q z) (v : Straight P r z) : q = r := by
  induction u with
  | start =>
    cases v with
    | start => rfl
    | step _ hm he => exact False.elim (hq _ hm ⟨2, by omega⟩)
  | @step p z _ hm he ih =>
    cases v with
    | start => exact False.elim (hr _ hm ⟨2, by omega⟩)
    | @step p' _ v' _ he' =>
      have h : p = p' := by omega
      subst p'
      exact ih v'

theorem composite_weight {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) :
    2 ≤ oddWeight (2*n) := by
  obtain ⟨d, dd, h1, hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp hc
  obtain ⟨e, he⟩ := dd
  have he1 : 1 < e := by
    by_contra! h
    interval_cases e <;> simp_all
  have hdodd : ¬2 ∣ d := fun h => ho.not_two_dvd_nat (he ▸ h.trans (dvd_mul_right d e))
  have heodd : ¬2 ∣ e := fun h => ho.not_two_dvd_nat (he ▸ h.trans (dvd_mul_left e d))
  rw [weight_mul (by decide) (by omega), he, weight_mul (by omega) (by omega)]
  have hA := weight_pos_of_odd h1 hdodd
  have hB := weight_pos_of_odd he1 heodd
  omega

theorem chain_hits_fork {a t k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : balance a P) (ht : 100 < t) (ht2 : 2 ∣ t) (hc : ¬(2^k*t+1).Prime) (d : ℕ)
    (hs : 2^(k+d)*t+1 ∈ P) :
    ∃ b ∈ forks P, Straight P (2^(k+d)*t+1) b := by
  induction d with
  | zero => exact False.elim (hc ((hP _ (by simpa using hs)).1))
  | succ d ih =>
    let v := 2^(k+d)*t+1
    have hsize : 100 < v := by
      have h : 1 ≤ 2^(k+d) := Nat.one_le_two_pow
      dsimp [v]
      nlinarith
    have he : 2^(k+(d+1))*t+1+1 = 2*v := by
      dsimp [v]
      rw [show k + (d+1) = (k+d)+1 by omega, pow_succ]
      ring
    have hvodd : Odd v := by
      have h := ht2.trans (dvd_mul_left t (2^(k+d)))
      exact Nat.odd_iff.mpr (by dsimp [v]; omega)
    by_cases hv : v.Prime
    · have hd : v ∣ 2^(k+(d+1))*t+1+1 := ⟨2, by omega⟩
      have hmem : v ∈ P := forced_mem hP E hv (by omega)
        ((hd.trans (Finset.dvd_prod_of_mem (fun z => z+1) hs)).mul_left _)
      obtain ⟨b, hb, path⟩ := ih hmem
      exact ⟨b, hb, straight_trans (.step .start hs he) path⟩
    · refine ⟨_, Finset.mem_filter.mpr ⟨hs, by omega, ?_⟩, .start⟩
      rw [he]
      exact composite_weight (by omega) hvodd hv

theorem fork_of_marked_seed {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (ha0 : 0 < a) (ha : 2^20 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2^a+1) (h11 : q%11 ≠ 1) :
    3 < q ∧ ∃ b ∈ forks P, Straight P q b := by
  obtain ⟨u, hu⟩ := ha
  have h2 : q ≠ 2 := by
    rintro rfl
    have hh := dvd_pow_self 2 ha0.ne'
    omega
  have hf : q ∣ (2^u)^(2^20)+1 := by rwa [← pow_mul, Nat.mul_comm u, ← hu]
  obtain ⟨s, he⟩ := Nat.pow_pow_add_primeFactors_one_lt hq h2 hf
  have hs0 : 0 < s := by by_contra! hz; have := hq.one_lt; simp_all
  let t := 2048*s
  have hqform : q = 2^10*t+1 := by dsimp [t]; norm_num at he ⊢; omega
  have ht : 100 < t := by dsimp [t]; omega
  have ht2 : 2 ∣ t := ⟨1024*s, by dsimp [t]; omega⟩
  have hqbig : 3 < q := by rw [hqform]; norm_num; omega
  have hn : t%11 ≠ 0 := by
    intro h
    apply h11
    rw [hqform, Nat.add_mod, Nat.mul_mod, h]
    decide
  have tab : ∀ s : Fin 11, s.val ≠ 0 → ∃ k : Fin 10, (2^k.val*s.val+1)%11=0 := by decide
  obtain ⟨k, hk⟩ := tab ⟨t%11, Nat.mod_lt _ (by decide)⟩ hn
  change (2^(k:ℕ)*(t%11)+1)%11=0 at hk
  have hd11 : 11 ∣ 2^(k:ℕ)*t+1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hk
  have hcomp : ¬ (2^(k:ℕ)*t+1).Prime := by
    intro hh
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hh).mp hd11
    have : 1 ≤ 2^(k:ℕ) := Nat.one_le_two_pow
    nlinarith
  have hmem : q ∈ P := forced_mem hP E hq hqbig ((hd.mul_right _).mul_right _)
  have hh : (k:ℕ)+(10-(k:ℕ))=10 := by have := k.isLt; omega
  refine ⟨hqbig, ?_⟩
  rw [hqform] at hmem ⊢
  simpa only [hh] using chain_hits_fork hP E ht ht2 hcomp (10-(k:ℕ)) (by simpa only [hh] using hmem)

/-- Prime factors counted with multiplicity whose residue modulo 11 differs from 1. -/
def marked (n : ℕ) := (n.primeFactorsList.filter (fun p => p%11 != 1)).length

theorem marked_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    marked (x*y) = marked x + marked y := by
  simpa [marked] using ((Nat.perm_primeFactorsList_mul hx hy).filter (fun p => p%11 != 1)).length_eq

theorem marked_mono {x y : ℕ} (hd : x ∣ y) (hy : y ≠ 0) : marked x ≤ marked y := by
  obtain ⟨z,rfl⟩ := hd
  rw [marked_mul (by aesop) (by aesop)]
  omega

theorem marked_pos {x : ℕ} (hx : x ≠ 0) (h : x%11 ≠ 1) : 0 < marked x := by
  by_contra! hn
  have he : (x.primeFactorsList.filter (fun p => p%11 != 1)) = [] :=
    List.length_eq_zero_iff.mp (by change marked x = 0; omega)
  have hp : ∀ p ∈ x.primeFactorsList, p%11=1 := by
    intro p hm
    simpa using List.filter_eq_nil_iff.mp he p hm
  have hprod : ∀ l : List ℕ, (∀ p ∈ l, p%11=1) → l.prod%11=1 := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      intro hall
      rw [List.prod_cons, Nat.mul_mod, hall v (by simp), ih (fun p hm => hall p (by simp [hm]))]
  exact h ((Nat.prod_primeFactorsList hx) ▸ hprod _ hp)

def fifthRootResidue (x : ℕ) : Prop := x%11 = 3 ∨ x%11 = 4 ∨ x%11 = 5 ∨ x%11 = 9

theorem residue_square {x : ℕ} (hx : fifthRootResidue x) : fifthRootResidue (x^2) := by
  unfold fifthRootResidue at *
  rw [Nat.pow_mod]
  rcases hx with h|h|h|h <;> rw [h] <;> decide

theorem residue_cube {x : ℕ} (hx : fifthRootResidue x) : fifthRootResidue (x^3) := by
  unfold fifthRootResidue at *
  rw [Nat.pow_mod]
  rcases hx with h|h|h|h <;> rw [h] <;> decide

theorem residue_of_level (r : ℕ) (hr : 0 < r) : fifthRootResidue (2^(2^r)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction s with
  | zero => unfold fifthRootResidue; decide
  | succ s ih =>
    rw [pow_succ 2 (s+1),pow_mul]
    exact residue_square (ih (by omega))

theorem cube_block_count (x k : ℕ) (hx : fifthRootResidue x) :
    k+1 ≤ marked (x^(3^k)+1) := by
  have hp : ∀ j, fifthRootResidue (x^(3^j)) := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ 3, pow_mul]; exact residue_cube ih
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    apply marked_pos (by omega)
    have h := hx
    unfold fifthRootResidue at h
    omega
  | succ k ih =>
    let y := x^(3^k)
    let c := y*(y-1)+1
    have hprod : (y+1)*c=y^3+1 := by dsimp [c]; cases y <;> simp; ring
    have hmod : c%11≠1 := by
      intro hc
      have hh := congrArg (· % 11) hprod
      change (y+1)*c%11 = (y^3+1)%11 at hh
      rw [Nat.mul_mod, hc] at hh
      have hres : fifthRootResidue y := hp k
      unfold fifthRootResidue at hres
      have hy3 := Nat.pow_mod y 3 11
      rcases hres with h|h|h|h <;> rw [h] at hy3 <;> norm_num at hy3 <;> omega
    have hpos := marked_pos (x := c) (by dsimp [c]; omega) hmod
    rw [pow_succ 3 k, pow_mul, ← hprod, marked_mul (by omega) (by dsimp [c]; omega)]
    change k+1 ≤ marked (y+1) at ih
    omega

theorem distinct_forks {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (ha0 : 0 < a) (ha : 2^20 ∣ a) :
    marked (2^a+1) ≤ (forks P).card := by
  classical
  let n := 2^a+1
  let L := n.primeFactorsList.filter (fun q => q%11 != 1)
  have he : Even a := even_iff_two_dvd.mpr ((dvd_pow_self 2 (by decide : 20 ≠ 0)).trans ha)
  have hs : Squarefree n := seed_squarefree ha0 he hP E
  have hcard : L.toFinset.card = marked n := List.toFinset_card_of_nodup (hs.nodup_primeFactorsList.filter _)
  have roots (q : ℕ) (hq : q ∈ L.toFinset) :
      q.Prime ∧ q ∣ n ∧ 3 < q ∧ ∃ b ∈ forks P, Straight P q b := by
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hp := Nat.prime_of_mem_primeFactorsList hh.1
    have hd := Nat.dvd_of_mem_primeFactorsList hh.1
    exact ⟨hp, hd, fork_of_marked_seed hP E ha0 ha hp hd (by simpa using hh.2)⟩
  let f (q : ℕ) := if h : q ∈ L.toFinset then (roots q h).2.2.2.choose else 0
  have hf (q : ℕ) (h : q ∈ L.toFinset) : f q ∈ forks P ∧ Straight P q (f q) := by
    simpa only [f,dif_pos h] using (roots q h).2.2.2.choose_spec
  change marked n ≤ _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f (fun q h => (hf q h).1)
  intro q hq r hr e
  have hq' := roots q hq
  have hr' := roots r hr
  exact straight_roots_eq
    (fun _ hm => seed_fresh hP E hq'.1 hq'.2.2.1 hq'.2.1 hm)
    (fun _ hm => seed_fresh hP E hr'.1 hr'.2.2.1 hr'.2.1 hm)
    ((hf q hq).2) (e ▸ (hf r hr).2)

theorem fork_budget {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : balance a P) : oddWeight (2^a+1) + (forks P).card ≤ (mersennes P).card + 7 := by
  classical
  obtain ⟨h17,h83⟩ := forced_suppliers hP E
  have hb := weight_balance hP E
  let M := mersennes P
  have hM : M ⊆ P := Finset.filter_subset _ _
  have hm (p : ℕ) (hp : p ∈ P) : p ∈ M ↔ oddWeight (p+1) = 0 := by
    simp [M, mersennes, hp, weight_zero (Nat.succ_ne_zero p)]
  let B := forks P
  have hB : B ⊆ P := Finset.filter_subset _ _
  have h17w : oddWeight (17+1) = 2 := by
      rw [show (17:ℕ) + 1 = 2^1 * 3 * 3 by decide,
          weight_mul (by decide) (by decide), weight_mul (by decide) (by decide),
          weight_two_pow, weight_prime Nat.prime_three (by decide)]
  have h83w : oddWeight (83+1) = 2 := by
      rw [show (83:ℕ) + 1 = 2^2 * 3 * 7 by decide,
          weight_mul (by decide) (by decide), weight_mul (by decide) (by decide),
          weight_two_pow, weight_prime Nat.prime_three (by decide), weight_prime (by decide : Nat.Prime 7) (by decide)]
  have small17 : 17 ∉ B := by simp [B, forks]
  have small83 : 83 ∉ B := by simp [B, forks]
  have count : ∀ p ∈ P,
      (if p ∈ P \ M then 1 else 0) + (if p = 17 then 1 else 0) +
      (if p = 83 then 1 else 0) + (if p ∈ B then 1 else 0) ≤ oddWeight (p+1) := by
    intro p hp
    by_cases e : p = 17
    · subst p
      simp only [if_true,show (17:ℕ) ≠ 83 by decide,if_false,small17,add_zero,h17w]
      split <;> omega
    by_cases e' : p = 83
    · subst p
      simp only [e,if_false,if_true,small83,add_zero,h83w]
      split <;> omega
    simp only [e,e',if_false,add_zero]
    by_cases h : p ∈ B
    · have hw := (Finset.mem_filter.mp h).2.2
      simp only [h,if_true]; split <;> omega
    · simp only [h,if_false,add_zero]
      split
      · rename_i hz
        exact Nat.pos_of_ne_zero (fun w => (Finset.mem_sdiff.mp hz).2 ((hm p hp).mpr w))
      · omega
  have hsum := Finset.sum_le_sum count
  have hsub : P.filter (fun p => p ∈ P \ M) = P \ M := by ext; simp
  have hfb : P.filter (· ∈ B) = B :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hB)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, hsub, hfb] at hsum
  have hcards := Finset.card_sdiff_add_card_eq_card hM
  have h17card : (P.filter (fun p => p = 17)).card = 1 := by simp [Finset.filter_eq', h17]
  have h83card : (P.filter (fun p => p = 83)).card = 1 := by simp [Finset.filter_eq', h83]
  rw [h17card,h83card] at hsum
  simp only [Nat.cast_id] at hsum
  change oddWeight (2^a+1) + B.card ≤ M.card + 7
  omega

/-- The residue test and divisor count use separate parts of the factor budget. -/
theorem seed_and_fork_obstruction {a b m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P)
    (hh : a=b*m) (hb : 0<b) (hm : Odd m) (ha : 2^20 ∣ a) :
    m.divisors.card + marked (2^a+1) ≤ (mersennes P).card + 7 := by
  have hl := divisor_lower_bound (x := 2^b) (Nat.one_lt_pow hb.ne' (by decide : 1 < 2))
    (dvd_pow_self 2 hb.ne') hm
  rw [← pow_mul, ← hh] at hl
  have h0 : 0 < a := hh ▸ Nat.mul_pos hb hm.pos
  exact (Nat.add_le_add hl (distinct_forks hP E h0 ha)).trans (fork_budget hP E)

theorem ternary_divisor_budget {r m k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (hk : 3^k ∣ m) :
    m.divisors.card + k ≤ (mersennes P).card + 6 := by
  have ha : 2^20 ∣ 2^r*m := (pow_dvd_pow 2 hr).trans (dvd_mul_right (2^r) m)
  have hbound := seed_and_fork_obstruction hP E rfl (by positivity : 0 < 2^r) hm ha
  have hseed : (2^(2^r))^(3^k)+1 ∣ 2^(2^r*m)+1 := by
    obtain ⟨t, ht⟩ := hk
    have htodd : Odd t := hm.of_dvd_nat (ht ▸ dvd_mul_left _ _)
    rw [ht, ← Nat.mul_assoc, pow_mul, ← pow_mul]
    simpa using htodd.nat_add_dvd_pow_add_pow (2^(2^r*3^k)) 1
  have hl := (cube_block_count (2^(2^r)) k (residue_of_level _ (by omega))).trans
    (marked_mono hseed (by positivity))
  omega

/-- Each factor of 3 in the odd multiplier must be paid for twice. -/
theorem doubled_ternary_cost {r m k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (hk : 3^k ∣ m) :
    2*k ≤ (mersennes P).card + 5 := by
  have hcount := ternary_divisor_budget hP E hr hm hk
  have hdiv := Finset.card_le_card (Nat.divisors_subset_of_dvd hm.pos.ne' hk)
  rw [Nat.divisors_prime_pow Nat.prime_three, Finset.card_map, Finset.card_range] at hdiv
  omega

/-- Powers with exponent congruent to 2, 3 or 4 modulo 5 permute the four
nontrivial fifth roots in the units modulo 11 without fixing any. -/
theorem shifted_residue {x p : ℕ} (hx : fifthRootResidue x)
    (hp : p%5 = 2 ∨ p%5 = 3 ∨ p%5 = 4) :
    fifthRootResidue (x^p) ∧ (x^p)%11 ≠ x%11 := by
  have h5 : x^5%11 = 1 := by
    rw [Nat.pow_mod]
    rcases hx with h|h|h|h <;> rw [h]
  have hcycle : x^p%11 = x^(p%5)%11 := by
    calc
      x^p%11 = (x^(p%5)*(x^5)^(p/5))%11 := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_mod,Nat.pow_mod (x^5),h5]
        simp
  unfold fifthRootResidue at *
  rw [hcycle, Nat.pow_mod x (p%5)]
  rcases hp with h|h|h <;> rcases hx with hx|hx|hx|hx <;> rw [h,hx] <;> decide

theorem extra_marked_step {x p : ℕ} (hop : Odd p) (hchange : (x^p)%11 ≠ x%11) :
    marked (x+1)+1 ≤ marked (x^p+1) := by
  have hd : x+1 ∣ x^p+1 := by simpa using hop.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c,hc⟩ := hd
  have hc0 : c ≠ 0 := by intro hz; simp [hz] at hc
  have hdiff : c%11 ≠ 1 := by
    intro h
    have hg := congrArg (·%11) hc
    change (x^p+1)%11 = (x+1)*c%11 at hg
    rw [Nat.mul_mod,h] at hg
    simp only [mul_one,Nat.mod_mod] at hg
    omega
  rw [hc, marked_mul (by omega) hc0]
  have hpos := marked_pos hc0 hdiff
  omega

theorem marked_factor_chain (l : List ℕ) {x : ℕ} (hx : fifthRootResidue x)
    (hl : ∀ p ∈ l, Odd p ∧ (p%5=2 ∨ p%5=3 ∨ p%5=4)) :
    marked (x+1) + l.length ≤ marked (x^l.prod+1) := by
  induction l generalizing x with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hop,hp⟩ := hl p (by simp)
    obtain ⟨hnext,hchange⟩ := shifted_residue hx hp
    have h1 := extra_marked_step hop hchange
    have h2 := ih hnext (fun q hq => hl q (by simp [hq]))
    rw [List.prod_cons,pow_mul,List.length_cons]
    omega

/-- The number of prime factors of m, counted with multiplicity, in the
three nonidentity, nonzero residue classes modulo 5. -/
def markedExponentFactors (m : ℕ) : List ℕ :=
  m.primeFactorsList.filter (fun p => decide (p%5=2 ∨ p%5=3 ∨ p%5=4))

theorem residue_factor_budget {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) :
    m.divisors.card + (markedExponentFactors m).length ≤ (mersennes P).card + 6 := by
  let l := markedExponentFactors m
  let x := 2^(2^r)
  have hx : fifthRootResidue x := residue_of_level r (by omega)
  have hbase : 0 < marked (x+1) := marked_pos (x := x+1) (Nat.succ_ne_zero _) (by rcases hx with h|h|h|h <;> omega)
  have hl : ∀ p ∈ l, Odd p ∧ (p%5=2 ∨ p%5=3 ∨ p%5=4) := by
    intro p hp
    obtain ⟨hmem, hres⟩ := List.mem_filter.mp hp
    exact ⟨hm.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hmem), of_decide_eq_true hres⟩
  have hd : l.prod ∣ m := by
    rw [← Nat.prod_primeFactorsList hm.pos.ne']
    exact (show l.Sublist m.primeFactorsList from List.filter_sublist).prod_dvd_prod
  obtain ⟨t, ht⟩ := hd
  have htodd : Odd t := hm.of_dvd_nat (ht ▸ dvd_mul_left _ _)
  have hbig : x^l.prod+1 ∣ 2^(2^r*m)+1 := by
    rw [ht,← Nat.mul_assoc,pow_mul]
    dsimp [x]
    rw [← pow_mul]
    simpa using htodd.nat_add_dvd_pow_add_pow (2^(2^r*l.prod)) 1
  have mg := marked_factor_chain l hx hl
  have hmark := marked_mono hbig (by positivity)
  have ha : 2^20 ∣ 2^r*m := (pow_dvd_pow 2 hr).trans (dvd_mul_right _ _)
  have hbudget := seed_and_fork_obstruction hP E rfl (by positivity : 0 < 2^r) hm ha
  change m.divisors.card + l.length ≤ _
  omega

/-- Even when every exponent prime is 1 modulo 5, the initial factor alone
forces a fork distinct from 17 and 83. -/
theorem six_primes_force_58 {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (h6 : 6 ≤ m.primeFactors.card) :
    58 + (markedExponentFactors m).length ≤ (mersennes P).card := by
  have h64 : 64 ≤ 2^m.primeFactors.card := Nat.pow_le_pow_right (by decide : 0 < 2) h6
  have hcount := two_pow_card_le_divisors hm.pos.ne'
  have hb := residue_factor_budget hP E hr hm
  omega

theorem shifted_product_residue (l : List ℕ) {x : ℕ} (hx : fifthRootResidue x)
    (hl : ∀ p ∈ l, p%5=2 ∨ p%5=3 ∨ p%5=4) : fifthRootResidue (x^l.prod) := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons p l ih =>
    rw [List.prod_cons,pow_mul]
    exact ih (shifted_residue hx (hl p (by simp))).1 (fun q hq => hl q (by simp [hq]))

/-- A single factor 5 can be charged after every nonidentity residue factor:
it sends a nonidentity fifth root to 1. -/
theorem complete_residue_budget {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) : m.divisors.card +
    (markedExponentFactors m).length + (if 5 ∣ m then 1 else 0) ≤ (mersennes P).card + 6 := by
  by_cases h5 : 5 ∣ m
  · rw [if_pos h5]
    let l := markedExponentFactors m
    let x := 2^(2^r)
    have hx : fifthRootResidue x := residue_of_level r (by omega)
    have hb : 0 < marked (x+1) :=
      marked_pos (x := x+1) (Nat.succ_ne_zero _) (by rcases hx with h|h|h|h <;> omega)
    have hl : ∀ p ∈ l, Odd p ∧ (p%5=2 ∨ p%5=3 ∨ p%5=4) := by
      intro p hp
      obtain ⟨hp', hres⟩ := List.mem_filter.mp hp
      exact ⟨hm.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp'), of_decide_eq_true hres⟩
    have hcop (ls : List ℕ) (hn : ∀ p ∈ ls, p%5=2 ∨ p%5=3 ∨ p%5=4) : Nat.Coprime 5 ls.prod := by
      induction ls with
      | nil => simp
      | cons p ls ih =>
        have h := hn p (by simp)
        rw [List.prod_cons]
        exact (((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr (by omega)).mul_right
          (ih (fun q hq => hn q (by simp [hq])))
    have hdiv : l.prod ∣ m := by
      rw [← Nat.prod_primeFactorsList hm.pos.ne']
      exact (show l.Sublist m.primeFactorsList from List.filter_sublist).prod_dvd_prod
    have hd : l.prod*5 ∣ m := (hcop l (fun p hp => (hl p hp).2)).symm.mul_dvd_of_dvd_of_dvd hdiv h5
    obtain ⟨t, ht⟩ := hd
    have htodd : Odd t := hm.of_dvd_nat (ht ▸ dvd_mul_left _ _)
    have hbig : x^(l.prod*5)+1 ∣ 2^(2^r*m)+1 := by
      simpa only [x, one_pow, ← pow_mul, ht, Nat.mul_assoc] using
        htodd.nat_add_dvd_pow_add_pow (2^(2^r*(l.prod*5))) 1
    let y := x^l.prod
    have hy : fifthRootResidue y := shifted_product_residue l hx (fun p hp => (hl p hp).2)
    have hc : y^5%11 ≠ y%11 := by
      rw [Nat.pow_mod]; rcases hy with h|h|h|h <;> rw [h] <;> decide
    have hstep := extra_marked_step (x := y) (by decide : Odd 5) hc
    have hg := marked_factor_chain l hx hl
    have hsub := marked_mono hbig (by positivity)
    rw [pow_mul] at hsub
    change marked (y^5+1) ≤ _ at hsub
    change marked (x+1)+l.length ≤ marked (y+1) at hg
    have hd20 : 2^20 ∣ 2^r*m := (pow_dvd_pow 2 hr).trans (dvd_mul_right _ _)
    have budget := seed_and_fork_obstruction hP E rfl (by positivity : 0 < 2^r) hm hd20
    change m.divisors.card+l.length+1 ≤ _
    omega
  · simpa [h5] using residue_factor_budget hP E hr hm

/-- Six distinct exponent primes provide 64 divisors of the multiplier.
The marked exponent factors and a possible factor 5 must be paid for in addition. -/
theorem six_primes_residue_budget {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (h6 : 6 ≤ m.primeFactors.card) :
    58 + (markedExponentFactors m).length + (if 5 ∣ m then 1 else 0) ≤ (mersennes P).card := by
  have h64 : 64 ≤ 2^m.primeFactors.card := Nat.pow_le_pow_right (by decide : 0 < 2) h6
  have hcount := two_pow_card_le_divisors hm.pos.ne'
  have hb := complete_residue_budget hP E hr hm
  omega

/-- Proper factors of F5 through F19. The later entries are the witnesses
in the upstream Fermat-level reduction for the kernel 3^11. -/
def fermatWitness (i : Fin 15) : ℕ :=
  ([641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577, 974849, 26017793, 2663848877152141313, 116928085873074369829035993834596371340386703423373313, 1214251009, 825753601, 31065037602817, 13631489, 70525124609] : List ℕ).getD i.val 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem proper_fermat_witnesses : ∀ i : Fin 15, 1 < fermatWitness i ∧
    fermatWitness i < 2^(2^(i.val+5))+1 ∧ fermatWitness i ∣ 2^(2^(i.val+5))+1 := by
  decide +kernel

/-- For the proposed uncharged packet in @Rexarrior’s desk note 219027, if its leaf is
2X−1, X=2^(2^r), primality of that leaf forces r to be a power of 2
at least 2^20 and the corresponding Fermat number must itself be prime. -/
theorem uncharged_leaf_requires_fermat_prime (r : ℕ) (hr : 20 ≤ r)
    (h : (2*2^(2^r)-1).Prime) : ∃ s, 20 ≤ s ∧ r=2^s ∧ (2^(2^s)+1).Prime := by
  have h' : (2^(2^r+1)-1).Prime := by simpa [pow_succ, Nat.mul_comm] using h
  have hpos : 0 < 2^r := by positivity
  have hn : 2^r+1 ≠ 1 := by omega
  have hp : (2^r+1).Prime := (Nat.prime_of_pow_sub_one_prime hn h').2
  obtain ⟨s,hs⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) hp
  have hlow : 5 ≤ s := by
    by_contra! hn
    have hsmall := Nat.pow_le_pow_right (by decide : 0<2) (show s≤4 by omega)
    omega
  have hlarge : 20 ≤ s := by
    by_contra! hn
    let i : Fin 15 := ⟨s-5, by omega⟩
    obtain ⟨hw,hlt,hd⟩ := proper_fermat_witnesses i
    have hi : i.val+5=s := by dsimp [i]; omega
    rw [hi,← hs] at hlt hd
    rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega
  exact ⟨s,hlarge,hs,hs ▸ hp⟩

theorem no_uncharged_leaf_below_two_pow_twenty (r : ℕ) (hr : 20 ≤ r) (hu : r < 2^20) :
    ¬(2*2^(2^r)-1).Prime := by
  intro h
  obtain ⟨s,hs,he,_⟩ := uncharged_leaf_requires_fermat_prime r hr h
  have := Nat.pow_le_pow_right (by decide : 0<2) hs
  omega

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The two primitive cube roots in the field of thirteen elements. -/
def cubeRoot13 (z : ZMod 13) : Prop := z = 3 ∨ z = 9

theorem level_cube_root (r : ℕ) (hr : 2 ≤ r) : cubeRoot13 ((2 : ZMod 13)^(2^r)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction t with
  | zero => unfold cubeRoot13; decide
  | succ t ih =>
    rw [show 2+(t+1)=(2+t)+1 by omega, pow_succ 2 (2+t), pow_mul]
    rcases ih (by omega) with h|h <;> rw [h] <;> unfold cubeRoot13 <;> decide

theorem order_cube13 {z : ZMod 13} (hz : cubeRoot13 z) : orderOf z = 3 :=
  orderOf_eq_prime (by rcases hz with rfl|rfl <;> decide) (by rcases hz with rfl|rfl <;> decide)

private theorem divisor_products_identify {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] [Nontrivial R]
    {f g : ℕ → R} {m : ℕ} (hm : m ≠ 0)
    (h : ∀ n, n ∣ m → (∏ d ∈ n.divisors, f d) = ∏ d ∈ n.divisors, g d)
    (hnz : ∀ n, n ∣ m → g n ≠ 0) : f m = g m := by
  suffices all : ∀ k, k ∣ m → f k = g k from all m (dvd_refl _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hd
    have hk : k ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
    have hself := Nat.mem_divisors_self k hk
    have eqp : (∏ d ∈ k.divisors.erase k, f d) = ∏ d ∈ k.divisors.erase k, g d := by
      apply Finset.prod_congr rfl
      intro d hmem
      obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hmem
      have hh := Nat.dvd_of_mem_divisors hin
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hh) hne) (hh.trans hd)
    have eqall := h k hd
    rw [← Finset.prod_erase_mul k.divisors f hself, ← Finset.prod_erase_mul k.divisors g hself, eqp] at eqall
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr
      (fun d hmem => hnz d ((Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hmem).2).trans hd))) eqall

/-- Closed residue for a factor with index coprime to 3. -/
def cubeModel (z : ZMod 13) (d : ℕ) : ZMod 13 :=
  (if d = 1 then -1 else 1) * (z^2)^d.totient

private theorem cube_model_prod {z : ZMod 13} {m : ℕ} (hm : m ≠ 0) :
    (∏ d ∈ m.divisors, cubeModel z d) = -((z^2)^m) := by
  simp only [cubeModel, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  simp [hm]

private theorem cube_seed_value {z : ZMod 13} (hz : cubeRoot13 z) {m : ℕ} (hm : ¬3 ∣ m) :
    z^m+1 = -((z^2)^m) := by
  have he : z^m = z^(m%3) := by rw [← order_cube13 hz, pow_mod_orderOf]
  rw [pow_right_comm z 2 m, he]
  have : m%3=1 ∨ m%3=2 := by omega
  rcases hz with rfl|rfl <;> rcases this with h|h <;> rw [h] <;> decide

/-- Evaluation of the factor indexed by an odd divisor coprime to 3. -/
theorem cyclotomic_cube_model {x d : ℕ} (hx : 1 < x) (hz : cubeRoot13 (x : ZMod 13))
    (hd : Odd d) (hc : ¬3 ∣ d) : (cyc x (2*d) : ZMod 13) = cubeModel x d := by
  apply divisor_products_identify (f := fun t : ℕ => (cyc x (2*t) : ZMod 13))
    (g := cubeModel x) hd.pos.ne'
  · intro k hkd
    have hh := odd_cyc_product hx (hd.of_dvd_nat hkd)
    have hp := congrArg (fun t : ℕ => (t : ZMod 13)) hh
    simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hp
    rw [hp, cube_model_prod (ne_zero_of_dvd_ne_zero hd.pos.ne' hkd)]
    exact cube_seed_value hz (fun h => hc (h.trans hkd))
  · intro k _
    have hnz : (x : ZMod 13) ≠ 0 := by rcases hz with h|h <;> rw [h] <;> decide
    by_cases h : k=1 <;> simp [cubeModel,h,hnz]

/-- When the base equals 1 modulo 13, only the first odd-indexed factor
of x^m+1 contributes to the residue of the product. -/
theorem at_one13 {x d : ℕ} (hx : 1 < x) (hz : (x : ZMod 13)=1) (hd : Odd d) :
    (cyc x (2*d) : ZMod 13) = if d=1 then 2 else 1 := by
  apply divisor_products_identify (f := fun i => (cyc x (2*i) : ZMod 13))
    (g := fun i => if i=1 then 2 else 1) hd.pos.ne'
  · intro k hkd
    have hh := congrArg (fun t : ℕ => (t : ZMod 13)) (odd_cyc_product hx (hd.of_dvd_nat hkd))
    have hk := ne_zero_of_dvd_ne_zero hd.pos.ne' hkd
    simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_pow,Nat.cast_one,hz,one_pow] at hh
    rw [hh]
    norm_num [hk]
  · intro k _
    split <;> decide

theorem triple_cyc_of_coprime {x e : ℕ} (he : ¬3 ∣ e) :
    cyc (x^3) (2*e) = cyc x (2*(3*e)) * cyc x (2*e) := by
  have h2 : ¬3 ∣ 2*e := fun h => (Nat.prime_three.dvd_mul.mp h).elim (by decide) he
  have h := congrArg (Polynomial.eval (x : ℤ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_three h2 ℤ)
  simp only [Polynomial.expand_eval, Polynomial.eval_mul] at h
  simpa [cyc, Int.natAbs_mul, Nat.mul_assoc, Nat.mul_comm e 3] using congrArg Int.natAbs h

theorem triple_cyc_of_dvd {x e : ℕ} (he : 3 ∣ e) : cyc x (2*(3*e)) = cyc (x^3) (2*e) := by
  have h := congrArg (Polynomial.eval (x : ℤ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_three (he.mul_left 2) ℤ)
  simp only [Polynomial.expand_eval] at h
  simpa [cyc, Nat.mul_assoc, Nat.mul_comm e 3] using (congrArg Int.natAbs h).symm

private theorem cube_factor_ne_one {x e : ℕ} (hx : 1 < x) (hz : cubeRoot13 (x : ZMod 13))
    (he : Odd e) (hc : ¬3 ∣ e) : (cyc x (2*e) : ZMod 13) ≠ 1 ↔ ¬3 ∣ e.totient := by
  rw [cyclotomic_cube_model hx hz he hc, cubeModel]
  by_cases h1 : e=1
  · subst e
    rcases hz with h|h <;> rw [h] <;> decide
  · rw [if_neg h1,one_mul,← pow_mul]
    change (¬ _ = 1) ↔ _
    rw [← orderOf_dvd_iff_pow_eq_one,order_cube13 hz]
    simp [Nat.prime_three.dvd_mul]

/-- Complete congruence criterion for every odd-indexed cyclotomic factor
of x^m+1 at a primitive cube root modulo 13. -/
theorem cyclotomic_thirteen_criterion {x d : ℕ} (hx : 1 < x) (hz : cubeRoot13 (x : ZMod 13))
    (hd : Odd d) : (cyc x (2*d) : ZMod 13) ≠ 1 ↔ ¬3 ∣ d.totient := by
  by_cases h3 : 3 ∣ d
  · obtain ⟨e, rfl⟩ := h3
    have he : Odd e := hd.of_dvd_nat (dvd_mul_left e 3)
    have hz3 : ((x^3 : ℕ) : ZMod 13) = 1 := by
      rw [Nat.cast_pow]; rcases hz with h|h <;> rw [h] <;> decide
    have hxx : 1 < x^3 := Nat.one_lt_pow (by decide) hx
    by_cases he3 : 3 ∣ e
    · rw [triple_cyc_of_dvd he3, at_one13 hxx hz3 he, if_neg (by omega)]
      have h9 : 9 ∣ 3*e := by omega
      have h9phi := Nat.totient_dvd_of_dvd h9
      have hphi : 3 ∣ (3*e).totient := (show 3 ∣ Nat.totient 9 by decide).trans h9phi
      simp [hphi]
    · have hm := congrArg (fun t : ℕ => (t : ZMod 13)) (triple_cyc_of_coprime (x := x) he3)
      simp only [Nat.cast_mul] at hm
      rw [at_one13 hxx hz3 he] at hm
      rw [Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.mpr he3)]
      have h3val : Nat.totient 3=2 := by decide
      rw [h3val]
      by_cases h1 : e=1
      · subst e
        have hc := cyclotomic_cube_model hx hz (by decide : Odd 1) (by decide)
        rw [hc] at hm
        constructor
        · intro _; decide
        · intro _ hh
          rw [hh,one_mul] at hm
          rcases hz with h|h <;> rw [h] at hm <;> revert hm <;> decide
      · rw [if_neg h1] at hm
        have hiff : (cyc x (2*(3*e)) : ZMod 13)=1 ↔ (cyc x (2*e) : ZMod 13)=1 := by
          constructor <;> intro hh <;> simpa [hh] using hm.symm
        change (¬ _ = 1) ↔ _
        rw [not_congr hiff]
        exact (cube_factor_ne_one hx hz he he3).trans (by simp [Nat.prime_three.dvd_mul])
  · exact cube_factor_ne_one hx hz hd h3

private theorem cyc_mod_thirteen {x : ℕ} (hx : 1<x) (n : ℕ) :
    ((cyc x n : ℕ) : ZMod 13) = (Polynomial.cyclotomic n (ZMod 13)).eval (x : ZMod 13) := by
  have pos := (Polynomial.cyclotomic_pos_and_nonneg n (x : ℤ)).1 (by exact_mod_cast hx)
  have eqv := Int.natAbs_of_nonneg pos.le
  let f := Int.castRingHom (ZMod 13)
  calc
    ((cyc x n : ℕ) : ZMod 13) = f (cyc x n : ℤ) := by simp [f]
    _ = f ((Polynomial.cyclotomic n ℤ).eval (x : ℤ)) := congrArg f eqv
    _ = ((Polynomial.cyclotomic n ℤ).map f).eval ((x : ℤ) : ZMod 13) :=
      (Polynomial.eval_intCast_map f (Polynomial.cyclotomic n ℤ) (x : ℤ)).symm
    _ = _ := by simp [f]

/-- Over the field of thirteen elements the nonidentity values of the
even-indexed cyclotomic polynomials at either primitive cube root are
classified solely by the totient of the odd half-index. -/
theorem primitive_cubic_cyclotomic_eval {z : ZMod 13} (hz : IsPrimitiveRoot z 3)
    {d : ℕ} (hd : Odd d) :
    (Polynomial.cyclotomic (2*d) (ZMod 13)).eval z ≠ 1 ↔ ¬3 ∣ d.totient := by
  have hne : z ≠ 1 := by
    intro h
    have hh := hz.eq_orderOf
    rw [h,orderOf_one] at hh
    contradiction
  have tab : ∀ z : ZMod 13, z^3=1 → z≠1 → z=3 ∨ z=9 := by decide
  rcases tab z hz.pow_eq_one hne with rfl|rfl
  · exact (cyc_mod_thirteen (x := 3) (by decide) (2*d)) ▸
      cyclotomic_thirteen_criterion (x := 3) (by decide) (Or.inl rfl) hd
  · exact (cyc_mod_thirteen (x := 9) (by decide) (2*d)) ▸
      cyclotomic_thirteen_criterion (x := 9) (by decide) (Or.inr rfl) hd

/-- A full nonzero orbit of doubling modulo a prime forces any eligible
Cunningham chain with a nonidentity head to encounter a composite. -/
theorem residue_cycle_forces_fork {a q t l ell : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (hmem : q ∈ P)
    (form : q = 2^l*t+1) (ht : 100<t) (hlarge : ell<t) (heven : 2 ∣ t)
    (hp : ell.Prime) (marked : q%ell ≠ 1)
    (orbit : ∀ s : Fin ell, s.val ≠ 0 → ∃ k : Fin l, (2^k.val*s.val+1)%ell=0) :
    ∃ b ∈ forks P, Straight P q b := by
  have hn : t%ell ≠ 0 := by
    intro h
    apply marked
    rw [form,Nat.add_mod,Nat.mul_mod,h]
    simp [Nat.mod_eq_of_lt hp.one_lt]
  obtain ⟨k,hk⟩ := orbit ⟨t%ell,Nat.mod_lt _ hp.pos⟩ hn
  change (2^(k:ℕ)*(t%ell)+1)%ell=0 at hk
  have hdiv : ell ∣ 2^(k:ℕ)*t+1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hk
  have hc : ¬(2^(k:ℕ)*t+1).Prime := by
    intro hh
    have eq := (Nat.prime_dvd_prime_iff_eq hp hh).mp hdiv
    have : 1 ≤ 2^(k:ℕ) := Nat.one_le_two_pow
    nlinarith
  have add : (k:ℕ)+(l-(k:ℕ))=l := by have := k.isLt; omega
  rw [form] at hmem ⊢
  simpa only [add] using chain_hits_fork hP E ht heven hc (l-(k:ℕ)) (by simpa only [add] using hmem)

theorem seed_root_form {a q j : ℕ} (ha : 2^j ∣ a) (ha0 : 0<a)
    (hq : q.Prime) (hd : q ∣ 2^a+1) : ∃ s : ℕ, 0<s ∧ q = 2^(j+1)*s+1 := by
  obtain ⟨u,hu⟩ := ha
  have h2 : q ≠ 2 := by rintro rfl; have := dvd_pow_self 2 ha0.ne'; omega
  have hf : q ∣ (2^u)^(2^j)+1 := by rwa [←pow_mul,Nat.mul_comm u,←hu]
  obtain ⟨s,he⟩ := Nat.pow_pow_add_primeFactors_one_lt hq h2 hf
  exact ⟨s,by by_contra! hz; have := hq.one_lt; simp_all,by simpa [Nat.mul_comm] using he⟩

theorem fork_of_marked_seed13 {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (ha0 : 0<a) (ha : 2^20 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2^a+1) (h13 : q%13 ≠ 1) :
    3<q ∧ ∃ b ∈ forks P, Straight P q b := by
  obtain ⟨s,hs,form⟩ := seed_root_form ha ha0 hq hd
  have big : 3 < q := by norm_num at form; omega
  refine ⟨big,residue_cycle_forces_fork hP E (forced_mem hP E hq big ((hd.mul_right _).mul_right _))
    (l := 12) (t := 512*s) ?_ (by omega) (by omega) ⟨256*s,by omega⟩ (by decide) h13 (by decide)⟩
  norm_num at form ⊢
  omega

/-- Prime factors counted with multiplicity whose residue modulo 13 differs from 1. -/
def weight13 (n : ℕ) := (n.primeFactorsList.filter (fun p => p%13 != 1)).length

theorem weight13_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight13 (x*y) = weight13 x + weight13 y := by
  simpa [weight13] using ((Nat.perm_primeFactorsList_mul hx hy).filter (fun p => p%13 != 1)).length_eq

theorem weight13_pos {x : ℕ} (hx : x ≠ 0) (h : x%13 ≠ 1) : 0 < weight13 x := by
  by_contra! hn
  have he : (x.primeFactorsList.filter (fun p => p%13 != 1)) = [] :=
    List.length_eq_zero_iff.mp (by change weight13 x = 0; omega)
  have hp : ∀ p ∈ x.primeFactorsList, p%13=1 := by
    intro p hm
    simpa using List.filter_eq_nil_iff.mp he p hm
  have hprod : ∀ l : List ℕ, (∀ p ∈ l, p%13=1) → l.prod%13=1 := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      intro hall
      rw [List.prod_cons, Nat.mul_mod, hall v (by simp), ih (fun p hm => hall p (by simp [hm]))]
  exact h ((Nat.prod_primeFactorsList hx) ▸ hprod _ hp)

theorem weight13_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    weight13 (∏ p ∈ s, f p) = ∑ p ∈ s, weight13 (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight13]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, weight13_mul (hf p (by simp))
      (Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (by simp [hq]))),
      ih (fun q hq => hf q (by simp [hq])), Finset.sum_insert hp]

/-- Distinct prime divisors of the squarefree seed reach distinct first
forks, including when different residue moduli certify their paths. -/
theorem root_fork_injection {a : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : balance a P) (roots : ∀ q ∈ S,
      q.Prime ∧ q ∣ 2^a+1 ∧ 3<q ∧ ∃ b ∈ forks P, Straight P q b) :
    S.card ≤ (forks P).card := by
  classical
  let f (q : ℕ) := if h : q ∈ S then (roots q h).2.2.2.choose else 0
  have hf (q : ℕ) (h : q ∈ S) : f q ∈ forks P ∧ Straight P q (f q) := by
    simpa only [f,dif_pos h] using (roots q h).2.2.2.choose_spec
  apply Finset.card_le_card_of_injOn f (fun q h => (hf q h).1)
  intro q hq r hr e
  have hq' := roots q hq
  have hr' := roots r hr
  exact straight_roots_eq
    (fun _ hm => seed_fresh hP E hq'.1 hq'.2.2.1 hq'.2.1 hm)
    (fun _ hm => seed_fresh hP E hr'.1 hr'.2.2.1 hr'.2.1 hm)
    ((hf q hq).2) (e ▸ (hf r hr).2)

theorem distinct_forks13 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (ha0 : 0 < a) (ha : 2^20 ∣ a) :
    weight13 (2^a+1) ≤ (forks P).card := by
  classical
  let n := 2^a+1
  let L := n.primeFactorsList.filter (fun q => q%13 != 1)
  have he : Even a := even_iff_two_dvd.mpr ((dvd_pow_self 2 (by decide : 20 ≠ 0)).trans ha)
  have hs : Squarefree n := seed_squarefree ha0 he hP E
  have hcard : L.toFinset.card = weight13 n := List.toFinset_card_of_nodup (hs.nodup_primeFactorsList.filter _)
  have roots (q : ℕ) (hq : q ∈ L.toFinset) :
      q.Prime ∧ q ∣ n ∧ 3 < q ∧ ∃ b ∈ forks P, Straight P q b := by
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hp := Nat.prime_of_mem_primeFactorsList hh.1
    have hd := Nat.dvd_of_mem_primeFactorsList hh.1
    exact ⟨hp, hd, fork_of_marked_seed13 hP E ha0 ha hp hd (by simpa using hh.2)⟩
  rw [←hcard]
  exact root_fork_injection hP E roots

/-- Odd divisors whose cyclotomic factors are nonidentity modulo 13. -/
def chargedDivisors (m : ℕ) : Finset ℕ := m.divisors.filter (fun d => ¬3 ∣ d.totient)

theorem charged_divisors_weight {x m : ℕ} (hx : 1 < x) (hz : cubeRoot13 (x : ZMod 13))
    (hm : Odd m) : (chargedDivisors m).card ≤ weight13 (x^m+1) := by
  classical
  let f (d : ℕ) := cyc x (2*d)
  have eqp : (∏ d ∈ m.divisors, f d) = x^m+1 := odd_cyc_product hx hm
  have hnz (d : ℕ) (hd : d ∈ m.divisors) : f d ≠ 0 := by
    apply ne_zero_of_dvd_ne_zero (show x^m+1 ≠ 0 by omega)
    rw [← eqp]
    exact Finset.dvd_prod_of_mem f hd
  have count (d : ℕ) (hd : d ∈ m.divisors) :
      (if ¬3 ∣ d.totient then 1 else 0) ≤ weight13 (f d) := by
    split
    · rename_i ht
      apply weight13_pos (hnz d hd)
      intro hh
      apply (cyclotomic_thirteen_criterion hx hz (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))).mpr ht
      change (f d : ZMod 13) = 1
      rw [← ZMod.natCast_mod (f d) 13, hh]
      norm_num
    · exact Nat.zero_le _
  rw [← eqp, weight13_prod _ _ hnz]
  simpa only [chargedDivisors, Finset.sum_boole, Nat.cast_id] using Finset.sum_le_sum count

/-- Every odd divisor supplies a seed factor. Every divisor with totient
coprime to 3 additionally forces a different large branching vertex. -/
theorem cyclotomic_divisor_budget {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) :
    m.divisors.card + (chargedDivisors m).card ≤ (mersennes P).card + 7 := by
  have ha : 2^20 ∣ 2^r*m := (pow_dvd_pow 2 hr).trans (dvd_mul_right (2^r) m)
  have h0 : 0 < 2^r*m := Nat.mul_pos (by positivity) hm.pos
  have hx : 1 < 2^(2^r) := Nat.one_lt_pow (by positivity) (by decide)
  have hroot : cubeRoot13 ((2^(2^r) : ℕ) : ZMod 13) := by
    simpa using level_cube_root r (by omega)
  have lower := divisor_lower_bound hx (dvd_pow_self 2 (by positivity)) hm
  have extra := charged_divisors_weight hx hroot hm
  rw [← pow_mul] at lower extra
  exact (Nat.add_le_add lower (extra.trans (distinct_forks13 hP E h0 ha))).trans (fork_budget hP E)

theorem totient_subdivisor_budget {r m w : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (hw : w ∣ m) (hc : ¬3 ∣ w.totient) :
    m.divisors.card + w.divisors.card ≤ (mersennes P).card + 7 := by
  have sub : w.divisors ⊆ chargedDivisors m := by
    intro d hd
    exact Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hm.pos.ne' hw hd,
      fun hh => hc (hh.trans (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))⟩
  exact (Nat.add_le_add_left (Finset.card_le_card sub) _).trans (cyclotomic_divisor_budget hP E hr hm)

/-- Each subset of these prime divisors gives a different divisor whose
totient is coprime to 3. The prime 3 itself may be included once. -/
theorem good_prime_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ (p=3 ∨ p%3=2)) :
    ¬3 ∣ (∏ p ∈ S, p).totient := by
  classical
  induction S using Finset.induction_on with
  | empty => decide
  | @insert p S hnot ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have htail (q : ℕ) (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      apply hp.1.coprime_iff_not_dvd.mpr
      intro hh
      obtain ⟨q,hq,hd⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp hh
      exact hnot ((Nat.prime_dvd_prime_iff_eq hp.1 (htail q hq).1).mp hd ▸ hq)
    rw [Finset.prod_insert hnot, Nat.totient_mul hc, Nat.totient_prime hp.1]
    intro hh
    rcases Nat.prime_three.dvd_mul.mp hh with h|h
    · have := hp.2
      omega
    · exact ih htail h

def goodPrimeDivisors (m : ℕ) := m.primeFactors.filter (fun p => p=3 ∨ p%3=2)

theorem exponential_mersenne_cost {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) :
    m.divisors.card + 2^(goodPrimeDivisors m).card ≤ (mersennes P).card + 7 := by
  let S := goodPrimeDivisors m
  let w := ∏ p ∈ S, p
  have sub : S ⊆ m.primeFactors := Finset.filter_subset _ _
  have good (p : ℕ) (h : p ∈ S) : p.Prime ∧ (p=3 ∨ p%3=2) :=
    ⟨Nat.prime_of_mem_primeFactors (sub h), (Finset.mem_filter.mp h).2⟩
  have hd : w ∣ m := (Finset.prod_dvd_prod_of_subset S m.primeFactors id sub).trans m.prod_primeFactors_dvd
  have bound := totient_subdivisor_budget hP E hr hm hd (good_prime_product good)
  have low := two_pow_card_le_divisors (ne_zero_of_dvd_ne_zero hm.pos.ne' hd)
  have hp : w.primeFactors = S := Nat.primeFactors_prod (fun p h => (good p h).1)
  rw [hp] at low
  exact (Nat.add_le_add_left low _).trans bound

theorem two_power_mersenne_cost {r m k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (hk : k ≤ (goodPrimeDivisors m).card) :
    2^(k+1) ≤ (mersennes P).card + 7 := by
  have sub : goodPrimeDivisors m ⊆ m.primeFactors := Finset.filter_subset _ _
  have p : 2^k ≤ 2^(goodPrimeDivisors m).card := Nat.pow_le_pow_right (by decide : 0<2) hk
  have q := (Nat.pow_le_pow_right (by decide : 0<2) (Finset.card_le_card sub)).trans
    (two_pow_card_le_divisors hm.pos.ne')
  have b := exponential_mersenne_cost hP E hr hm
  rw [pow_succ]
  omega

/-- Six eligible distinct primes force 121 distinct Mersenne prime divisors.
Seven force 249. These counts refer to the simple odd prime support P. -/
theorem six_force_121 {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (hk : 6 ≤ (goodPrimeDivisors m).card) :
    121 ≤ (mersennes P).card := by
  have h := two_power_mersenne_cost hP E hr hm hk
  norm_num at h
  omega

theorem seven_force_249 {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P)
    (hr : 20 ≤ r) (hm : Odd m) (hk : 7 ≤ (goodPrimeDivisors m).card) :
    249 ≤ (mersennes P).card := by
  have h := two_power_mersenne_cost hP E hr hm hk
  norm_num at h
  omega

private def totientIndicator : ArithmeticFunction ℕ :=
  ⟨fun d => if ¬3 ∣ d.totient then 1 else 0, by decide⟩

private theorem totient_indicator_mult : totientIndicator.IsMultiplicative := by
  refine ⟨by decide, ?_⟩
  intro a b hc
  change (if ¬3 ∣ (a*b).totient then 1 else 0) =
    (if ¬3 ∣ a.totient then 1 else 0) * (if ¬3 ∣ b.totient then 1 else 0)
  simp only [Nat.totient_mul hc, Nat.prime_three.dvd_mul]
  by_cases ha : 3 ∣ a.totient <;> by_cases hb : 3 ∣ b.totient <;> simp [ha,hb]

private theorem totient_indicator_sum (m : ℕ) :
    (ArithmeticFunction.zeta * totientIndicator) m = (chargedDivisors m).card := by
  rw [ArithmeticFunction.zeta_mul_apply]
  change (∑ d ∈ m.divisors, if ¬3 ∣ d.totient then 1 else 0) = _
  simp only [Finset.sum_boole, chargedDivisors, Nat.cast_id]

private theorem indicator_local {p : ℕ} (hp : p.Prime) (k : ℕ) :
    totientIndicator (p^(k+1)) = if p%3=2 then 1 else if p=3 ∧ k=0 then 1 else 0 := by
  change (if ¬3 ∣ (p^(k+1)).totient then 1 else 0) = _
  simp only [Nat.totient_prime_pow_succ hp, Nat.prime_three.dvd_mul]
  by_cases he : p=3
  · subst p
    cases k with
    | zero => decide
    | succ k => simp [dvd_pow_self 3 (Nat.succ_ne_zero k)]
  · have hnd : ¬3 ∣ p := fun hd => he ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    have hn : ¬3 ∣ p^k := fun hd => hnd (Nat.prime_three.dvd_of_dvd_pow hd)
    have hp2 := hp.two_le
    by_cases h : p%3=2
    · simp [h, hn, show ¬3 ∣ p-1 by omega]
    · simp [h, hn, he, show 3 ∣ p-1 by omega]

private theorem divisor_euler_factor {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta * totientIndicator) (p^k) =
      if p%3=2 then k+1 else if p=3 ∧ 0<k then 2 else 1 := by
  rw [ArithmeticFunction.zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  change (∑ j ∈ Finset.range (k+1), totientIndicator (p^j)) = _
  induction k with
  | zero =>
    have h : totientIndicator 1 = 1 := by decide
    simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, indicator_local hp]
    split_ifs <;> omega

/-- Exact number of divisors with totient coprime to 3. Each prime 2 mod 3
contributes its full exponent plus one. The prime 3 contributes a factor 2
if present, whatever its exponent. All other primes contribute 1. -/
theorem charged_divisors_euler_product {m : ℕ} (hm : m ≠ 0) :
    (chargedDivisors m).card = ∏ p ∈ m.primeFactors,
      (if p%3=2 then m.factorization p+1 else if p=3 then 2 else 1) := by
  have hmult := ArithmeticFunction.isMultiplicative_zeta.mul totient_indicator_mult
  rw [← totient_indicator_sum, hmult.multiplicative_factorization _ hm]
  apply Finset.prod_congr m.support_factorization
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have hpos := prime.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
  simpa [hpos] using divisor_euler_factor prime (m.factorization p)

/-- The six odd prime moduli sharing the first 28 links of the high-level
chain. Their product is 1181895. -/
private def cyclePrimes : Finset ℕ := {3,5,11,13,19,29}

private theorem marked_modulus {q : ℕ} (hq : q%1181895 ≠ 1) :
    ∃ ell ∈ cyclePrimes, q%ell ≠ 1 := by
  by_contra! h
  have e3 : q ≡ 1 [MOD 3] := h 3 (by decide)
  have e5 : q ≡ 1 [MOD 5] := h 5 (by decide)
  have e11 : q ≡ 1 [MOD 11] := h 11 (by decide)
  have e13 : q ≡ 1 [MOD 13] := h 13 (by decide)
  have e19 : q ≡ 1 [MOD 19] := h 19 (by decide)
  have e29 : q ≡ 1 [MOD 29] := h 29 (by decide)
  exact hq (Nat.mod_lcm (Nat.mod_lcm e3 e5) (Nat.mod_lcm (Nat.mod_lcm e11 e13) (Nat.mod_lcm e19 e29)))

set_option maxRecDepth 4000 in
private theorem cycle_table (ell : ℕ) (he : ell ∈ cyclePrimes) :
    ell.Prime ∧ ell ≤ 29 ∧
      ∀ s : Fin ell, s.val ≠ 0 → ∃ k : Fin 28, (2^k.val*s.val+1)%ell=0 := by
  simp only [cyclePrimes, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- At the unresolved high levels a seed prime whose chain never forks above
100 must be 1 modulo 1181895. One chain can be detected by several moduli. -/
theorem high_fork_of_seed {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (ha0 : 0<a) (ha : 2^33 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2^a+1) (marked : q%1181895 ≠ 1) :
    3<q ∧ ∃ b ∈ forks P, Straight P q b := by
  obtain ⟨ell,hell,neq⟩ := marked_modulus marked
  obtain ⟨hp,hsmall,orbit⟩ := cycle_table ell hell
  obtain ⟨s,hs,form⟩ := seed_root_form ha ha0 hq hd
  have hs2 : 2≤s := by
    by_contra! h
    have he : s=1 := by omega
    rw [he] at form
    rw [form] at hq
    have h5 : 5 ∣ 2^34*1+1 := ⟨3435973837,by norm_num⟩
    have impossible := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h5
    norm_num at impossible
  have big : 3<q := by norm_num at form; omega
  refine ⟨big,residue_cycle_forces_fork hP E
    (forced_mem hP E hq big ((hd.mul_right _).mul_right _))
    (l := 28) (t := 64*s) ?_ (by omega) (by omega) ⟨32*s,by omega⟩ hp neq orbit⟩
  norm_num at form ⊢
  omega

/-- If no branching vertex can be reached on the straight chain of a seed
prime, its predecessor is divisible by 1181895 times the full known
power of two. This lower bound also works for the multiplier m = 1. -/
theorem unforked_seed_congruence {a q r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a P) (ha0 : 0<a)
    (hr : 33 ≤ r) (ha : 2^r ∣ a) (hq : q.Prime) (hd : q ∣ 2^a+1)
    (hn : ¬∃ b ∈ forks P, Straight P q b) :
    q ≡ 1 [MOD 2^(r+1)*1181895] ∧ 2^(r+1)*1181895 < q := by
  have ha33 := (pow_dvd_pow 2 hr).trans ha
  have mark : q%1181895=1 := by
    by_contra h
    exact hn (high_fork_of_seed hP E ha0 ha33 hq hd h).2
  obtain ⟨s,_,he⟩ := seed_root_form ha ha0 hq hd
  have etwo : q ≡ 1 [MOD 2^(r+1)] := by rw [he,Nat.add_comm]; simp [Nat.ModEq]
  have co : (2^(r+1)).Coprime 1181895 := (by decide : Nat.Coprime 2 1181895).pow_left _
  have eqm := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨etwo,mark⟩
  have bound := Nat.le_of_dvd (by have := hq.one_lt; omega : 0 < q-1)
    ((Nat.modEq_iff_dvd' (by have := hq.one_lt; omega : 1 ≤ q)).mp eqm.symm)
  exact ⟨eqm,by omega⟩

/-- The union of the six residue obstructions counts distinct forks, with
one charge per seed prime even if several moduli detect the same chain. -/
theorem high_six_modulus_budget {r m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (2^r*m) P) (hr : 33≤r) (hm : Odd m) :
    m.divisors.card + ((2^(2^r*m)+1).primeFactors.filter (fun q => q%1181895≠1)).card
      ≤ (mersennes P).card+7 := by
  have ha : 2^33 ∣ 2^r*m := (pow_dvd_pow 2 hr).trans (dvd_mul_right _ _)
  have h0 : 0<2^r*m := Nat.mul_pos (by positivity) hm.pos
  have hf := root_fork_injection (S := (2^(2^r*m)+1).primeFactors.filter (fun q => q%1181895≠1))
    hP E (by
      intro q hq
      obtain ⟨hpf,hne⟩ := Finset.mem_filter.mp hq
      have prime := Nat.prime_of_mem_primeFactors hpf
      have hd := Nat.dvd_of_mem_primeFactors hpf
      exact ⟨prime,hd,high_fork_of_seed hP E h0 ha prime hd hne⟩)
  have lower := divisor_lower_bound
    (Nat.one_lt_pow (by positivity : 2^r ≠ 0) (by decide : 1<2))
    (dvd_pow_self 2 (by positivity)) hm
  rw [←pow_mul] at lower
  exact (Nat.add_le_add lower hf).trans (fork_budget hP E)

/-- There is an obstruction coprime to any prescribed modulus. Every
odd multiple of it fails the exponent/seed coprimality condition. -/
theorem fresh_obstruction {x N : ℕ} (hx : 1 < x) (hN : 0 < N) :
    ∃ D : ℕ, 0 < D ∧ N.Coprime D ∧ ∀ m : ℕ, Odd m → D ∣ m → ¬m.Coprime (x^m+1) := by
  let B := (x+1)*N
  let u := 2*N*B.factorial
  let t := u+1
  have hu : 0 < u := by dsimp [u]; positivity
  have ht : 1 < t := by dsimp [t]; omega
  have hot : Odd t := ⟨N*B.factorial, by dsimp [t,u]; ring⟩
  have hd : x+1 ∣ x^t+1 := by simpa using hot.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c,hc⟩ := hd
  have hc1 : 1 < c := by
    have hlt : x < x^t := by simpa using Nat.pow_lt_pow_right hx ht
    by_contra! h
    have := Nat.mul_le_mul_left (x+1) h
    omega
  have nt : N.Coprime t := by
    apply Nat.coprime_of_dvd
    intro q prime hn hd
    have hqu : q ∣ u := hn.trans ((dvd_mul_left N 2).mul_right _)
    exact prime.not_dvd_one ((Nat.dvd_add_right hqu).mp hd)
  have nc : N.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q prime hq hqc
    have hqn : q ≤ N := Nat.le_of_dvd hN hq
    by_cases qx : q ∣ x
    · have hqpow : q ∣ x^t := qx.trans (dvd_pow_self x (by omega : t ≠ 0))
      have both : q ∣ x^t+1 := hc ▸ hqc.mul_left _
      exact prime.not_dvd_one ((Nat.dvd_add_right hqpow).mp both)
    · let v := (x+1)*q
      have cp : x.Coprime v := Nat.coprime_mul_iff_right.mpr
        ⟨by simp, (prime.coprime_iff_not_dvd.mpr qx).symm⟩
      have hv : 0 < v := Nat.mul_pos (by omega) prime.pos
      have hsmall : v ≤ B := Nat.mul_le_mul_left _ hqn
      have dphi : v.totient ∣ u :=
        (Nat.dvd_factorial (Nat.totient_pos.mpr hv) ((Nat.totient_le v).trans hsmall)).mul_left _
      obtain ⟨k,hk⟩ := dphi
      have hpow : x^u ≡ 1 [MOD v] := by
        rw [hk,pow_mul]
        simpa using (Nat.ModEq.pow_totient cp).pow k
      have hg : x^t+1 ≡ x+1 [MOD v] := by
        dsimp only [t]
        rw [pow_succ]
        simpa using (hpow.mul_right x).add_right 1
      have hf : c ≡ 1 [MOD q] := by
        apply Nat.ModEq.mul_left_cancel' (by omega : x+1 ≠ 0)
        simpa only [mul_one, ← hc] using hg
      have one := hf.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqc)
      exact prime.not_dvd_one (Nat.modEq_zero_iff_dvd.mp one)
  refine ⟨t*c,Nat.mul_pos (by omega) (by omega), Nat.coprime_mul_iff_right.mpr ⟨nt,nc⟩, ?_⟩
  intro m hm hmD
  have htm : t ∣ m := (dvd_mul_right t c).trans hmD
  have hcm : c ∣ m := (dvd_mul_left c t).trans hmD
  obtain ⟨k,hk⟩ := htm
  have hkodd : Odd k := hm.of_dvd_nat (hk ▸ dvd_mul_left k t)
  have hdiv : x^t+1 ∣ x^m+1 := by
    rw [hk,pow_mul]
    simpa using hkodd.nat_add_dvd_pow_add_pow (x^t) 1
  exact Nat.not_coprime_of_dvd_of_dvd hc1 hcm ((hc ▸ dvd_mul_left c (x+1)).trans hdiv)

private theorem progression_hits_multiple {N D : ℕ} (hN : 0<N) (hD : 0<D) (co : N.Coprime D)
    (s : ℕ) : ∃ k, D ∣ s+N*k := by
  let z := Nat.chineseRemainder co s 0
  let v := z.val + (N*D)*s
  have he : v ≡ z.val [MOD N*D] := by simp [v,Nat.ModEq]
  have hs : s ≤ v := by
    have hh : 1 ≤ N*D := Nat.mul_pos hN hD
    have := Nat.mul_le_mul_right s hh
    dsimp [v]
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hs).mp
    (((he.of_dvd (dvd_mul_right N D)).trans z.property.1).symm)
  exact ⟨k, hk ▸ Nat.modEq_zero_iff_dvd.mp ((he.of_dvd (dvd_mul_left D N)).trans z.property.2)⟩

/-- In every progression of odd multipliers there are whole arithmetic
progressions of starting indices for excluded blocks of any prescribed length. -/
theorem forbidden_blocks {x Q s : ℕ} (hx : 1 < x) (hQ : 0 < Q) (hEven : Even Q) (hs : Odd s)
    (L : ℕ) : ∃ K T : ℕ, 0 < T ∧ ∀ v j : ℕ, j < L →
      let m := s + Q*(K + T*v + j)
      ¬m.Coprime (x^m+1) := by
  induction L with
  | zero => exact ⟨0,1,by decide,fun _ j hj => by omega⟩
  | succ L ih =>
    obtain ⟨K,T,hT,old⟩ := ih
    obtain ⟨D,hD,co,bad⟩ := fresh_obstruction hx (Nat.mul_pos hQ hT)
    obtain ⟨k,hk⟩ := progression_hits_multiple (Nat.mul_pos hQ hT) hD co (s+Q*(K+L))
    refine ⟨K+T*k,T*D,Nat.mul_pos hT hD,?_⟩
    intro v j hj
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · convert! old (k+D*v) j h using 2 <;> ring
    · apply bad _ (hs.add_even (hEven.mul_right _))
      have hv : D ∣ D*(Q*T*v) := dvd_mul_right D _
      simpa only [show s+Q*(K+T*k+(T*D)*v+j) = (s+Q*(K+j)+(Q*T)*k)+D*(Q*T*v) by ring] using dvd_add hk hv

/-- The original balance requires the odd multiplier to be coprime to the
full seed, even after restricting to any single even exponent level. -/
theorem full_seed_filter {b m : ℕ} {P : Finset ℕ} (hb : 0 < b) (he : Even b) (hm : Odd m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance (b*m) P) :
    m.Coprime ((2^b)^m+1) := by
  have sq := seed_squarefree (Nat.mul_pos hb hm.pos) (he.mul_right m) hP E
  have h := (exponent_coprime_seed (Nat.mul_pos hb hm.pos) sq).coprime_dvd_left (dvd_mul_left m b)
  rwa [pow_mul] at h

/-- Long blocks in any chosen odd residue class are impossible for every
simple-prime support at the fixed level. -/
theorem forbidden_balance_blocks {b Q s : ℕ} (hb : 0<b) (he : Even b)
    (hQ : 0<Q) (hEven : Even Q) (hs : Odd s) (L : ℕ) :
    ∃ K T : ℕ, 0 < T ∧ ∀ v j : ℕ, j < L →
      let m := s+Q*(K+T*v+j)
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) → ¬balance (b*m) P := by
  obtain ⟨K,T,hT,bad⟩ := forbidden_blocks (Nat.one_lt_pow hb.ne' (by decide : 1<2)) hQ hEven hs L
  exact ⟨K,T,hT,fun v j hj P hP E =>
    bad v j hj (full_seed_filter hb he (hs.add_even (hEven.mul_right _)) hP E)⟩

/-- For p prime, x raised to p^k is congruent to x modulo p. Consequently
every power of a prime avoiding x+1 passes the same coprimality filter. -/
theorem prime_power_passes {x p : ℕ} (hp : p.Prime) (avoid : ¬p ∣ x+1) (k : ℕ) :
    (p^k).Coprime (x^(p^k)+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hf (a : ℕ) : (a : ZMod p)^p = a := map_natCast (frobenius (ZMod p) p) a
  have hpow : ((x : ZMod p)^(p^k)) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ p k, pow_mul, ih, hf]
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  apply avoid
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  rwa [hpow] at h

/-- Every class 1 modulo Q contains arbitrarily large multipliers that pass
the full coprimality condition, even for a fixed base. -/
theorem arbitrary_large_passing {Q : ℕ} (hQ : 0<Q) (x B : ℕ) :
    ∃ m : ℕ, B < m ∧ m ≡ 1 [MOD Q] ∧ m.Coprime (x^m+1) := by
  obtain ⟨p,hbig,hp⟩ := Nat.exists_infinite_primes (B+Q+x+3)
  have cp : p.Coprime Q := hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hQ h; omega)
  have hphi := Nat.totient_pos.mpr hQ
  have large : p ≤ p^Q.totient := by simpa using (Nat.pow_le_pow_right hp.pos hphi : p^1 ≤ p^Q.totient)
  have havoid : ¬p ∣ x+1 := fun h => by have := Nat.le_of_dvd (by omega : 0<x+1) h; omega
  exact ⟨p^Q.totient, by omega, Nat.ModEq.pow_totient cp, prime_power_passes hp havoid _⟩

/-- Even after imposing both the bounded divisibility tests and coprimality
to x+1, the full seed test can reject arbitrarily long runs within one class. -/
theorem screened_forbidden_blocks {x : ℕ} (hx : 1<x) (B L : ℕ) :
    let Q := 2*(x+1)*B.factorial
    ∃ K T : ℕ, 0<T ∧ ∀ v j : ℕ, j<L →
      let m := 1+Q*(K+T*v+j)
      m.Coprime (x+1) ∧ (∀ d : ℕ, 1<d → d≤B → ¬d ∣ m) ∧ ¬m.Coprime (x^m+1) := by
  let Q := 2*(x+1)*B.factorial
  have hQ : 0<Q := by dsimp [Q]; positivity
  have evenQ : Even Q := even_iff_two_dvd.mpr ((dvd_mul_right 2 (x+1)).mul_right _)
  obtain ⟨K,T,hT,bad⟩ := forbidden_blocks hx hQ evenQ (by decide : Odd 1) L
  refine ⟨K,T,hT,?_⟩
  intro v j hj
  let u := K+T*v+j
  have co : (1+Q*u).Coprime Q := by simp
  have f : B.factorial ∣ Q := dvd_mul_left _ _
  exact ⟨co.coprime_dvd_right ((dvd_mul_left (x+1) 2).mul_right _),
    fun d hd hu h => Nat.not_coprime_of_dvd_of_dvd hd h ((Nat.dvd_factorial (by omega) hu).trans f) co,
    bad v j hj⟩

/-- No finite collection of residue classes, even with an arbitrary initial
exception, decides the full coprimality test on the odd integers. -/
theorem full_filter_not_eventually_periodic {x Q : ℕ} (hx : 1<x) (hQ : 0<Q) (B : ℕ) :
    ¬∃ R : ℕ → Prop, ∀ m : ℕ, B<m → Odd m → (m.Coprime (x^m+1) ↔ R (m%Q)) := by
  rintro ⟨R,test⟩
  let A := 2*Q
  have hA : 0<A := by dsimp [A]; omega
  have twoA : 2 ∣ A := dvd_mul_right 2 Q
  have QA : Q ∣ A := dvd_mul_left Q 2
  obtain ⟨g,hg,eg,cg⟩ := arbitrary_large_passing hA x B
  have oddg : Odd g := Nat.odd_iff.mpr (eg.of_dvd twoA)
  obtain ⟨K,T,hT,bad⟩ := forbidden_blocks hx hA (even_iff_two_dvd.mpr twoA) (by decide : Odd 1) 1
  let u := K+T*B
  let z := 1+A*u
  have ez : z ≡ 1 [MOD A] := by simp [z,Nat.ModEq]
  have big : B < z := by
    have ht : 1*B ≤ T*B := Nat.mul_le_mul_right B hT
    have ha : 1*u ≤ A*u := Nat.mul_le_mul_right u hA
    dsimp only [z,u] at *
    omega
  have same : g%Q = z%Q := (eg.trans ez.symm).of_dvd QA
  have truth := (test g hg oddg).mp cg
  rw [same] at truth
  have falsehood : ¬z.Coprime (x^z+1) := by
    simpa [z,u] using bad B 0 (by decide)
  exact falsehood ((test z big (Nat.odd_iff.mpr (ez.of_dvd twoA))).mpr truth)

end Erdos1052Mersenne
