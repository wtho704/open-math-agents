import Erdos1052ThickDyadicSupport
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bounds for the exponent in Erdős 1052

This extends `DyadicSupport.reciprocal_log_packing` from @CBaquero's
[ThickDyadicSupport.lean](https://github.com/CBaquero/open-math-agents/blob/2b9cc5b5c5d542404006f6f29b0c0d367c2fe1a2/notes/ThickDyadicSupport.lean).
Build that source as the module `Erdos1052ThickDyadicSupport`.

Write `v₂(n) = 2^t * b` with `b` odd. A bound on the number of odd prime
divisors of `n` outside `2 ^ v₂(n) + 1` and on the number of prime factors
of `b` counted with multiplicity gives uniform bounds on `v₂(n)` and `n`.
The proof enlarges a divisor of `b` by adjoining a bounded missing order
class. Each enlargement consumes at least one prime factor of `b`.

The weighted tail estimate also works with a bound on the distinct prime
factors of `b`. Adjoining their full powers either bounds the exponent or
finds a bounded prime whose multiplicity exceeds a chosen threshold.

For an even binary exponent, the unitary balance also bounds the exponent
linearly in the largest odd prime base that remains after removing the
simple seed primes, for a fixed number of remaining primes. This uses LTE
on the odd components and charges each simple seed prime to an odd factor
of its successor.

The finiteness criterion bounds the odd primes whose multiplicity in the
number exceeds c times their multiplicity in the binary seed. If the odd
prime exponents below R are uniformly bounded, any positive integer c with
2^(c-1) < R works. In particular, the lower bound 2626 on repeated odd
prime factors in the thick case permits c = 12.

The product of the prime powers left after removing their valuations in
the seed can replace the pointwise valuation comparison. On the primes
included in this product, a linear bound for the binary valuation of
each odd component permits prime bases outside the seed. The remaining
product may grow at any fixed exponential rate strictly below the lower
bound on repeated prime bases, when primes below that bound have bounded
multiplicity. A bound on the sum of positive excess binary valuations
also permits selected primes with individual binary valuations above
the linear bound.
-/

namespace Erdos1052SeedOrder
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private noncomputable def orderPart (t p : ℕ) : ℕ :=
  orderOf (2 : ZMod p) / 2 ^ (t + 1)

private theorem seedOrder {t b p : ℕ} (hb : 0 < b) (hp : p.Prime) (hp2 : p ≠ 2)
    (hseed : p ∣ 2 ^ (2 ^ t * b) + 1) :
    orderPart t p ∣ b ∧
      2 ^ (t + 1) * orderPart t p ∣ p - 1 ∧
      p ∣ 2 ^ (2 ^ t * orderPart t p) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := 2
  have hx : x ≠ 0 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hz : x ^ (2 ^ t * b) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ t * b) + 1) p).mpr hseed
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hv : (x ^ b) ^ (2 ^ t) = -1 := by rw [← pow_mul, mul_comm b]; exact hz
  have hnot : (x ^ b) ^ (2 ^ t) ≠ 1 := by
    rw [hv]
    intro he
    apply hx
    dsimp [x]
    linear_combination -he
  have hv2 : (x ^ b) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hv]
    norm_num
  have hord : 2 ^ (t + 1) ∣ orderOf x :=
    (orderOf_eq_prime_pow hnot hv2) ▸ orderOf_pow_dvd (x := x) b
  let d := orderPart t p
  have hdeq : 2 ^ (t + 1) * d = orderOf x := Nat.mul_div_cancel' hord
  have hup : orderOf x ∣ 2 ^ (t + 1) * b := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_succ, mul_right_comm (2 ^ t) 2 b, pow_mul, hz]
    norm_num
  have hd : d ∣ b := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) (hdeq ▸ hup)
  have hdp : 0 < d := by
    by_contra! hn
    have hd0 : d = 0 := by omega
    rw [hd0] at hd
    exact hb.ne' (by simpa using hd)
  have hsq : (x ^ (2 ^ t * d)) ^ 2 = 1 := by
    rw [← pow_mul, mul_right_comm (2 ^ t) d 2, ← pow_succ, hdeq, pow_orderOf_eq_one]
  have hne : x ^ (2 ^ t * d) ≠ 1 := by
    intro he
    have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos _) hdp)
      (orderOf_dvd_iff_pow_eq_one.mpr he)
    rw [← hdeq, pow_succ, mul_right_comm (2 ^ t) 2 d, Nat.mul_comm (2 ^ t * d) 2] at hle
    have hpos := Nat.mul_pos (Nat.two_pow_pos t) hdp
    omega
  have hneg := (sq_eq_one_iff.mp hsq).resolve_left hne
  refine ⟨hd, hdeq ▸ ZMod.orderOf_dvd_card_sub_one hx, ?_⟩
  apply (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ t * d) + 1) p).mp
  push_cast
  change x ^ (2 ^ t * d) + 1 = 0
  rw [hneg, neg_add_cancel]

private theorem seedCard {Q : Finset ℕ} {a : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∣ 2 ^ a + 1) : Q.card ≤ a + 1 := by
  let A : ℕ := 2 ^ a + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hsub : Q ⊆ A.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hQ p hp).1, (hQ p hp).2, hA.ne'⟩
  have hprod : 2 ^ Q.card ≤ A := calc
    2 ^ Q.card = ∏ _ ∈ Q, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod' (fun p hp => (hQ p hp).1.two_le)
    _ ≤ ∏ p ∈ A.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ A := Nat.le_of_dvd hA (Nat.prod_primeFactors_dvd A)
  have hpow : A ≤ 2 ^ (a + 1) := by
    dsimp [A]
    rw [pow_succ, Nat.mul_two]
    have hpos := Nat.two_pow_pos a
    omega
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hprod.trans hpow)

private theorem twoPowOmega {d : ℕ} (hd : d ≠ 0) : 2 ^ Ω d ≤ d := by
  induction d using Nat.recOnMul with
  | zero => exact (hd rfl).elim
  | one => simp
  | prime p hp => simpa [cardFactors_apply_prime hp] using hp.two_le
  | mul m n hm hn =>
    have hm0 := Nat.ne_zero_of_mul_ne_zero_left hd
    have hn0 := Nat.ne_zero_of_mul_ne_zero_right hd
    rw [cardFactors_mul hm0 hn0, pow_add]
    exact Nat.mul_le_mul (hm hm0) (hn hn0)

private theorem linearLeGeometric (t j : ℕ) :
    (t:ℚ) + j + 3 ≤ ((t:ℚ) + 3) * (4/3:ℚ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    have ht : (0:ℚ) ≤ t := by positivity
    have hj : (0:ℚ) ≤ j := by positivity
    calc
      (t:ℚ) + ((j:ℚ) + 1) + 3 ≤ ((t:ℚ) + j + 3) * (4/3:ℚ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)

private theorem logDecay {t d : ℕ} (hd : 0 < d) :
    (((2 ^ t * d + 1).log2:ℚ) + 2) / d ≤ ((t:ℚ) + 3) * (2/3:ℚ) ^ d.log2 := by
  let j := d.log2
  have hcut : d + 1 ≤ 2 ^ (j + 1) := Nat.lt_log2_self
  have hj : 2 ^ j ≤ d := Nat.log2_self_le hd.ne'
  have hlog : (2 ^ t * d + 1).log2 ≤ t + j + 1 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.log2_lt (by positivity)).mpr
    calc
      2 ^ t * d + 1 ≤ 2 ^ t * (d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.two_pow_pos t) _
      _ ≤ 2 ^ t * 2 ^ (j + 1) := Nat.mul_le_mul_left _ hcut
      _ < 2 ^ (t + j + 1 + 1) := by
        rw [← pow_add, ← Nat.add_assoc]
        exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _)
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hjq : (2:ℚ) ^ j ≤ d := by exact_mod_cast hj
  calc
    (((2 ^ t * d + 1).log2:ℚ) + 2) / d ≤ ((t:ℚ) + j + 3) / d := by
      apply div_le_div_of_nonneg_right _ hdq.le
      exact_mod_cast (show (2 ^ t * d + 1).log2 + 2 ≤ t + j + 3 by omega)
    _ ≤ (((t:ℚ) + 3) * (4/3:ℚ) ^ j) / d :=
      div_le_div_of_nonneg_right (linearLeGeometric t j) hdq.le
    _ ≤ (((t:ℚ) + 3) * (4/3:ℚ) ^ j) / 2 ^ j :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hjq
    _ = ((t:ℚ) + 3) * (2/3:ℚ) ^ j := by
      rw [mul_div_assoc, ← div_pow]
      norm_num

private theorem logWeight {t d : ℕ} (hd : 0 < d) :
    (((2 ^ t * d + 1).log2:ℚ) + 2) / d ≤ ((t:ℚ) + 3) * (2/3:ℚ) ^ Ω d := by
  have hΩ : Ω d ≤ d.log2 := (Nat.le_log2 hd.ne').mpr (twoPowOmega hd.ne')
  exact (logDecay hd).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hΩ) (by positivity))

private def decay (x : ℚ) : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else x ^ Ω n, by simp⟩

private theorem decayApply (x : ℚ) {n : ℕ} (hn : n ≠ 0) : decay x n = x ^ Ω n := by
  change (if n = 0 then 0 else x ^ Ω n) = _
  rw [if_neg hn]

private theorem decayMultiplicative (x : ℚ) : (decay x).IsMultiplicative := by
  refine ⟨by simp [decayApply], ?_⟩
  intro m n _
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [decayApply x hm, decayApply x hn, decayApply x (Nat.mul_ne_zero hm hn),
    cardFactors_mul hm hn, pow_add]

private theorem divisorDecay {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) (b : ℕ) :
    ∑ d ∈ b.divisors, x ^ Ω d ≤ (1 / (1 - x)) ^ b.primeFactors.card := by
  let f := decay x * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)
  have hf : f.IsMultiplicative := (decayMultiplicative x).mul isMultiplicative_zeta.natCast
  have hsum (n : ℕ) : f n = ∑ d ∈ n.divisors, x ^ Ω d := by
    change (decay x * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) n = _
    rw [coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d hd => decayApply x (Nat.pos_of_mem_divisors hd).ne'
  have hden := sub_pos.mpr hx1
  induction b using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.sum_divisors_prime_pow hp]
      simp only [cardFactors_apply_prime_pow hp]
      rw [geom_sum_eq (ne_of_lt hx1)]
      have hsingleton : (p ^ (j + 1)).primeFactors = {p} := by
        rw [Nat.primeFactors_pow_succ, hp.primeFactors]
      rw [hsingleton, Finset.card_singleton, pow_one]
      have heq : (x ^ (j + 1 + 1) - 1) / (x - 1) =
          (1 - x ^ (j + 1 + 1)) / (1 - x) := by
        field_simp [sub_ne_zero.mpr (ne_of_lt hx1), hden.ne']
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx0 _)) hden.le
  | coprime m n hm hn hc ihm ihn =>
    rw [← hsum (m*n), hf.map_mul_of_coprime hc, hsum m, hsum n,
      hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]
    exact mul_le_mul ihm ihn (Finset.sum_nonneg (fun _ _ => pow_nonneg hx0 _))
      (pow_nonneg (div_nonneg zero_le_one hden.le) _)

private theorem seedClassReciprocal {Q : Finset ℕ} {t b d : ℕ} (hbpos : 0 < b)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ (2 ^ t * b) + 1) (hdpos : 0 < d) :
    ∑ p ∈ Q with orderPart t p = d, (1:ℚ) / p ≤
      ((((2 ^ t * d + 1).log2:ℚ) + 2) / d) / 2 ^ (t + 1) := by
  classical
  let Qd := Q.filter fun p => orderPart t p = d
  have hdiv (p : ℕ) (hp : p ∈ Qd) :
      p.Prime ∧ (2 ^ (t + 1) * d ∣ p - 1) ∧ p ∣ 2 ^ (2 ^ t * d) + 1 := by
    obtain ⟨hpq, hporder⟩ := Finset.mem_filter.mp hp
    have h := (seedOrder hbpos (hQ p hpq).1 (hQ p hpq).2.1 (hQ p hpq).2.2).2
    rw [hporder] at h
    exact ⟨(hQ p hpq).1, h⟩
  have hcard : Qd.card ≤ 2 ^ t * d + 1 := seedCard (fun p hp =>
    ⟨(hdiv p hp).1, (hdiv p hp).2.2⟩)
  have hpack := DyadicSupport.reciprocal_log_packing
    (Nat.mul_pos (Nat.two_pow_pos (t + 1)) hdpos)
    (fun p hp => ⟨(hdiv p hp).1.one_lt, (hdiv p hp).2.1⟩) hcard
  calc
    ∑ p ∈ Qd, (1:ℚ) / p ≤ (((2 ^ t * d + 1).log2:ℚ) + 2) / (2 ^ (t + 1) * d:ℕ) := hpack
    _ = ((((2 ^ t * d + 1).log2:ℚ) + 2) / d) / 2 ^ (t + 1) := by
      push_cast
      rw [div_div, mul_comm (d:ℚ)]

/-- The reciprocal mass of the seed primes depends on the number of distinct
prime factors of the odd cofactor, without its magnitude appearing in the bound. -/
theorem seedReciprocal {Q : Finset ℕ} {t b : ℕ} (hb : Odd b)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ (2 ^ t * b) + 1) :
    ∑ p ∈ Q, (1:ℚ) / p ≤ ((t:ℚ) + 3) * 3 ^ b.primeFactors.card / 2 ^ (t + 1) := by
  classical
  have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
  have hseed (p : ℕ) (hp : p ∈ Q) :=
    seedOrder hbpos (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2
  have hmaps (p : ℕ) (hp : p ∈ Q) : orderPart t p ∈ b.divisors :=
    Nat.mem_divisors.mpr ⟨(hseed p hp).1, hbpos.ne'⟩
  have hfiber (d : ℕ) (hd : d ∈ b.divisors) :
      ∑ p ∈ Q with orderPart t p = d, (1:ℚ) / p ≤
        ((t:ℚ) + 3) * (2/3:ℚ) ^ Ω d / 2 ^ (t + 1) := by
    have hdpos := Nat.pos_of_mem_divisors hd
    exact (seedClassReciprocal hbpos hQ hdpos).trans
      (div_le_div_of_nonneg_right (logWeight hdpos) (by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => (1:ℚ) / p)]
  calc
    (∑ d ∈ b.divisors, ∑ p ∈ Q with orderPart t p = d, (1:ℚ) / p) ≤
        ∑ d ∈ b.divisors, ((t:ℚ) + 3) * (2/3:ℚ) ^ Ω d / 2 ^ (t + 1) :=
      Finset.sum_le_sum hfiber
    _ = ((t:ℚ) + 3) * (∑ d ∈ b.divisors, (2/3:ℚ) ^ Ω d) / 2 ^ (t + 1) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by
        simpa [show (1:ℚ) / (1 - 2/3) = 3 by norm_num] using
          divisorDecay (x := (2/3:ℚ)) (by norm_num) (by norm_num) b) (by positivity))
      (by positivity)

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem abundance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (1:ℚ) / (p ^ n.factorization p : ℕ)) = 2 := by
  have same (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1 + (1:ℚ) / (p ^ n.factorization p : ℕ)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / (p ^ n.factorization p : ℕ) := by
    have hpos : (0:ℚ) < (p ^ n.factorization p : ℕ) := by
      exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos (n.factorization p)
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hpos.ne', add_comm]
  rw [Finset.prod_congr rfl same, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    prod_eq_two_mul h, prod_primeFactors_pow_self h.2.ne', Nat.cast_mul, Nat.cast_ofNat]
  field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast h.2.ne']

private def gapDenominator (k : ℕ) : ℕ := (8 * (k + 1)) ^ (2 ^ k)

private theorem gapOutsideSum {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (W : Finset ℕ) (Wsub : W ⊆ n.primeFactors)
    (hT : (n.primeFactors \ W).Nonempty) (hcount : W.card ≤ k) :
    (1:ℚ) / (gapDenominator k:ℕ) ≤
      2 * ∑ p ∈ n.primeFactors \ W, (1:ℚ) / (p ^ n.factorization p:ℕ) := by
  obtain ⟨G, hG, hGle, gap⟩ := DyadicSupport.rational_product_gap k 1 (by decide)
  let f := fun p : ℕ => p ^ n.factorization p
  let x := fun p : ℕ => (1:ℚ) / (f p : ℕ)
  let g := fun p : ℕ => 1 + x p
  let T := n.primeFactors \ W
  obtain ⟨p, hp⟩ := hT
  let Q := T.erase p
  have Tsub : T ⊆ n.primeFactors := Finset.sdiff_subset
  have fpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < f p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have xn (p : ℕ) : 0 ≤ x p := by dsimp [x]; positivity
  have bal : (∏ p ∈ T, g p) * (∏ p ∈ W, g p) = 2 :=
    (Finset.prod_sdiff Wsub).trans (abundance h)
  have tprod : 1 < ∏ p ∈ T, g p := by
    have qpos := one_le_prod_one_add Q x (fun p _ => xn p)
    have xp : 0 < x p := by
      dsimp [x]
      exact div_pos (by norm_num) (by exact_mod_cast fpos p (Tsub hp))
    rw [← Finset.mul_prod_erase T g hp]
    change 1 < (1 + x p) * (∏ q ∈ Q, (1 + x q))
    nlinarith [mul_le_mul_of_nonneg_left qpos xp.le]
  have wpos : 1 ≤ ∏ p ∈ W, g p := one_le_prod_one_add W x (fun p _ => xn p)
  have wlt : ∏ p ∈ W, g p < 2 := by
    simpa only [one_mul, bal] using
      mul_lt_mul_of_pos_right tprod (zero_lt_one.trans_le wpos)
  have wg := gap 1 1 W f (by decide) (by decide) hcount (fun p hp => fpos p (Wsub hp))
  simp only [Nat.cast_one, div_one, one_mul] at wg
  have wle : ∏ p ∈ W, g p ≤ 2 - 1 / (G:ℚ) := wg wlt
  have lower : 1 / (G:ℚ) ≤ 2 * ∑ p ∈ T, x p := by
    have hprod := one_sub_sum_mul_prod_le T x (fun p _ => xn p)
    change (1 - _) * (∏ p ∈ T, g p) ≤ 1 at hprod
    have hbalance := mul_le_mul_of_nonneg_right hprod (zero_le_one.trans wpos)
    rw [mul_assoc, bal, one_mul] at hbalance
    linarith only [hbalance, wle]
  have hGle' : G ≤ gapDenominator k := by simpa [gapDenominator] using hGle
  exact (one_div_le_one_div_of_le (by exact_mod_cast hG) (by exact_mod_cast hGle')).trans lower

private theorem reciprocalPrimePower {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (1:ℚ) / (p ^ n.factorization p:ℕ) ≤ 1 / (p:ℚ) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hfactor := hprime.factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  have hle : p ≤ p ^ n.factorization p := by
    simpa using pow_le_pow_right₀ hprime.one_le (show 1 ≤ n.factorization p by omega)
  exact one_div_le_one_div_of_le (by exact_mod_cast hprime.pos) (by exact_mod_cast hle)

/-- For a unitary perfect number with bounded odd support outside the seed, the
size of the dyadic part of the exponent is controlled by the odd cofactor's
number of distinct prime divisors. -/
theorem dyadicOfSupport {n t b k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (hb : Odd b)
    (hcount : (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k) :
    2 ^ t ≤ (8 * (k + 1)) ^ (2 ^ k) * (2 + (t + 3) * 3 ^ b.primeFactors.card) := by
  let G := gapDenominator k
  let a := 2 ^ t * b
  let s := 2 ^ t
  let f := fun p : ℕ => p ^ n.factorization p
  let x := fun p : ℕ => (1:ℚ) / (f p : ℕ)
  let W := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ a + 1)
  let T := n.primeFactors \ W
  let Q := T.erase 2
  have hs : 0 < s := Nat.two_pow_pos _
  have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
  have hap : 0 < a := Nat.mul_pos hs hbpos
  have h2 : 2 ∈ T := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, h.2.ne'⟩, ?_⟩
    · exact dvd_of_one_le_padicValNat (ha.symm ▸ hap)
    · simp [W]
  have lower := gapOutsideSum h W (Finset.filter_subset _ _) ⟨2, h2⟩ hcount
  change (1:ℚ) / (G:ℕ) ≤ 2 * ∑ p ∈ T, x p at lower
  have hqp (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a + 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpf, hnW⟩ := Finset.mem_sdiff.mp hmem
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hne,
      by_contra (fun hd => hnW (Finset.mem_filter.mpr ⟨hpf, hne, hd⟩))⟩
  have qbound := (Finset.sum_le_sum (fun p hp =>
    reciprocalPrimePower (Finset.sdiff_subset (Finset.erase_subset _ _ hp)))).trans
      (seedReciprocal hb hqp)
  change ∑ p ∈ Q, x p ≤ _ at qbound
  have f2 : s ≤ f 2 := by
    have hval : n.factorization 2 = a :=
      (Nat.factorization_def n Nat.prime_two).trans ha
    change s ≤ 2 ^ n.factorization 2
    rw [hval]
    exact (Nat.le_of_dvd hap (dvd_mul_right s b)).trans Nat.lt_two_pow_self.le
  have bin : x 2 ≤ 1 / (s:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hs) (by exact_mod_cast f2)
  rw [← Finset.sum_erase_add T x h2] at lower
  change 1 / (G:ℚ) ≤ 2 * ((∑ p ∈ Q, x p) + x 2) at lower
  have hsq : (0:ℚ) < s := by exact_mod_cast hs
  have hgq : (0:ℚ) < G := by dsimp [G, gapDenominator]; positivity
  have eqDouble : (2:ℚ) ^ (t + 1) = 2 * (s:ℚ) := by
    simp [s, pow_succ, mul_comm]
  rw [eqDouble] at qbound
  have hbnd :
      (1:ℚ) / G ≤ (2 + ((t:ℚ) + 3) * 3 ^ b.primeFactors.card) / (s:ℚ) := by
    have distribute :
        (2 + ((t:ℚ) + 3) * 3 ^ b.primeFactors.card) / (s:ℚ) =
          2 * ((((t:ℚ) + 3) * 3 ^ b.primeFactors.card) / (2 * (s:ℚ)) + 1 / (s:ℚ)) := by
      field_simp [hsq.ne']
      ring
    rw [distribute]
    linarith only [lower, qbound, bin]
  rw [div_le_div_iff₀ hgq hsq, one_mul] at hbnd
  have shift : s ≤ (2 + (t + 3) * 3 ^ b.primeFactors.card) * G := by
    exact_mod_cast hbnd
  rw [Nat.mul_comm] at shift
  exact shift

private theorem sq_le_two_pow {t : ℕ} (ht : 4 ≤ t) : t * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith [show 4 * t ≤ t * t from Nat.mul_le_mul_right t ht]

/-- A bound on the number of distinct odd prime divisors of the exponent and
on the number of odd prime divisors of n outside the seed bounds its dyadic exponent. -/
theorem boundDyadicExponent {n t b k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (hb : Odd b)
    (hcount : (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k)
    (hr : b.primeFactors.card ≤ r) :
    t ≤ max 3 ((8 * (k + 1)) ^ (2 ^ k) * (2 + 4 * 3 ^ r)) := by
  by_cases ht : 4 ≤ t
  · have h1 : 1 ≤ t := by omega
    have hC : 3 ^ b.primeFactors.card ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
    let G := (8 * (k + 1)) ^ (2 ^ k)
    have hdt : 2 + (t + 3) * 3 ^ b.primeFactors.card ≤ (2 + 4 * 3 ^ r) * t := calc
      2 + (t + 3) * 3 ^ b.primeFactors.card ≤ 2 * t + (4 * t) * 3 ^ r :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
          (Nat.mul_le_mul (by omega) hC)
      _ = _ := by ring
    have hsq := (sq_le_two_pow ht).trans ((dyadicOfSupport h ha hb hcount).trans
      (Nat.mul_le_mul_left G hdt))
    rw [← Nat.mul_assoc] at hsq
    exact (Nat.le_of_mul_le_mul_right hsq (by omega)).trans (le_max_right _ _)
  · exact (show t ≤ 3 by omega).trans (le_max_left _ _)

/-- When the number of repeated odd primes is bounded, the outside support
hypothesis only needs a count of the simple primes outside the seed. -/
theorem boundDyadicExponentOfSimple {n t b k m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (hb : Odd b) (S : Finset ℕ)
    (hS : ∀ p, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p ∈ S) (hs : S.card ≤ m)
    (hcount : (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ ¬ p ^ 2 ∣ n ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k)
    (hr : b.primeFactors.card ≤ r) :
    t ≤ max 3 ((8 * (k + m + 1)) ^ (2 ^ (k + m)) * (2 + 4 * 3 ^ r)) := by
  apply boundDyadicExponent (k := k + m) h ha hb _ hr
  let outside := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)
  let simple := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ^ 2 ∣ n ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)
  have hsub : outside ⊆ simple ∪ S := by
    intro p hp
    obtain ⟨hpN, hpTwo, hpSeed⟩ := Finset.mem_filter.mp hp
    by_cases hpSquare : p ^ 2 ∣ n
    · exact Finset.mem_union_right _ (hS p (Nat.prime_of_mem_primeFactors hpN) hpTwo hpSquare)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpN, hpTwo, hpSquare, hpSeed⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le simple S).trans (Nat.add_le_add hcount hs))

private theorem logDecayPast {t T d M : ℕ} (ht : t ≤ T) (hd : 2 ^ (6 * M) < d) :
    ((((2 ^ t * d + 1).log2:ℚ) + 2) / d) / 2 ^ (t + 1) ≤
      ((T:ℚ) + 3) * (3/4:ℚ) ^ Ω d / (M + 1:ℕ) := by
  have hdpos : 0 < d := Nat.zero_lt_of_lt hd
  have hlog : 6 * M ≤ d.log2 := (Nat.le_log2 hdpos.ne').mpr hd.le
  have hΩ : Ω d ≤ d.log2 := (Nat.le_log2 hdpos.ne').mpr (twoPowOmega hdpos.ne')
  have hdecay : (8/9:ℚ) ^ d.log2 ≤ 1 / (M + 1:ℕ) := calc
    _ ≤ (8/9:ℚ) ^ (6 * M) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlog
    _ = ((8/9:ℚ) ^ 6) ^ M := pow_mul _ _ _
    _ ≤ (1/2:ℚ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 1 / (2:ℚ) ^ M := by rw [div_pow, one_pow]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show M + 1 ≤ 2 ^ M from Nat.lt_two_pow_self))
  have hratio : (3/4:ℚ) ^ d.log2 ≤ (3/4:ℚ) ^ Ω d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hΩ
  have hcast : (t:ℚ) + 3 ≤ (T:ℚ) + 3 := by
    exact_mod_cast Nat.add_le_add_right ht 3
  calc
    _ ≤ (((t:ℚ) + 3) * (2/3:ℚ) ^ d.log2) / 2 ^ (t + 1) :=
      div_le_div_of_nonneg_right (logDecay hdpos) (by positivity)
    _ ≤ ((t:ℚ) + 3) * (2/3:ℚ) ^ d.log2 :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    _ = ((t:ℚ) + 3) * ((8/9:ℚ) ^ d.log2 * (3/4:ℚ) ^ d.log2) := by
      rw [← mul_pow]
      norm_num
    _ ≤ ((T:ℚ) + 3) * ((1 / (M + 1:ℕ)) * (3/4:ℚ) ^ Ω d) := mul_le_mul
      hcast (mul_le_mul hdecay hratio (by positivity) (by positivity))
      (by positivity) (by positivity)
    _ = _ := by ring

private theorem tailReciprocal {Q : Finset ℕ} {t T b c M r : ℕ} (hb : 0 < b)
    (ht : t ≤ T) (hr : b.primeFactors.card ≤ r)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ (2 ^ t * b) + 1 ∧ ¬ orderPart t p ∣ c)
    (hs : ∀ d, d ∣ b → ¬ d ∣ c → 2 ^ (6 * M) < d) :
    ∑ p ∈ Q, (1:ℚ) / p ≤ ((T:ℚ) + 3) * 4 ^ r / (M + 1:ℕ) := by
  classical
  let D := b.divisors.filter fun d => ¬ d ∣ c
  have hseed (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ (2 ^ t * b) + 1 :=
    ⟨(hQ p hp).1, (hQ p hp).2.1, (hQ p hp).2.2.1⟩
  have hdmap (p : ℕ) (hp : p ∈ Q) : orderPart t p ∈ D := by
    have horder := seedOrder hb (hseed p hp).1 (hseed p hp).2.1 (hseed p hp).2.2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨horder.1, hb.ne'⟩, (hQ p hp).2.2.2⟩
  have hweights : ∑ d ∈ D, (3/4:ℚ) ^ Ω d ≤ (4:ℚ) ^ r := calc
    _ ≤ ∑ d ∈ b.divisors, (3/4:ℚ) ^ Ω d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (4:ℚ) ^ b.primeFactors.card := by
      simpa [show (1:ℚ) / (1 - 3/4) = 4 by norm_num] using
        divisorDecay (x := (3/4:ℚ)) (by norm_num) (by norm_num) b
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  rw [← Finset.sum_fiberwise_of_maps_to hdmap (fun p => (1:ℚ) / p)]
  calc
    _ ≤ ∑ d ∈ D, ((T:ℚ) + 3) * (3/4:ℚ) ^ Ω d / (M + 1:ℕ) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hbdiv, hnc⟩ := Finset.mem_filter.mp hd
      exact (seedClassReciprocal hb hseed (Nat.pos_of_mem_divisors hbdiv)).trans
        (logDecayPast ht (hs d (Nat.mem_divisors.mp hbdiv).1 hnc))
    _ = ((T:ℚ) + 3) * (∑ d ∈ D, (3/4:ℚ) ^ Ω d) / (M + 1:ℕ) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hweights (by positivity)) (by positivity)

private theorem seedOfDivisor {t c d p : ℕ} (hpc : p ∣ 2 ^ (2 ^ t * d) + 1)
    (hc : Odd c) (hdc : d ∣ c) : p ∣ 2 ^ (2 ^ t * c) + 1 := by
  obtain ⟨q, hq⟩ := hdc
  have hodd : Odd q := hc.of_dvd_nat ⟨d, by simpa [mul_comm] using hq⟩
  have hpow := hodd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ t * d)) 1
  rw [one_pow, ← pow_mul, mul_assoc, ← hq] at hpow
  exact hpc.trans hpow

private theorem smallMissingOrder (k r T C : ℕ) :
    ∃ B : ℕ, ∀ {n t b c : ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → Odd b → b.primeFactors.card ≤ r → t ≤ T →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k →
      c ∣ b → c ≤ C →
      2 ^ t * b ≤ B ∨ ∃ d : ℕ, d ∣ b ∧ ¬ d ∣ c ∧ d ≤ B := by
  let K := k + (2 ^ T * C + 1)
  let G := gapDenominator K
  let R := (T + 3) * 4 ^ r + 1
  let M := 2 * G * R
  let B := 2 ^ (6 * M)
  refine ⟨B, ?_⟩
  intro n t b c h ha hb hr ht hcount hcb hcC
  by_cases haB : 2 ^ t * b ≤ B
  · exact Or.inl haB
  right
  by_contra! hnone
  classical
  let a := 2 ^ t * b
  let outside := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ a + 1)
  let base := (2 ^ (2 ^ t * c) + 1).primeFactors
  let W := n.primeFactors.filter (fun p => p ≠ 2 ∧ (¬ p ∣ 2 ^ a + 1 ∨ orderPart t p ∣ c))
  let Tset := n.primeFactors \ W
  let Q := Tset.erase 2
  let x := fun p : ℕ => (1:ℚ) / (p ^ n.factorization p:ℕ)
  have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
  have hap : 0 < a := Nat.mul_pos (Nat.two_pow_pos _) hbpos
  have Wsub : W ⊆ outside ∪ base := by
    intro p hp
    obtain ⟨hpn, hp2, hw⟩ := Finset.mem_filter.mp hp
    by_cases hps : p ∣ 2 ^ a + 1
    · have horder := seedOrder hbpos (Nat.prime_of_mem_primeFactors hpn) hp2 hps
      have hpart := hw.resolve_left (fun hno => hno hps)
      exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hpn, seedOfDivisor horder.2.2 (hb.of_dvd_nat hcb) hpart,
          by positivity⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpn, hp2, hps⟩)
  have hbase : base.card ≤ 2 ^ t * c + 1 :=
    seedCard (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩)
  have hbaseBound : base.card ≤ 2 ^ T * C + 1 := hbase.trans (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) hcC) 1)
  have hW : W.card ≤ K := (Finset.card_le_card Wsub).trans
    ((Finset.card_union_le outside base).trans (Nat.add_le_add hcount hbaseBound))
  have h2 : 2 ∈ Tset := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, h.2.ne'⟩, ?_⟩
    · exact dvd_of_one_le_padicValNat (ha.symm ▸ hap)
    · simp [W]
  have lower := gapOutsideSum h W (Finset.filter_subset _ _) ⟨2, h2⟩ hW
  change (1:ℚ) / (G:ℕ) ≤ 2 * ∑ p ∈ Tset, x p at lower
  rw [← Finset.sum_erase_add Tset x h2] at lower
  change (1:ℚ) / (G:ℕ) ≤ 2 * ((∑ p ∈ Q, x p) + x 2) at lower
  have hpQ (p : ℕ) (hp : p ∈ Q) :
      p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a + 1 ∧ ¬ orderPart t p ∣ c := by
    obtain ⟨hp2, hm⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpf, hnW⟩ := Finset.mem_sdiff.mp hm
    refine ⟨Nat.prime_of_mem_primeFactors hpf, hp2, ?_, ?_⟩
    · exact by_contra (fun hd => hnW (Finset.mem_filter.mpr ⟨hpf, hp2, Or.inl hd⟩))
    · exact fun hd => hnW (Finset.mem_filter.mpr ⟨hpf, hp2, Or.inr hd⟩)
  have hlarge (d : ℕ) (hdb : d ∣ b) (hnd : ¬ d ∣ c) : B < d := hnone d hdb hnd
  have qbound := (Finset.sum_le_sum (fun p hp =>
    reciprocalPrimePower (Finset.sdiff_subset (Finset.erase_subset _ _ hp)))).trans
      (tailReciprocal hbpos ht hr hpQ hlarge)
  change ∑ p ∈ Q, x p ≤ ((T:ℚ) + 3) * 4 ^ r / (M + 1:ℕ) at qbound
  have hbinary : M + 1 ≤ 2 ^ n.factorization 2 := by
    have hab : B < a := Nat.lt_of_not_ge haB
    have hval : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha
    rw [hval]
    calc
      M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
      _ ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ a := hab.le
      _ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  have bin : x 2 ≤ 1 / (M + 1:ℕ) := one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast hbinary)
  have hg : (0:ℚ) < G := by dsimp [G, gapDenominator]; positivity
  have hm : (0:ℚ) < (M + 1:ℕ) := by positivity
  have clash : (1:ℚ) / (G:ℕ) ≤ (2 * (R:ℚ)) / (M + 1:ℕ) := by
    have equ : (2 * (R:ℚ)) / (M + 1:ℕ) =
        2 * ((((T:ℚ) + 3) * 4 ^ r) / (M + 1:ℕ) + 1 / (M + 1:ℕ)) := by
      rw [← add_div, ← mul_div_assoc]
      push_cast [R]
      ring
    rw [equ]
    linarith only [lower, qbound, bin]
  rw [div_le_div_iff₀ hg hm, one_mul] at clash
  have hbad : M + 1 ≤ (2 * R) * G := by exact_mod_cast clash
  have heq : (2 * R) * G = M := by dsimp [M]; ring
  omega

private theorem distinctLeOmega (b : ℕ) : b.primeFactors.card ≤ Ω b := by
  rw [← Nat.toFinset_factors, cardFactors_apply]
  exact List.toFinset_card_le _

private theorem factorizationLeOmega (b p : ℕ) : b.factorization p ≤ Ω b := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum]
  by_cases hp : p ∈ b.factorization.support
  · exact Finset.single_le_sum (fun q _ => Nat.zero_le (b.factorization q)) hp
  · rw [Finsupp.notMem_support_iff.mp hp]
    exact Nat.zero_le _

private def factorProduct (b : ℕ) (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ b.factorization p

private theorem factorProductDvd {b : ℕ} {S : Finset ℕ} (hb : b ≠ 0)
    (hS : S ⊆ b.primeFactors) : factorProduct b S ∣ b := by
  have hd := Finset.prod_dvd_prod_of_subset S b.primeFactors (fun p => p ^ b.factorization p) hS
  rw [prod_primeFactors_pow_self hb] at hd
  exact hd

private theorem primeOfMissingOrder {b d : ℕ} {S : Finset ℕ} (hb : 0 < b)
    (hdb : d ∣ b) (hmissing : ¬ d ∣ factorProduct b S) :
    ∃ p ∈ d.primeFactors, p ∉ S := by
  by_contra! hsubset
  apply hmissing
  have hd := (Nat.pos_of_dvd_of_pos hdb hb).ne'
  have hval := (Nat.factorization_le_iff_dvd hd hb.ne').mpr hdb
  have hdvd := Finset.prod_dvd_prod_of_dvd (s := d.primeFactors)
    (fun p => p ^ d.factorization p) (fun p => p ^ b.factorization p)
    (fun p _ => pow_dvd_pow p (hval p))
  rw [prod_primeFactors_pow_self hd] at hdvd
  exact hdvd.trans (Finset.prod_dvd_prod_of_subset d.primeFactors S _ hsubset)

private theorem boundedOrHighFromFactors (k r T e l C : ℕ) :
    ∃ B : ℕ, ∀ {n t b : ℕ} {S : Finset ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → Odd b → b.primeFactors.card ≤ r → t ≤ T →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k →
      S ⊆ b.primeFactors → factorProduct b S ≤ C → b.primeFactors.card ≤ S.card + l →
      padicValNat 2 n ≤ B ∨ ∃ p ∈ b.primeFactors, p ≤ B ∧ e < b.factorization p := by
  induction l generalizing C with
  | zero =>
    refine ⟨2 ^ T * C, ?_⟩
    intro n t b S _ ha hb _ ht _ hS hc hremain
    have hb0 : b ≠ 0 := by obtain ⟨j, hj⟩ := hb; omega
    have hfull := Finset.eq_of_subset_of_card_le hS (by simpa using hremain)
    have hbC : b ≤ C := by
      rw [hfull, factorProduct, prod_primeFactors_pow_self hb0] at hc
      exact hc
    exact Or.inl (ha ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) hbC)
  | succ l ih =>
    obtain ⟨D, hstep⟩ := smallMissingOrder k r T C
    obtain ⟨A, hrec⟩ := ih (C * D ^ e)
    refine ⟨max D A, ?_⟩
    intro n t b S h ha hb hr ht hcount hS hc hremain
    have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
    have hcb := factorProductDvd hbpos.ne' hS
    rcases hstep h ha hb hr ht hcount hcb hc with hsmall | ⟨d, hdb, hmissing, hdD⟩
    · exact Or.inl (ha ▸ hsmall.trans (le_max_left _ _))
    · obtain ⟨p, hpd, hpS⟩ := primeOfMissingOrder hbpos hdb hmissing
      have hp := Nat.prime_of_mem_primeFactors hpd
      have hpdvd := Nat.dvd_of_mem_primeFactors hpd
      have hpb : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans hdb, hbpos.ne'⟩
      have hpD := (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdb hbpos) hpdvd).trans hdD
      by_cases hlarge : e < b.factorization p
      · exact Or.inr ⟨p, hpb, hpD.trans (le_max_left _ _), hlarge⟩
      have hcost : p ^ b.factorization p ≤ D ^ e :=
        (Nat.pow_le_pow_left hpD _).trans (Nat.pow_le_pow_right (hp.pos.trans_le hpD)
          (Nat.le_of_not_gt hlarge))
      have hnew : factorProduct b (insert p S) ≤ C * D ^ e := by
        rw [factorProduct, Finset.prod_insert hpS, Nat.mul_comm]
        exact Nat.mul_le_mul hc hcost
      have hnewS : insert p S ⊆ b.primeFactors := Finset.insert_subset_iff.mpr ⟨hpb, hS⟩
      have hnewCount : b.primeFactors.card ≤ (insert p S).card + l := by
        rw [Finset.card_insert_of_notMem hpS]
        omega
      rcases hrec h ha hb hr ht hcount hnewS hnew hnewCount with hA | ⟨q, hqb, hqA, hqexp⟩
      · exact Or.inl (hA.trans (le_max_right _ _))
      · exact Or.inr ⟨q, hqb, hqA.trans (le_max_right _ _), hqexp⟩

/-- With bounded outside support and bounded distinct odd prime count, a large
exponent forces a bounded odd prime whose multiplicity exceeds the threshold. -/
theorem boundedOrSmallHighMultiplicity (k r e : ℕ) :
    ∃ B : ℕ, ∀ {n t b : ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → Odd b → b.primeFactors.card ≤ r →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k →
      padicValNat 2 n ≤ B ∨ ∃ p ∈ b.primeFactors, p ≤ B ∧ e < b.factorization p := by
  let T := max 3 (gapDenominator k * (2 + 4 * 3 ^ r))
  obtain ⟨B, hB⟩ := boundedOrHighFromFactors k r T e r 1
  refine ⟨B, ?_⟩
  intro n t b h ha hb hr hcount
  have ht : t ≤ T := boundDyadicExponent h ha hb hcount hr
  exact hB (S := ∅) h ha hb hr ht hcount (Finset.empty_subset _) (by simp [factorProduct])
    (by simpa using hr)

/-- A prime whose smaller companions have bounded multiplicity is uniformly
bounded, independently of its own multiplicity. -/
theorem boundPrimeWithSmallerMultiplicities (k r e : ℕ) :
    ∃ B : ℕ, ∀ {n t b p : ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → Odd b → b.primeFactors.card ≤ r →
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k →
      p ∈ b.primeFactors →
      (∀ q ∈ b.primeFactors, q < p → b.factorization q ≤ e) → p ≤ B := by
  obtain ⟨B, hB⟩ := boundedOrSmallHighMultiplicity k r e
  refine ⟨B, ?_⟩
  intro n t b p h ha hb hr hcount hp hsmaller
  rcases hB h ha hb hr hcount with hA | ⟨q, hqb, hqB, he⟩
  · have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
    have hp_b := Nat.le_of_dvd hbpos (Nat.dvd_of_mem_primeFactors hp)
    have hb_a : b ≤ padicValNat 2 n := by
      rw [ha]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    exact hp_b.trans (hb_a.trans hA)
  · have hpq : p ≤ q := le_of_not_gt fun hqp => (not_le_of_gt he) (hsmaller q hqb hqp)
    exact hpq.trans hqB

/-- An odd prime-power cofactor has a bounded base for fixed outside support. -/
theorem boundOddPrimePowerBase (k : ℕ) :
    ∃ B : ℕ, ∀ {n t p u : ℕ}, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 → 0 < u →
      padicValNat 2 n = 2 ^ t * p ^ u →
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ∣ 2 ^ (2 ^ t * p ^ u) + 1)).card ≤ k →
      p ≤ B := by
  obtain ⟨B, hB⟩ := boundPrimeWithSmallerMultiplicities k 1 0
  refine ⟨B, ?_⟩
  intro n t p u h hp hp2 hu ha hcount
  have hsingle := Nat.primeFactors_prime_pow hu.ne' hp
  apply hB h ha (hp.odd_of_ne_two hp2).pow _ hcount
  · simp [hsingle]
  · simp [hsingle]
  · simp [hsingle]

/-- A bound on the total multiplicity of odd prime factors of the exponent,
together with bounded odd support outside the seed, bounds the full exponent. -/
theorem boundedWithFewOddFactors (k r : ℕ) :
    ∃ A : ℕ, ∀ {n t b : ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → Odd b → Ω b ≤ r →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k →
      padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := boundedOrSmallHighMultiplicity k r r
  refine ⟨A, ?_⟩
  intro n t b h ha hb hr hcount
  rcases hA h ha hb ((distinctLeOmega b).trans hr) hcount with hsmall | ⟨p, _, _, hp⟩
  · exact hsmall
  · exact ((not_le_of_gt hp) ((factorizationLeOmega b p).trans hr)).elim

private theorem numberBoundWithFewPrimes {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hk : n.primeFactors.card ≤ k) : n ≤ (2 * k * gapDenominator k + 1) ^ k := by
  let G := gapDenominator k
  let D := 2 * k * G + 1
  let f := fun p : ℕ => p ^ n.factorization p
  let W := n.primeFactors.filter (fun p => f p ≤ D)
  let T := n.primeFactors \ W
  have hWsub : W ⊆ n.primeFactors := Finset.filter_subset _ _
  have hTsub : T ⊆ n.primeFactors := Finset.sdiff_subset
  have hD : 0 < D := Nat.succ_pos _
  have hgq : (0:ℚ) < G := by dsimp [G, gapDenominator]; positivity
  have hdq : (0:ℚ) < (D + 1:ℕ) := by positivity
  have hden (p : ℕ) (hp : p ∈ n.primeFactors) : f p ≤ D := by
    by_contra! hbad
    have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hp, fun hpW =>
      (not_le_of_gt hbad) (Finset.mem_filter.mp hpW).2⟩
    have lower := gapOutsideSum h W hWsub ⟨p, hpT⟩ ((Finset.card_le_card hWsub).trans hk)
    change (1:ℚ) / (G:ℕ) ≤ 2 * ∑ q ∈ T, (1:ℚ) / (f q:ℕ) at lower
    have upper : ∑ q ∈ T, (1:ℚ) / (f q:ℕ) ≤ (k:ℚ) / (D + 1:ℕ) := calc
      _ ≤ ∑ _q ∈ T, (1:ℚ) / (D + 1:ℕ) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqn, hqW⟩ := Finset.mem_sdiff.mp hq
        have hlarge : D + 1 ≤ f q :=
          Nat.succ_le_of_lt (lt_of_not_ge (fun hle => hqW (Finset.mem_filter.mpr ⟨hqn, hle⟩)))
        exact one_div_le_one_div_of_le hdq (by exact_mod_cast hlarge)
      _ = (T.card:ℚ) / (D + 1:ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast ((Finset.card_le_card hTsub).trans hk)) hdq.le
    have clash : (1:ℚ) / (G:ℕ) ≤ (2 * (k:ℚ)) / (D + 1:ℕ) := by
      rw [mul_div_assoc]
      exact lower.trans (mul_le_mul_of_nonneg_left upper (by norm_num))
    rw [div_le_div_iff₀ hgq hdq, one_mul] at clash
    have hineq : D + 1 ≤ (2 * k) * G := by exact_mod_cast clash
    dsimp [D] at hineq
    omega
  calc
    n = ∏ p ∈ n.primeFactors, f p := (prod_primeFactors_pow_self h.2.ne').symm
    _ ≤ ∏ _p ∈ n.primeFactors, D := Finset.prod_le_prod' hden
    _ = D ^ n.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hD hk

/-- With the same two support bounds, the unitary perfect numbers themselves
form a bounded family. -/
theorem boundedNumbersWithFewOddFactors (k r : ℕ) :
    ∃ A : ℕ, ∀ {n t b : ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → Odd b → Ω b ≤ r →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k →
      n ≤ A := by
  obtain ⟨A, haBound⟩ := boundedWithFewOddFactors k r
  let K := A + 2
  refine ⟨(2 * K * gapDenominator K + 1) ^ K, ?_⟩
  intro n t b h ha hb hr hcount
  have haB := haBound h ha hb hr hcount
  have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
  have hpos : 0 < padicValNat 2 n := ha.symm ▸ Nat.mul_pos (Nat.two_pow_pos t) hbpos
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat hpos, h.2.ne'⟩
  have hfilter : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors.erase 2 := by
    ext p
    simp [and_comm]
  have hodd := card_odd_primeFactors_le h
  rw [hfilter] at hodd
  have hcard : n.primeFactors.card ≤ K := by
    rw [← Finset.card_erase_add_one h2]
    dsimp [K]
    omega
  exact numberBoundWithFewPrimes h hcard

private theorem powSubOnePos {x m : ℕ} (hx : 1 < x) (hm : 0 < m) : 0 < x ^ m - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ hx hm.ne')

/-- An even Fermat exponent lets LTE control each prime of an odd component. -/
private theorem componentValuationLe {x e r : ℕ} (hx : 1 < x) (he : 0 < e)
    (hr : r.Prime) (hd : r ∣ x ^ e + 1) :
    (x ^ e + 1).factorization r ≤ (x ^ (2 * (r - 1)) - 1).factorization r + e.factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  let m := 2 * (r - 1)
  have hm : 0 < m := by
    dsimp [m]
    have := hr.two_le
    omega
  have hEven : Even m := ⟨r - 1, by simp [m, two_mul]⟩
  have hnot : ¬ r ∣ x := by
    intro h
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_pow h he.ne')).mp hd)
  have hsq : x ^ e + 1 ∣ (x ^ e) ^ 2 - 1 := by
    have heq := Nat.pow_two_sub_pow_two (x ^ e) 1
    simp only [one_pow] at heq
    rw [heq]
    exact dvd_mul_right _ _
  have hDiv : x ^ e + 1 ∣ x ^ (m * e) - 1 := by
    have hdv := hsq.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := x ^ e)
      (show 2 ∣ m from dvd_mul_right 2 (r - 1)))
    simpa only [← pow_mul, Nat.mul_comm e m] using hdv
  have hval := ((Nat.factorization_le_iff_dvd (by positivity)
    (powSubOnePos hx (Nat.mul_pos hm he)).ne').mpr hDiv) r
  have hlte : padicValNat r (x ^ (m * e) - 1) =
      padicValNat r (x ^ m - 1) + padicValNat r e := by
    by_cases hr2 : r = 2
    · subst r
      have hsmall := padicValNat.pow_two_sub_one hx hnot hm.ne' hEven
      have hlarge := padicValNat.pow_two_sub_one hx hnot (Nat.mul_pos hm he).ne'
        (hEven.mul_right e)
      rw [padicValNat.mul hm.ne' he.ne'] at hlarge
      omega
    · have hc := ((hr.coprime_iff_not_dvd).mpr hnot).symm
      have hF := (Nat.ModEq.pow_card_sub_one_eq_one hr hc).pow 2
      have hA : r ∣ x ^ m - 1 := by
        have hF' : x ^ m ≡ 1 [MOD r] := by
          simpa only [m, ← pow_mul, Nat.mul_comm (r - 1) 2, one_pow] using hF
        exact (Nat.modEq_iff_dvd' (Nat.one_le_of_lt (one_lt_pow₀ hx hm.ne'))).mp hF'.symm
      have hX : ¬ r ∣ x ^ m := fun hp => hnot (hr.dvd_of_dvd_pow hp)
      have hL := padicValNat.pow_sub_pow (hr.odd_of_ne_two hr2) (y := 1)
        (one_lt_pow₀ hx hm.ne') hA hX he.ne'
      simpa only [← pow_mul, one_pow] using hL
  change (x ^ e + 1).factorization r ≤ (x ^ m - 1).factorization r + e.factorization r
  simp only [Nat.factorization_def _ hr] at hval ⊢
  rw [hlte] at hval
  exact hval

private theorem twoMulLtTwoPow {m : ℕ} (hm : 3 ≤ m) : 2 * m < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    have hpow := Nat.two_pow_pos m
    omega

/-- If the prime divisors of x^e+1 lie in F, then e is bounded by a
linear function of the sum of the primes of F. -/
private theorem smoothComponentExponent {x e : ℕ} {F : Finset ℕ} (hx : 1 < x) (he : 0 < e)
    (hF : ∀ p ∈ F, p.Prime) (hcover : (x ^ e + 1).primeFactors ⊆ F) :
    e ≤ 2 * (∑ p ∈ F, 2 * (p - 1)) + 4 := by
  let g := fun p : ℕ => x ^ (2 * (p - 1)) - 1
  let P := ∏ p ∈ F, g p
  let E := ∑ p ∈ F, 2 * (p - 1)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp =>
    (powSubOnePos hx (by have := (hF p hp).two_le; omega)).ne')
  have hdiv : x ^ e + 1 ∣ e * P := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (Nat.mul_ne_zero he.ne' hP)).mp
    intro r
    rw [Nat.factorization_mul he.ne' hP, Finsupp.add_apply]
    by_cases hr : r ∈ (x ^ e + 1).primeFactors
    · have hrp := Nat.prime_of_mem_primeFactors hr
      have had := componentValuationLe hx he hrp (Nat.dvd_of_mem_primeFactors hr)
      have hg := Finset.dvd_prod_of_mem g (hcover hr)
      have hgn : g r ≠ 0 := (powSubOnePos hx (by have := hrp.two_le; omega)).ne'
      have hv := ((Nat.factorization_le_iff_dvd hgn hP).mpr hg) r
      change (x ^ (2 * (r - 1)) - 1).factorization r ≤ P.factorization r at hv
      omega
    · have hzero : (x ^ e + 1).factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hr)
      rw [hzero]
      exact Nat.zero_le _
  have hPle : P ≤ x ^ E := by
    dsimp [P, E]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  have heq : x ^ e ≤ e * x ^ E :=
    (Nat.le_succ _).trans ((Nat.le_of_dvd (Nat.mul_pos he (Nat.pos_of_ne_zero hP)) hdiv).trans
      (Nat.mul_le_mul_left e hPle))
  change e ≤ 2 * E + 4
  by_contra! hbig
  let m := e - E
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hmul : m + E = e := by dsimp [m]; omega
  have hel : e < x ^ m := calc
    e ≤ 2 * m := by dsimp [m]; omega
    _ < 2 ^ m := twoMulLtTwoPow hm
    _ ≤ _ := Nat.pow_le_pow_left hx _
  have hgt : e * x ^ E < x ^ e := calc
    _ < x ^ m * x ^ E := Nat.mul_lt_mul_of_pos_right hel (pow_pos (by omega) _)
    _ = _ := by rw [← pow_add, hmul]
  exact (not_lt_of_ge heq) hgt

private def component (n p : ℕ) : ℕ := 1 + p ^ n.factorization p

private theorem componentPos (n p : ℕ) : 0 < component n p := by
  dsimp [component]
  positivity

private def simpleSeed (n a : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p ∣ 2 ^ a + 1 ∧ n.factorization p = 1)

/-- The odd prime divisors left after removing the simple divisors of 2^a+1. -/
def otherOddPrimes (n a : ℕ) : Finset ℕ := n.primeFactors.erase 2 \ simpleSeed n a

private theorem twoMemSupport {n a : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (ha0 : 0 < a) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (ha.symm ▸ ha0), h.2.ne'⟩

private theorem oddPrimeNotDvdTwo {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ 2 :=
  fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)

private theorem componentValuationSum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (r : ℕ) :
    ∑ p ∈ n.primeFactors, (component n p).factorization r = (2 * n).factorization r := by
  rw [← Nat.factorization_prod_apply (fun p _ => (componentPos n p).ne')]
  exact congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul h)

private theorem oddPrimeValuation {r n : ℕ} (hn : n ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2) :
    (2 * n).factorization r = n.factorization r := by
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (oddPrimeNotDvdTwo hr hr2), zero_add]

private theorem simpleSeedNotDvd {n a r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (ha0 : 0 < a)
    (hr : r ∈ simpleSeed n a) (hp : p ∈ n.primeFactors.erase 2) :
    ¬ r ∣ component n p := by
  obtain ⟨hrOdd, hrSeed, hrSimple⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr2, hrN⟩ := Finset.mem_erase.mp hrOdd
  obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
  have hrp := Nat.prime_of_mem_primeFactors hrN
  intro hd
  have hrTwo : r ∣ component n 2 := by
    have hf : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha
    simpa only [component, hf, Nat.add_comm 1] using hrSeed
  have hvTwo := hrp.factorization_pos_of_dvd (componentPos n 2).ne' hrTwo
  have hvP := hrp.factorization_pos_of_dvd (componentPos n p).ne' hd
  have hpair : ({2,p}:Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨twoMemSupport h ha ha0, Finset.singleton_subset_iff.mpr hpN⟩
  have hsum := (Finset.sum_le_sum_of_subset (f := fun q => (component n q).factorization r)
    hpair).trans_eq (componentValuationSum h r)
  rw [Finset.sum_insert (by simpa using Ne.symm hp2), Finset.sum_singleton,
    oddPrimeValuation h.2.ne' hrp hr2, hrSimple] at hsum
  omega

private theorem componentSupport {n a p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (ha0 : 0 < a) (hp : p ∈ n.primeFactors.erase 2) :
    (component n p).primeFactors ⊆ insert 2 (otherOddPrimes n a) := by
  intro r hr
  by_cases hr2 : r = 2
  · simp [hr2]
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hd := Finset.dvd_prod_of_mem (component n) (Finset.mem_erase.mp hp).2
  change component n p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hd
  rw [prod_eq_two_mul h] at hd
  have hrn : r ∣ n := (hrp.dvd_mul.mp (hrd.trans hd)).resolve_left (oddPrimeNotDvdTwo hrp hr2)
  have hrMem := Nat.mem_primeFactors.mpr ⟨hrp, hrn, h.2.ne'⟩
  exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨hr2, hrMem⟩, fun hs => simpleSeedNotDvd h ha ha0 hs hp hrd⟩)

private theorem simpleComponent {n t b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (ht : 0 < t) (hb : 0 < b)
    (hp : p ∈ simpleSeed n (2 ^ t * b)) :
    (component n p).factorization 2 = 1 ∧
      1 ≤ ∑ r ∈ otherOddPrimes n (2 ^ t * b), (component n p).factorization r := by
  obtain ⟨hpOdd, hpDvd, hpOne⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hpOdd
  have hpPrime := Nat.prime_of_mem_primeFactors hpN
  have hpOrder := (seedOrder hb hpPrime hp2 hpDvd).2.1
  have hp4 : 4 ∣ p - 1 :=
    (pow_dvd_pow 2 (show 2 ≤ t + 1 by omega)).trans
      ((dvd_mul_right _ _).trans hpOrder)
  obtain ⟨z, hz⟩ := hp4
  have hpge := hpPrime.two_le
  have hcomponent : component n p = 2 * (2 * z + 1) := by
    rw [component, hpOne, pow_one]
    omega
  have hOdd : Odd (2 * z + 1) := ⟨z, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hcomponent, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat,
      add_zero]
  · obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show 2 * z + 1 ≠ 1 by omega)
    have hr2 : r ≠ 2 := fun he => hOdd.not_two_dvd_nat (he ▸ hrd)
    have hd : r ∣ component n p := by
      rw [hcomponent]
      exact hrd.trans (dvd_mul_left _ _)
    have hmem := Nat.mem_primeFactors.mpr ⟨hr, hd, (componentPos n p).ne'⟩
    have hOther := componentSupport h ha (Nat.mul_pos (Nat.two_pow_pos _) hb) hpOdd hmem
    have hT := (Finset.mem_insert.mp hOther).resolve_left hr2
    exact (hr.factorization_pos_of_dvd (componentPos n p).ne' hd).trans_le
      (Finset.single_le_sum (fun q _ => Nat.zero_le ((component n p).factorization q)) hT)

private theorem sumTwoValuationsFromOddComponents {n a : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (ha0 : 0 < a) :
    ∑ p ∈ n.primeFactors.erase 2, (component n p).factorization 2 = a + 1 := by
  have h2 := twoMemSupport h ha ha0
  have hs := componentValuationSum h 2
  have hf : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha
  have h2val : (component n 2).factorization 2 = 0 := by
    have hdp : 2 ∣ 2 ^ a := dvd_pow_self _ ha0.ne'
    apply Nat.factorization_eq_zero_of_not_dvd
    simp only [component, hf, Nat.add_comm 1]
    intro hd
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hdp).mp hd)
  rw [← Finset.sum_erase_add _ _ h2, h2val, add_zero,
    Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, hf] at hs
  exact hs.trans (Nat.add_comm _ _)

private theorem twoValuationBound {m j : ℕ} (hm : 0 < m) (hj : m ≤ 2 ^ j) :
    m.factorization 2 ≤ j := by
  have hd : 2 ^ m.factorization 2 ∣ m :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp ((Nat.le_of_dvd hm hd).trans hj)

private theorem oddComponentTwoValuation {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    (component n p).factorization 2 ≤ 2 * p + n.factorization p := by
  obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
  have hp' := Nat.prime_of_mem_primeFactors hpN
  have he := hp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpN).2.2
    (Nat.dvd_of_mem_primeFactors hpN)
  have hd : 2 ∣ p ^ n.factorization p + 1 :=
    even_iff_two_dvd.mp (hp'.odd_of_ne_two hp2).pow.add_one
  have hle := componentValuationLe hp'.one_lt he Nat.prime_two hd
  have hbase : (p ^ 2 - 1).factorization 2 ≤ 2 * p := by
    apply twoValuationBound (powSubOnePos hp'.one_lt (by decide))
    calc
      _ ≤ p ^ 2 := Nat.sub_le _ _
      _ ≤ (2 ^ p) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * p) := by rw [← pow_mul, Nat.mul_comm]
  have heVal := twoValuationBound he Nat.lt_two_pow_self.le
  simpa only [component, Nat.add_comm 1] using hle.trans (Nat.add_le_add hbase heVal)

private theorem simpleSeedCountLe {n t b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (ht : 0 < t) (hb : 0 < b) :
    (simpleSeed n (2 ^ t * b)).card ≤ ∑ r ∈ otherOddPrimes n (2 ^ t * b), n.factorization r := by
  let U := n.primeFactors.erase 2
  let S := simpleSeed n (2 ^ t * b)
  let T := otherOddPrimes n (2 ^ t * b)
  change S.card ≤ ∑ r ∈ T, n.factorization r
  have hSsub : S ⊆ U := Finset.filter_subset _ _
  have hTsub : T ⊆ U := Finset.sdiff_subset
  have hUsub : U ⊆ n.primeFactors := Finset.erase_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (hUsub (hTsub hp))
  calc
    S.card = ∑ _p ∈ S, (1:ℕ) := by simp
    _ ≤ ∑ p ∈ S, ∑ r ∈ T, (component n p).factorization r :=
      Finset.sum_le_sum (fun p hp => (simpleComponent h ha ht hb hp).2)
    _ = ∑ r ∈ T, ∑ p ∈ S, (component n p).factorization r := Finset.sum_comm
    _ ≤ ∑ r ∈ T, n.factorization r := by
      apply Finset.sum_le_sum
      intro r hr
      have hne := (Finset.mem_erase.mp (hTsub hr)).1
      exact ((Finset.sum_le_sum_of_subset (hSsub.trans hUsub)).trans_eq
        (componentValuationSum h r)).trans_eq (oddPrimeValuation h.2.ne' (hPrime r hr) hne)

/-- An even binary exponent leaves a bound controlled by the remaining odd
prime bases. Simple prime divisors of the binary seed are counted by the
valuations of the other primes. -/
theorem exponentLeByOtherOddPrimes {n t b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (ht : 0 < t) (hb : 0 < b) :
    let T := otherOddPrimes n (2 ^ t * b)
    let M := 2 * (∑ p ∈ insert 2 T, 2 * (p - 1)) + 4
    padicValNat 2 n + 1 ≤ 2 * (M * T.card + ∑ p ∈ T, p) := by
  let a := 2 ^ t * b
  let U := n.primeFactors.erase 2
  let S := simpleSeed n a
  let T := otherOddPrimes n a
  let M := 2 * (∑ p ∈ insert 2 T, 2 * (p - 1)) + 4
  change padicValNat 2 n + 1 ≤ 2 * (M * T.card + ∑ p ∈ T, p)
  have ha0 : 0 < a := Nat.mul_pos (Nat.two_pow_pos _) hb
  have hSsub : S ⊆ U := Finset.filter_subset _ _
  have hTsub : T ⊆ U := Finset.sdiff_subset
  have hUsub : U ⊆ n.primeFactors := Finset.erase_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (hUsub (hTsub hp))
  have hP (p : ℕ) (hp : p ∈ insert 2 T) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · exact Nat.prime_two
    · exact hPrime p hmem
  have hExp (p : ℕ) (hp : p ∈ T) : n.factorization p ≤ M := by
    have hpN := hUsub (hTsub hp)
    have hpos := (hPrime p hp).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hpN)
    apply smoothComponentExponent (hPrime p hp).one_lt hpos hP
    simpa only [component, Nat.add_comm 1] using componentSupport h ha ha0 (hTsub hp)
  have hCharge : S.card ≤ ∑ r ∈ T, n.factorization r := simpleSeedCountLe h ha ht hb
  have hSimpleCount : S.card ≤ M * T.card := hCharge.trans (calc
    _ ≤ ∑ _r ∈ T, M := Finset.sum_le_sum hExp
    _ = _ := by simp [Nat.mul_comm])
  have hSimpleTwo : ∑ p ∈ S, (component n p).factorization 2 = S.card := by
    calc
      _ = ∑ _p ∈ S, (1:ℕ) := Finset.sum_congr rfl (fun p hp => (simpleComponent h ha ht hb hp).1)
      _ = _ := by simp
  have hOtherTwo : ∑ p ∈ T, (component n p).factorization 2 ≤
      2 * (∑ p ∈ T, p) + M * T.card := calc
    _ ≤ ∑ p ∈ T, (2 * p + M) := Finset.sum_le_sum (fun p hp =>
      (oddComponentTwoValuation (hTsub hp)).trans (Nat.add_le_add_left (hExp p hp) _))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Nat.mul_comm]
  have hBalance := sumTwoValuationsFromOddComponents h ha ha0
  change ∑ p ∈ U, (component n p).factorization 2 = a + 1 at hBalance
  rw [← Finset.sum_sdiff hSsub] at hBalance
  change (∑ p ∈ T, (component n p).factorization 2) +
    (∑ p ∈ S, (component n p).factorization 2) = a + 1 at hBalance
  rw [hSimpleTwo] at hBalance
  change padicValNat 2 n = a at ha
  omega

/-- An explicit bound using the number and maximum of the remaining odd
prime bases. -/
theorem exponentLeByOtherPrimeBounds {n t b K L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (ht : 0 < t) (hb : 0 < b)
    (hK : (otherOddPrimes n (2 ^ t * b)).card ≤ K)
    (hL : ∀ p ∈ otherOddPrimes n (2 ^ t * b), p ≤ L) :
    padicValNat 2 n + 1 ≤ 2 * ((4 * (K * L) + 8) * K + K * L) := by
  let T := otherOddPrimes n (2 ^ t * b)
  let M := 2 * (∑ p ∈ insert 2 T, 2 * (p - 1)) + 4
  have hmain := exponentLeByOtherOddPrimes h ha ht hb
  change padicValNat 2 n + 1 ≤ 2 * (M * T.card + ∑ p ∈ T, p) at hmain
  have hTwo : 2 ∉ T := fun hp => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).1 rfl
  have hsum : (∑ p ∈ T, p) ≤ K * L := calc
    _ ≤ ∑ _p ∈ T, L := Finset.sum_le_sum hL
    _ = T.card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hK
  have hS : (∑ p ∈ T, 2 * (p - 1)) ≤ 2 * (K * L) := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ((Finset.sum_le_sum (fun p _ => Nat.sub_le p 1)).trans hsum)
  have hM : M ≤ 4 * (K * L) + 8 := by
    dsimp only [M]
    rw [Finset.sum_insert hTwo]
    omega
  exact hmain.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hM hK) hsum))

/-- The multiplicity of an odd prime-power cofactor is bounded once the
remaining odd prime bases have uniform count and size bounds. -/
theorem primePowerMultiplicityLeByOtherPrimes {n t p u K L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (ha : padicValNat 2 n = 2 ^ t * p ^ u) (ht : 0 < t)
    (hK : (otherOddPrimes n (2 ^ t * p ^ u)).card ≤ K)
    (hL : ∀ q ∈ otherOddPrimes n (2 ^ t * p ^ u), q ≤ L) :
    u ≤ (2 * ((4 * (K * L) + 8) * K + K * L)).log2 := by
  have hExp := exponentLeByOtherPrimeBounds h ha ht (pow_pos hp.pos u) hK hL
  have hNonzero : 2 * ((4 * (K * L) + 8) * K + K * L) ≠ 0 := by omega
  apply (Nat.le_log2 hNonzero).mpr
  calc
    2 ^ u ≤ p ^ u := Nat.pow_le_pow_left hp.two_le _
    _ ≤ 2 ^ t * p ^ u := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    _ ≤ _ := ha ▸ (Nat.le_succ _).trans hExp

private theorem twoValuationOfDvdSubOne {x : ℕ}
    (hx : 0 < x) (h4 : 4 ∣ x - 1) : (1 + x).factorization 2 = 1 := by
  obtain ⟨z, hz⟩ := h4
  have hcomponent : 1 + x = 2 * (2 * z + 1) := by omega
  have hOdd : Odd (2 * z + 1) := ⟨z, rfl⟩
  rw [hcomponent, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat,
    add_zero]

/-- The odd component contributes one factor of two when its base is
one modulo four or its exponent is even. -/
theorem twoValuationOfOddPower {p e : ℕ} (hp : Odd p) (he : p % 4 = 1 ∨ Even e) :
    (1 + p ^ e).factorization 2 = 1 := by
  refine twoValuationOfDvdSubOne (pow_pos hp.pos _) ?_
  rcases he with hmod | heven
  · have h4 : 4 ∣ p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact h4.trans (Nat.sub_one_dvd_pow_sub_one p e)
  · obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp heven
    rw [hk, pow_mul]
    exact ((by decide : 4 ∣ 8).trans (Nat.eight_dvd_sq_sub_one_of_odd hp)).trans
      (Nat.sub_one_dvd_pow_sub_one (p ^ 2) k)

private theorem seedComponentTwoValuation {n t b p : ℕ}
    (ht : 0 < t) (hb : 0 < b) (hp : p ∈ n.primeFactors.erase 2)
    (hseed : p ∣ 2 ^ (2 ^ t * b) + 1) : (component n p).factorization 2 = 1 := by
  obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
  have hpPrime := Nat.prime_of_mem_primeFactors hpN
  have hpOrder := (seedOrder hb hpPrime hp2 hseed).2.1
  have hp4 : 4 ∣ p - 1 :=
    (pow_dvd_pow 2 (show 2 ≤ t + 1 by omega)).trans ((dvd_mul_right _ _).trans hpOrder)
  exact twoValuationOfDvdSubOne (pow_pos hpPrime.pos _) (hp4.trans (Nat.sub_one_dvd_pow_sub_one _ _))

private def smallComponentMultiple (n : ℕ) (P : Finset ℕ) (p : ℕ) : ℕ :=
  n.factorization p * ∏ r ∈ insert 2 P, (p ^ (2 * (r - 1)) - 1)

/-- The product of the parts of the Q-prime powers of n left after
removing the corresponding prime powers supplied by the binary seed. -/
def remainingPrimePowerProduct (n a : ℕ) (Q : Finset ℕ) : ℕ :=
  ∏ q ∈ Q, q ^ (n.factorization q - (2 ^ a + 1).factorization q)

private theorem remainingPrimePowerProductPos {n a : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ n.primeFactors) : 0 < remainingPrimePowerProduct n a Q :=
  Finset.prod_pos (fun _q hq => pow_pos (Nat.prime_of_mem_primeFactors (hQ hq)).pos _)

theorem remainingPrimePowerProductFactorization {n a : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ n.primeFactors) (r : ℕ) :
    (remainingPrimePowerProduct n a Q).factorization r =
      if r ∈ Q then n.factorization r - (2 ^ a + 1).factorization r else 0 := by
  rw [remainingPrimePowerProduct, Nat.factorization_prod (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hQ hq)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors (hQ hq)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' Q r _

/-- Dividing the selected prime powers by their greatest common divisor
with the seed computes the remaining product. -/
theorem remainingPrimePowerProductEqDivGcd {n a : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ n.primeFactors) :
    let U := ∏ q ∈ Q, q ^ n.factorization q
    remainingPrimePowerProduct n a Q = U / Nat.gcd U (2 ^ a + 1) := by
  let U := ∏ q ∈ Q, q ^ n.factorization q
  let Y := 2 ^ a + 1
  change remainingPrimePowerProduct n a Q = U / Nat.gcd U Y
  have hU : U ≠ 0 := ppart_ne_zero hQ
  have hY : Y ≠ 0 := by dsimp only [Y]; positivity
  have hd : Nat.gcd U Y ∣ U := Nat.gcd_dvd_left _ _
  have hDiv : U / Nat.gcd U Y ≠ 0 := by
    intro hz
    have hmul := Nat.div_mul_cancel hd
    rw [hz, zero_mul] at hmul
    exact hU hmul.symm
  apply Nat.eq_of_factorization_eq (remainingPrimePowerProductPos hQ).ne' hDiv
  intro r
  rw [remainingPrimePowerProductFactorization hQ, Nat.factorization_div hd, Finsupp.tsub_apply,
    Nat.factorization_gcd hU hY, Finsupp.inf_apply]
  have hVal : U.factorization r = if r ∈ Q then n.factorization r else 0 := factorization_ppart hQ r
  rw [hVal]
  change (if r ∈ Q then n.factorization r - Y.factorization r else 0) =
    (if r ∈ Q then n.factorization r else 0) - min (if r ∈ Q then n.factorization r else 0) (Y.factorization r)
  split_ifs <;> omega

theorem primePowerProductDvdSeedMulRemaining {n a : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ n.primeFactors) :
    (∏ q ∈ Q, q ^ n.factorization q) ∣ (2 ^ a + 1) * remainingPrimePowerProduct n a Q := by
  have hY : 2 ^ a + 1 ≠ 0 := by positivity
  have hD := (remainingPrimePowerProductPos (a := a) hQ).ne'
  apply (Nat.factorization_le_iff_dvd (ppart_ne_zero hQ) (Nat.mul_ne_zero hY hD)).mp
  intro r
  rw [factorization_ppart hQ, Nat.factorization_mul hY hD, Finsupp.add_apply,
    remainingPrimePowerProductFactorization hQ]
  split_ifs <;> omega

private theorem remainingPrimePowerProductPowDvdSeedPower {n a d k : ℕ} {Q : Finset ℕ}
    (hQ : Q ⊆ n.primeFactors)
    (hShare : ∀ q ∈ Q, d * n.factorization q ≤ (d + k) * (2 ^ a + 1).factorization q) :
    (remainingPrimePowerProduct n a Q) ^ d ∣ (2 ^ a + 1) ^ k := by
  have hRemainder := pow_ne_zero d (remainingPrimePowerProductPos (a := a) hQ).ne'
  apply (Nat.factorization_le_iff_dvd hRemainder (by positivity)).mp
  intro r
  rw [Nat.factorization_pow _ d, Finsupp.smul_apply, remainingPrimePowerProductFactorization hQ,
    Nat.factorization_pow _ k, Finsupp.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_id]
  split_ifs with hr
  · have hle := hShare r hr
    rw [Nat.add_mul] at hle
    rw [Nat.mul_sub_left_distrib]
    omega
  · simp

private theorem smallOddComponentProductDvd {n a : ℕ} {Q : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n = a) (ha0 : 0 < a)
    (hQ : Q ⊆ otherOddPrimes n a) :
    let P := otherOddPrimes n a \ Q
    (∏ p ∈ P, component n p) ∣
      remainingPrimePowerProduct n a Q * ∏ p ∈ P, smallComponentMultiple n P p := by
  let T := otherOddPrimes n a
  let P := T \ Q
  let F := insert 2 P
  let G := ∏ p ∈ P, component n p
  let H := ∏ p ∈ P, smallComponentMultiple n P p
  let Y := 2 ^ a + 1
  let D := remainingPrimePowerProduct n a Q
  change G ∣ D * H
  have hTsub : T ⊆ n.primeFactors.erase 2 := Finset.sdiff_subset
  have hQsub : Q ⊆ n.primeFactors := hQ.trans (hTsub.trans (Finset.erase_subset _ _))
  have hPsub : P ⊆ n.primeFactors.erase 2 := Finset.sdiff_subset.trans hTsub
  have hNsub : P ⊆ n.primeFactors := hPsub.trans (Finset.erase_subset _ _)
  have hPrime (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors (hNsub hp)
  have hFPrime (r : ℕ) (hr : r ∈ F) : r.Prime :=
    (Finset.mem_insert.mp hr).elim (fun he => he.symm ▸ Nat.prime_two) (hPrime r)
  have hVal (p : ℕ) (hp : p ∈ P) : 0 < n.factorization p :=
    (hPrime p hp).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (hNsub hp))
  have hPowPos (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ F) :
      0 < p ^ (2 * (r - 1)) - 1 :=
    powSubOnePos (hPrime p hp).one_lt (by have := (hFPrime r hr).two_le; omega)
  have hProdNZ (p : ℕ) (hp : p ∈ P) : (∏ r ∈ F, (p ^ (2 * (r - 1)) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => (hPowPos p hp r hr).ne')
  have hMultipleNZ (p : ℕ) (hp : p ∈ P) : smallComponentMultiple n P p ≠ 0 :=
    Nat.mul_ne_zero (hVal p hp).ne' (hProdNZ p hp)
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => (componentPos n p).ne')
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr hMultipleNZ
  have hD : D ≠ 0 := (remainingPrimePowerProductPos hQsub).ne'
  apply (Nat.factorization_le_iff_dvd hG (Nat.mul_ne_zero hD hH)).mp
  intro r
  rw [Nat.factorization_mul hD hH, Finsupp.add_apply]
  change (∏ p ∈ P, component n p).factorization r ≤
    (remainingPrimePowerProduct n a Q).factorization r +
      (∏ p ∈ P, smallComponentMultiple n P p).factorization r
  rw [remainingPrimePowerProductFactorization hQsub, Nat.factorization_prod_apply
    (fun p _ => (componentPos n p).ne'), Nat.factorization_prod_apply hMultipleNZ]
  by_cases hrF : r ∈ F
  · apply (Finset.sum_le_sum ?_).trans (Nat.le_add_left _ _)
    intro p hp
    by_cases hd : r ∣ component n p
    · have hle := componentValuationLe (hPrime p hp).one_lt (hVal p hp) (hFPrime r hrF)
        (by simpa only [component, Nat.add_comm 1] using hd)
      have hProdDvd := Finset.dvd_prod_of_mem (fun q => p ^ (2 * (q - 1)) - 1) hrF
      have hbase := Nat.factorization_le_factorization_of_dvd_right
        hProdDvd (hPowPos p hp r hrF).ne' (hProdNZ p hp) (a := r)
      rw [smallComponentMultiple, Nat.factorization_mul (hVal p hp).ne' (hProdNZ p hp),
        Finsupp.add_apply]
      rw [Nat.add_comm (p ^ n.factorization p) 1] at hle
      change (component n p).factorization r ≤ _ at hle
      exact hle.trans (by omega)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  by_cases hrQ : r ∈ Q
  · obtain ⟨hr2, hrN⟩ := Finset.mem_erase.mp (hTsub (hQ hrQ))
    have hrPrime := Nat.prime_of_mem_primeFactors hrN
    have h2component : component n 2 = Y := by
      rw [component, Nat.factorization_def n Nat.prime_two, ha, Nat.add_comm 1]
    have hTwo := twoMemSupport h ha ha0
    have hNotTwo : 2 ∉ P := fun hp => (Finset.mem_erase.mp (hPsub hp)).1 rfl
    have hFsub : F ⊆ n.primeFactors := Finset.insert_subset_iff.mpr ⟨hTwo, hNsub⟩
    have hSum := (Finset.sum_le_sum_of_subset
      (f := fun p => (component n p).factorization r) hFsub).trans_eq (componentValuationSum h r)
    rw [show F = insert 2 P from rfl, Finset.sum_insert hNotTwo, h2component,
      oddPrimeValuation h.2.ne' hrPrime hr2] at hSum
    rw [if_pos hrQ]
    change (∑ p ∈ P, (component n p).factorization r) ≤ n.factorization r - Y.factorization r + _
    omega
  · have hNone : ∀ p ∈ P, (component n p).factorization r = 0 := by
      intro p hp
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      intro hr
      have hsup := componentSupport h ha ha0 (hPsub hp) hr
      rcases Finset.mem_insert.mp hsup with rfl | hrT
      · exact hrF (Finset.mem_insert_self _ _)
      · exact hrF (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hrT, hrQ⟩))
    rw [Finset.sum_eq_zero hNone]
    exact Nat.zero_le _

open Filter
open scoped Topology

private theorem exponentialOutgrowsPolynomial {x y : ℕ} (hx : 0 < x) (hxy : x < y) (C d : ℕ) :
    ∃ B : ℕ, ∀ m : ℕ, y ^ m ≤ C * (m + 1) ^ d * x ^ m → m ≤ B := by
  let r := (x:ℝ) / (y:ℝ)
  have hxR : (0:ℝ) < x := by exact_mod_cast hx
  have hyR : (0:ℝ) < y := by exact_mod_cast hx.trans hxy
  have hxyR : (x:ℝ) < y := by exact_mod_cast hxy
  have hrPos : 0 < r := div_pos hxR hyR
  have hr : |r| < 1 := (abs_of_pos hrPos).symm ▸ (div_lt_one hyR).mpr hxyR
  have hlim0 : Tendsto (fun m : ℕ => (m:ℝ) ^ d * r ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one d hr
  have hshift := hlim0.comp (tendsto_add_atTop_nat 1)
  have hscale := (tendsto_const_nhds (x := (C:ℝ) / r)).mul hshift
  have hlim : Tendsto (fun m : ℕ => (C:ℝ) * ((m:ℝ) + 1) ^ d * r ^ m)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.congr (fun m => by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hrPos.ne'])
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show (0:ℝ) < 1 by norm_num))
  refine ⟨B, fun m hm => ?_⟩
  by_contra! hbig
  have hR : (y:ℝ) ^ m ≤ (C:ℝ) * ((m:ℝ) + 1) ^ d * (x:ℝ) ^ m := by exact_mod_cast hm
  have hR' : (1:ℝ) ≤ (C:ℝ) * ((m:ℝ) + 1) ^ d * r ^ m := by
    dsimp only [r]
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hyR _), one_mul]
    exact hR
  exact (not_lt_of_ge hR') (hB m hbig.le)

private theorem existsPowerComparison {X Y : ℕ} (hX : 0 < X) (hXY : X < Y) :
    ∃ s : ℕ, 1 < s ∧ X ^ s < Y ^ (s - 1) := by
  obtain ⟨W, hW⟩ := exponentialOutgrowsPolynomial hX hXY Y 0
  let s := W + 2
  refine ⟨s, by dsimp [s]; omega, ?_⟩
  by_contra! hfail
  have hY : Y ^ s ≤ Y * (s + 1) ^ 0 * X ^ s := calc
    _ = Y ^ (s - 1) * Y := by rw [← pow_succ, Nat.sub_add_cancel (by dsimp [s]; omega)]
    _ ≤ X ^ s * Y := Nat.mul_le_mul_right _ hfail
    _ = _ := by simp [Nat.mul_comm]
  have := hW s hY
  dsimp [s] at this
  omega

private theorem twoPowerDvdComponentMultiple {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    2 ^ (component n p).factorization 2 ∣ n.factorization p * (p ^ 2 - 1) := by
  obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
  have hpPrime := Nat.prime_of_mem_primeFactors hpN
  have hExp := hpPrime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpN).2.2
    (Nat.dvd_of_mem_primeFactors hpN)
  have hPos := powSubOnePos hpPrime.one_lt (show 0 < 2 by decide)
  have hd : 2 ∣ p ^ n.factorization p + 1 :=
    even_iff_two_dvd.mp (hpPrime.odd_of_ne_two hp2).pow.add_one
  have hv := componentValuationLe hpPrime.one_lt hExp Nat.prime_two hd
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hExp.ne' hPos.ne')).mpr
  rw [Nat.factorization_mul hExp.ne' hPos.ne', Finsupp.add_apply, Nat.add_comm]
  simpa only [component, Nat.add_comm 1] using hv

/-- The total of the positive parts of the excess binary valuations of
the selected odd prime-power components over J times their exponents. -/
def twoValuationExcess (n J : ℕ) (Q : Finset ℕ) : ℕ :=
  ∑ q ∈ Q, ((component n q).factorization 2 - J * n.factorization q)

private theorem twoValuationExcessMonotone (n J : ℕ) {Q₁ Q₂ : Finset ℕ} (h : Q₁ ⊆ Q₂) :
    twoValuationExcess n J Q₁ ≤ twoValuationExcess n J Q₂ :=
  Finset.sum_le_sum_of_subset h

private theorem twoValuationExcessEqZero {n J : ℕ} {Q : Finset ℕ}
    (h : ∀ q ∈ Q, (component n q).factorization 2 ≤ J * n.factorization q) :
    twoValuationExcess n J Q = 0 :=
  Finset.sum_eq_zero (fun q hq => Nat.sub_eq_zero_of_le (h q hq))

private theorem exponentBoundWithLargePrimePowerGrowth (d X s R D K L J H H₂ : ℕ)
    (hd : 0 < d) (hX : 0 < X) (hs : 1 < s) (hbase : X ^ s < (R ^ d) ^ (s - 1)) :
    ∃ A : ℕ, ∀ {n t b : ℕ} {Q : Finset ℕ}, Erdos1052.IsUnitaryPerfect n →
      padicValNat 2 n = 2 ^ t * b → 0 < t → 0 < b →
      Q ⊆ otherOddPrimes n (2 ^ t * b) →
      (∀ q ∈ Q, 2 ^ ((d + (X.log2 + 1)) * (2 * s) * (J + 1)) ≤ q) →
      2 * s * twoValuationExcess n J Q ≤ 2 ^ t * b + 1 + H₂ →
      (remainingPrimePowerProduct n (2 ^ t * b) Q) ^ d ≤ H * X ^ (2 ^ t * b + 1) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      ((otherOddPrimes n (2 ^ t * b)) \ Q).card ≤ K →
      (∀ p ∈ (otherOddPrimes n (2 ^ t * b)) \ Q, p ≤ L) →
      padicValNat 2 n ≤ A := by
  let B := L + 2
  let G := B ^ (2 * B * (K + 1))
  let z := X.log2 + 1
  let c := d + z
  let v := s - 1
  let C₁ := H * (R ^ (D * K) * G ^ K) ^ d
  let C₂ := (B ^ 2) ^ K
  let Htotal := H + H₂
  let C := C₁ ^ v * C₂ ^ (z * s) * X ^ Htotal
  have hv : 0 < v := Nat.sub_pos_of_lt hs
  have hXTwo : X ≤ 2 ^ z := ((Nat.log2_lt hX.ne').mp (Nat.lt_succ_self _)).le
  have hc : 0 < c := Nat.add_pos_left hd _
  have hR : 0 < R := by
    have hp : 0 < (R ^ d) ^ v := (pow_pos hX _).trans hbase
    by_contra! h
    have hz : R = 0 := by omega
    rw [hz, zero_pow hd.ne', zero_pow hv.ne'] at hp
    omega
  obtain ⟨W, hGrowth⟩ :=
    exponentialOutgrowsPolynomial (pow_pos hX s) hbase C (K * d * v + K * (z * s))
  refine ⟨(C₂ * (W + 1) ^ K) ^ s * 2 ^ (s * W + Htotal), ?_⟩
  intro n t b Q h ha ht hb hQ hlarge hExtra hRemaining hLow hK hsmall
  let a := 2 ^ t * b
  let U := n.primeFactors.erase 2
  let S := simpleSeed n a
  let T := otherOddPrimes n a
  let P := T \ Q
  let F := insert 2 P
  let M := ∑ p ∈ P, n.factorization p
  let N := ∑ q ∈ Q, n.factorization q
  let V := ∑ p ∈ P, (component n p).factorization 2
  let VQ := ∑ q ∈ Q, (component n q).factorization 2
  let E := twoValuationExcess n J Q
  let qBudget := (J + 1) * N + E
  have ha0 : 0 < a := Nat.mul_pos (Nat.two_pow_pos _) hb
  have hB : 0 < B := by dsimp [B]; omega
  have hSsub : S ⊆ U := Finset.filter_subset _ _
  have hTsub : T ⊆ U := Finset.sdiff_subset
  have hPsub : P ⊆ U := Finset.sdiff_subset.trans hTsub
  have hNsub : P ⊆ n.primeFactors := hPsub.trans (Finset.erase_subset _ _)
  have hPrime (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors (hNsub hp)
  have hFPrime (p : ℕ) (hp : p ∈ F) : p.Prime :=
    (Finset.mem_insert.mp hp).elim (fun he => he.symm ▸ Nat.prime_two) (hPrime p)
  have hExpPos (p : ℕ) (hp : p ∈ P) : 0 < n.factorization p :=
    (hPrime p hp).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (hNsub hp))
  have hM (p : ℕ) (hp : p ∈ P) : n.factorization p ≤ M :=
    Finset.single_le_sum (fun p _ => Nat.zero_le (n.factorization p)) hp
  have hPsmall (p : ℕ) (hp : p ∈ P) : p ≤ B :=
    (hsmall p hp).trans (Nat.le_add_right _ _)
  have hFsmall (p : ℕ) (hp : p ∈ F) : p ≤ B := by
    rcases Finset.mem_insert.mp hp with rfl | hpP
    · dsimp [B]
      omega
    · exact hPsmall p hpP
  have h2NotP : 2 ∉ P := fun hp => (Finset.mem_erase.mp (hPsub hp)).1 rfl
  have hFCard : F.card ≤ K + 1 := by
    change (insert 2 P).card ≤ K + 1
    rw [Finset.card_insert_of_notMem h2NotP]
    exact Nat.add_le_add_right hK _
  have hMultiplePos (p : ℕ) (hp : p ∈ P) : 0 < smallComponentMultiple n P p := by
    apply Nat.mul_pos (hExpPos p hp) (Finset.prod_pos (fun r hr => ?_))
    have hr2 := (hFPrime r hr).two_le
    exact powSubOnePos (hPrime p hp).one_lt (by omega)
  have hTermBound (p : ℕ) (hp : p ∈ P) : ∏ r ∈ F, (p ^ (2 * (r - 1)) - 1) ≤ G := calc
    _ ≤ ∏ _r ∈ F, B ^ (2 * B) := by
      apply Finset.prod_le_prod'
      intro r hr
      exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_left (hPsmall p hp) _).trans
        (Nat.pow_le_pow_right hB (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (hFsmall r hr)))))
    _ = (B ^ (2 * B)) ^ F.card := by simp
    _ ≤ (B ^ (2 * B)) ^ (K + 1) := Nat.pow_le_pow_right (pow_pos hB _) hFCard
    _ = G := (pow_mul _ _ _).symm
  have hProdBound : ∏ p ∈ P, smallComponentMultiple n P p ≤ G ^ K * (M + 1) ^ K := calc
    _ ≤ ∏ _p ∈ P, G * (M + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpM : n.factorization p ≤ M + 1 := (hM p hp).trans (Nat.le_succ _)
      exact (Nat.mul_le_mul hpM (hTermBound p hp)).trans_eq (Nat.mul_comm _ _)
    _ = (G * (M + 1)) ^ P.card := by simp
    _ ≤ (G * (M + 1)) ^ K := Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hB _) (Nat.succ_pos _)) hK
    _ = _ := mul_pow _ _ _
  have hY : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
    rw [pow_succ, Nat.mul_two]
    have hpow := Nat.two_pow_pos a
    omega
  have hLower : R ^ M ≤ R ^ (D * K) * ∏ p ∈ P, component n p := calc
    _ = ∏ p ∈ P, R ^ n.factorization p := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ P, R ^ D * component n p := by
      apply Finset.prod_le_prod'
      intro p hp
      by_cases hpR : R ≤ p
      · exact ((Nat.pow_le_pow_left hpR _).trans (Nat.le_add_left _ _)).trans
          (Nat.le_mul_of_pos_left _ (pow_pos hR _))
      · have hExp := hLow p (hPsub hp) (Nat.lt_of_not_ge hpR)
        exact (Nat.pow_le_pow_right hR hExp).trans (Nat.le_mul_of_pos_right _ (componentPos n p))
    _ = R ^ (D * P.card) * ∏ p ∈ P, component n p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR (Nat.mul_le_mul_left _ hK))
  have hQsub : Q ⊆ n.primeFactors := hQ.trans (hTsub.trans (Finset.erase_subset _ _))
  let remaining := remainingPrimePowerProduct n a Q
  have hSmallProduct : (∏ p ∈ P, component n p) ≤ remaining * (G ^ K * (M + 1) ^ K) := calc
    _ ≤ remaining * ∏ p ∈ P, smallComponentMultiple n P p :=
      Nat.le_of_dvd (Nat.mul_pos (remainingPrimePowerProductPos hQsub) (Finset.prod_pos hMultiplePos))
        (smallOddComponentProductDvd h ha ha0 hQ)
    _ ≤ _ := Nat.mul_le_mul_left _ hProdBound
  have hMassBeforePower : R ^ M ≤ (R ^ (D * K) * G ^ K) * (M + 1) ^ K * remaining := calc
    _ ≤ R ^ (D * K) * (remaining * (G ^ K * (M + 1) ^ K)) :=
      hLower.trans (Nat.mul_le_mul_left _ hSmallProduct)
    _ = _ := by ring
  have hMass : (R ^ d) ^ M ≤ C₁ * (M + 1) ^ (K * d) * X ^ (a + 1) := calc
    _ = (R ^ M) ^ d := pow_right_comm _ _ _
    _ ≤ ((R ^ (D * K) * G ^ K) * (M + 1) ^ K * remaining) ^ d :=
      Nat.pow_le_pow_left hMassBeforePower _
    _ = (R ^ (D * K) * G ^ K) ^ d * (M + 1) ^ (K * d) * remaining ^ d := by
      rw [mul_pow, mul_pow (R ^ (D * K) * G ^ K), ← pow_mul (M + 1) K d]
    _ ≤ (R ^ (D * K) * G ^ K) ^ d * (M + 1) ^ (K * d) * (H * X ^ (a + 1)) :=
      Nat.mul_le_mul_left _ hRemaining
    _ = _ := by dsimp only [C₁]; ring
  have hTwoSmall : 2 ^ V ≤ C₂ * (M + 1) ^ K := calc
    _ = ∏ p ∈ P, 2 ^ (component n p).factorization 2 := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ _p ∈ P, B ^ 2 * (M + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpos := Nat.mul_pos (hExpPos p hp) (powSubOnePos (hPrime p hp).one_lt (by decide : 0 < 2))
      have hd := Nat.le_of_dvd hpos (twoPowerDvdComponentMultiple (hPsub hp))
      have hle : p ^ 2 - 1 ≤ B ^ 2 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (hPsmall p hp) _)
      exact (hd.trans (Nat.mul_le_mul ((hM p hp).trans (Nat.le_succ _)) hle)).trans_eq (Nat.mul_comm _ _)
    _ = (B ^ 2 * (M + 1)) ^ P.card := by simp
    _ ≤ (B ^ 2 * (M + 1)) ^ K := Nat.pow_le_pow_right (by positivity) hK
    _ = _ := mul_pow _ _ _
  have hPrimeExponents : (2 * s) * ((J + 1) * N) ≤ a + 1 + H := by
    have hSeedGrowth : 2 ^ d * X ≤ 2 ^ c := by
      rw [show c = d + z from rfl, pow_add]
      exact Nat.mul_le_mul_left _ hXTwo
    have hPow : (2 ^ (c * (2 * s) * (J + 1))) ^ N ≤ 2 ^ (c * (a + 1 + H)) := calc
      _ = ∏ q ∈ Q, (2 ^ (c * (2 * s) * (J + 1))) ^ n.factorization q :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ q ∈ Q, q ^ n.factorization q :=
        Finset.prod_le_prod' (fun q hq => Nat.pow_le_pow_left (hlarge q hq) _)
      _ ≤ (∏ q ∈ Q, q ^ n.factorization q) ^ d := Nat.le_self_pow hd.ne' _
      _ ≤ ((2 ^ a + 1) * remaining) ^ d := Nat.pow_le_pow_left
        (Nat.le_of_dvd (Nat.mul_pos (by positivity) (remainingPrimePowerProductPos hQsub))
          (primePowerProductDvdSeedMulRemaining hQsub)) _
      _ ≤ (2 ^ (a + 1)) ^ d * (H * X ^ (a + 1)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hY _) hRemaining
      _ = H * (2 ^ d * X) ^ (a + 1) := by
        rw [mul_pow, pow_right_comm (2 : ℕ) d (a + 1)]
        ring
      _ ≤ 2 ^ H * (2 ^ c) ^ (a + 1) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hSeedGrowth _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have hH : H ≤ c * H := Nat.le_mul_of_pos_left _ hc
        rw [Nat.mul_add c (a + 1) H, Nat.add_comm H]
        exact Nat.add_le_add_left hH _
    rw [← pow_mul,
      show c * (2 * s) * (J + 1) * N = c * ((2 * s) * ((J + 1) * N)) by ring] at hPow
    exact Nat.le_of_mul_le_mul_left ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hPow) hc
  have hQBudget : s * qBudget ≤ a + 1 + Htotal := by
    have hBase : 2 * (s * ((J + 1) * N)) ≤ a + 1 + H := by
      simpa only [Nat.mul_assoc] using hPrimeExponents
    have hExcess : 2 * (s * E) ≤ a + 1 + H₂ := by
      simpa only [Nat.mul_assoc] using hExtra
    dsimp only [qBudget, Htotal]
    rw [Nat.mul_add]
    omega
  have hSimpleCount : S.card ≤ M + N := (simpleSeedCountLe h ha ht hb).trans_eq
    (Finset.sum_sdiff hQ).symm
  have hQTwo : VQ ≤ J * N + E := by
    change (∑ q ∈ Q, (component n q).factorization 2) ≤
      J * (∑ q ∈ Q, n.factorization q) +
        ∑ q ∈ Q, ((component n q).factorization 2 - J * n.factorization q)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun q _ => by omega)

  have hSTwo : ∑ p ∈ S, (component n p).factorization 2 = S.card := by
    calc
      _ = ∑ _p ∈ S, (1:ℕ) := Finset.sum_congr rfl (fun p hp => (simpleComponent h ha ht hb hp).1)
      _ = _ := by simp
  have hBalance := sumTwoValuationsFromOddComponents h ha ha0
  change ∑ p ∈ U, (component n p).factorization 2 = a + 1 at hBalance
  rw [← Finset.sum_sdiff hSsub, hSTwo] at hBalance
  change (∑ p ∈ T, (component n p).factorization 2) + S.card = a + 1 at hBalance
  rw [← Finset.sum_sdiff hQ] at hBalance
  change V + VQ + S.card = a + 1 at hBalance
  have hRest : VQ + S.card ≤ M + qBudget := by
    dsimp only [qBudget]
    rw [Nat.add_mul, one_mul]
    omega
  have hExpRaised (Z w : ℕ) (hZ : 0 < Z) (hZTwo : Z ≤ 2 ^ w) :
      Z ^ (v * (a + 1)) ≤ ((C₂ * (M + 1) ^ K) ^ w) ^ s * Z ^ (s * M + Htotal) := by
    have hSmall : Z ^ V ≤ (C₂ * (M + 1) ^ K) ^ w := calc
      _ ≤ (2 ^ w) ^ V := Nat.pow_le_pow_left hZTwo _
      _ = (2 ^ V) ^ w := pow_right_comm _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hTwoSmall _
    have hExp : Z ^ (a + 1) ≤ (C₂ * (M + 1) ^ K) ^ w * Z ^ (M + qBudget) := calc
      _ = Z ^ V * Z ^ (VQ + S.card) := by rw [← hBalance, Nat.add_assoc, pow_add]
      _ ≤ _ := Nat.mul_le_mul hSmall (Nat.pow_le_pow_right hZ hRest)
    have hRaised : (Z ^ (a + 1)) ^ s ≤ ((C₂ * (M + 1) ^ K) ^ w) ^ s *
        Z ^ (s * M + Htotal) * Z ^ (a + 1) := calc
      _ ≤ ((C₂ * (M + 1) ^ K) ^ w * Z ^ (M + qBudget)) ^ s :=
        Nat.pow_le_pow_left hExp _
      _ = ((C₂ * (M + 1) ^ K) ^ w) ^ s * Z ^ (s * M + s * qBudget) := by
        rw [mul_pow, ← pow_mul Z,
          show (M + qBudget) * s = s * M + s * qBudget by ring]
      _ ≤ ((C₂ * (M + 1) ^ K) ^ w) ^ s * Z ^ (s * M + Htotal + (a + 1)) := by
        apply Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ ?_)
        omega
      _ = _ := by rw [pow_add Z (s * M + Htotal), Nat.mul_assoc]
    have hvS : v + 1 = s := Nat.sub_add_cancel (by omega)
    have hExpEq : (a + 1) * s = v * (a + 1) + (a + 1) := calc
      _ = (v + 1) * (a + 1) := by rw [hvS, Nat.mul_comm]
      _ = _ := by rw [Nat.add_mul, one_mul]
    rw [← pow_mul, hExpEq, pow_add] at hRaised
    exact Nat.le_of_mul_le_mul_right hRaised (pow_pos hZ _)
  have hComb : ((R ^ d) ^ v) ^ M ≤ C * (M + 1) ^ (K * d * v + K * (z * s)) * (X ^ s) ^ M := calc
    _ = ((R ^ d) ^ M) ^ v := pow_right_comm _ _ _
    _ ≤ (C₁ * (M + 1) ^ (K * d) * X ^ (a + 1)) ^ v := Nat.pow_le_pow_left hMass _
    _ = (C₁ * (M + 1) ^ (K * d)) ^ v * X ^ (v * (a + 1)) := by
      rw [mul_pow, ← pow_mul X, Nat.mul_comm (a + 1) v]
    _ ≤ (C₁ * (M + 1) ^ (K * d)) ^ v *
        (((C₂ * (M + 1) ^ K) ^ z) ^ s * X ^ (s * M + Htotal)) :=
      Nat.mul_le_mul_left _ (hExpRaised X z hX hXTwo)
    _ = _ := by
      dsimp only [C]
      rw [← pow_mul (C₂ * (M + 1) ^ K) z s, mul_pow C₂, mul_pow C₁,
        ← pow_mul (M + 1) (K * d) v, ← pow_mul (M + 1) K (z * s),
        pow_add X (s * M) Htotal, pow_mul X s M, pow_add (M + 1)]
      ring
  have hMW := hGrowth M hComb
  have hRaisedTwo := hExpRaised 2 1 (by decide) (by decide)
  rw [pow_one] at hRaisedTwo
  have hA : 2 ^ (v * (a + 1)) ≤ (C₂ * (W + 1) ^ K) ^ s * 2 ^ (s * W + Htotal) :=
    hRaisedTwo.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hMW _) _)) _)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hMW) _)))
  have haLE := (Nat.le_succ a).trans (Nat.le_mul_of_pos_left (a + 1) hv)
  exact ha ▸ haLE.trans (Nat.lt_two_pow_self.le.trans hA)

/-- Bound the binary exponent when the remaining prime-power product
grows at base X and the total excess binary valuation on Q is at most
(a+1+H₂)/(2*s). Odd primes below R have bounded multiplicity, and odd
prime bases outside Q and the simple seed have bounded size. -/
theorem exponentBoundByGrowthAndTwoValuationExcess (d X s R D L J H H₂ : ℕ)
    (hd : 0 < d) (hX : 0 < X) (hs : 1 < s) (hbase : X ^ s < (R ^ d) ^ (s - 1)) :
    ∃ A : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      2 * s * twoValuationExcess n J Q ≤ padicValNat 2 n + 1 + H₂ →
      (remainingPrimePowerProduct n (padicValNat 2 n) Q) ^ d ≤ H * X ^ (padicValNat 2 n + 1) →
      padicValNat 2 n ≤ A := by
  let cutoff := 2 ^ ((d + (X.log2 + 1)) * (2 * s) * (J + 1))
  let L' := max L cutoff
  obtain ⟨A, hA⟩ :=
    exponentBoundWithLargePrimePowerGrowth d X s R D (L' + 1) L' J H H₂ hd hX hs hbase
  refine ⟨A, ?_⟩
  intro n Q h ha0 heven hQ hLow hBound hExtra hRemaining
  obtain ⟨t, b, hbOdd, hFact⟩ := Nat.exists_eq_two_pow_mul_odd ha0.ne'
  have ht : 0 < t := by
    by_contra! ht
    have ht0 : t = 0 := by omega
    have hd := even_iff_two_dvd.mp heven
    exact hbOdd.not_two_dvd_nat (by simpa [hFact, ht0] using hd)
  rw [hFact] at hQ hBound hExtra hRemaining
  let a := 2 ^ t * b
  let T := otherOddPrimes n a
  let Q' := Q.filter (fun p => cutoff ≤ p)
  let P := T \ Q'
  have hQ' : Q' ⊆ Q := Finset.filter_subset _ _
  have hTsub : T ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  have hLarge (q : ℕ) (hq : q ∈ Q') : cutoff ≤ q := (Finset.mem_filter.mp hq).2
  have hExtra' := (Nat.mul_le_mul_left (2 * s) (twoValuationExcessMonotone n J hQ')).trans hExtra
  have hSmall (p : ℕ) (hp : p ∈ P) : p ≤ L' := by
    obtain ⟨hpT, hnQ'⟩ := Finset.mem_sdiff.mp hp
    by_cases hpQ : p ∈ Q
    · have hnLarge : ¬ cutoff ≤ p := fun hle => hnQ' (Finset.mem_filter.mpr ⟨hpQ, hle⟩)
      exact (lt_of_not_ge hnLarge).le.trans (le_max_right _ _)
    · exact (hBound p (Finset.mem_sdiff.mpr ⟨hpT, hpQ⟩)).trans (le_max_left _ _)
  have hPCard : P.card ≤ L' + 1 := by
    have hSub : P ⊆ Finset.range (L' + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hSmall p hp))
    simpa using Finset.card_le_card hSub
  have hDvd : remainingPrimePowerProduct n a Q' ∣ remainingPrimePowerProduct n a Q :=
    Finset.prod_dvd_prod_of_subset Q' Q _ hQ'
  have hle := Nat.le_of_dvd (remainingPrimePowerProductPos (a := a) (hQ.trans hTsub)) hDvd
  have hRemaining' := (Nat.pow_le_pow_left hle d).trans hRemaining
  exact hA h hFact ht hbOdd.pos (hQ'.trans hQ) hLarge hExtra' hRemaining' hLow hPCard hSmall

/-- Under the same growth and binary valuation bounds, the unitary perfect numbers
themselves are uniformly bounded. -/
theorem numberBoundByGrowthAndTwoValuationExcess (d X s R D L J H H₂ : ℕ)
    (hd : 0 < d) (hX : 0 < X) (hs : 1 < s) (hbase : X ^ s < (R ^ d) ^ (s - 1)) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      2 * s * twoValuationExcess n J Q ≤ padicValNat 2 n + 1 + H₂ →
      (remainingPrimePowerProduct n (padicValNat 2 n) Q) ^ d ≤ H * X ^ (padicValNat 2 n + 1) →
      n ≤ B := by
  obtain ⟨A, hA⟩ := exponentBoundByGrowthAndTwoValuationExcess d X s R D L J H H₂ hd hX hs hbase
  let K := A + 2
  refine ⟨(2 * K * gapDenominator K + 1) ^ K, ?_⟩
  intro n Q h ha0 heven hQ hLow hBound hExtra hRemaining
  have hCount := (card_primeFactors_le h).trans
    (Nat.add_le_add_right (hA n Q h ha0 heven hQ hLow hBound hExtra hRemaining) 2)
  exact numberBoundWithFewPrimes h hCount

/-- The remaining prime-power product to the d-th power may grow
exponentially in the binary exponent with any base X strictly below R^d.
Odd primes below R have bounded exponents. Odd prime bases outside Q and
the simple seed have bounded size. On Q the binary valuation of each
component is bounded linearly in its odd exponent. -/
theorem exponentBoundByRemainingPrimePowerGrowth (d X R D L J H : ℕ)
    (hd : 0 < d) (hX : 0 < X) (hbase : X < R ^ d) :
    ∃ A : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 ≤ J * n.factorization q) →
      (remainingPrimePowerProduct n (padicValNat 2 n) Q) ^ d ≤ H * X ^ (padicValNat 2 n + 1) →
      padicValNat 2 n ≤ A := by
  obtain ⟨s, hs, hcompare⟩ := existsPowerComparison hX hbase
  obtain ⟨A, hA⟩ := exponentBoundByGrowthAndTwoValuationExcess d X s R D L J H 0 hd hX hs hcompare
  refine ⟨A, fun n Q h ha0 heven hQ hLow hBound hTwo hRemaining =>
    hA n Q h ha0 heven hQ hLow hBound ?_ hRemaining⟩
  rw [twoValuationExcessEqZero hTwo, Nat.mul_zero]
  exact Nat.zero_le _

/-- Under the same aggregate product bound, the unitary perfect numbers
themselves are uniformly bounded. -/
theorem numberBoundByRemainingPrimePowerGrowth (d X R D L J H : ℕ)
    (hd : 0 < d) (hX : 0 < X) (hbase : X < R ^ d) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 ≤ J * n.factorization q) →
      (remainingPrimePowerProduct n (padicValNat 2 n) Q) ^ d ≤ H * X ^ (padicValNat 2 n + 1) →
      n ≤ B := by
  obtain ⟨A, hA⟩ := exponentBoundByRemainingPrimePowerGrowth d X R D L J H hd hX hbase
  let K := A + 2
  refine ⟨(2 * K * gapDenominator K + 1) ^ K, ?_⟩
  intro n Q h ha0 heven hQ hLow hBound hTwo hRemaining
  have hCount := (card_primeFactors_le h).trans
    (Nat.add_le_add_right (hA n Q h ha0 heven hQ hLow hBound hTwo hRemaining) 2)
  exact numberBoundWithFewPrimes h hCount

private theorem seedPowerLeTwoPowerGrowth (a k : ℕ) :
    (2 ^ a + 1) ^ k ≤ (2 ^ k) ^ (a + 1) := by
  have hY : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
    rw [pow_succ, Nat.mul_two]
    have hpow := Nat.two_pow_pos a
    omega
  exact (Nat.pow_le_pow_left hY k).trans_eq (pow_right_comm _ _ _)

/-- A bound by H times the (c-1)st power of the seed on the remaining
prime-power product of Q gives a uniform bound on the even binary exponent.
The odd primes outside Q and the simple seed have bounded size. The binary
valuation of each Q-component is bounded linearly in its odd exponent. -/
theorem exponentBoundByRemainingPrimePowerProduct (c R D L J H : ℕ)
    (hc : 0 < c) (hbase : 2 ^ (c - 1) < R) :
    ∃ A : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 ≤ J * n.factorization q) →
      remainingPrimePowerProduct n (padicValNat 2 n) Q ≤
        H * (2 ^ padicValNat 2 n + 1) ^ (c - 1) →
      padicValNat 2 n ≤ A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [Nat.succ_sub_one] at hbase ⊢
  obtain ⟨A, hA⟩ := exponentBoundByRemainingPrimePowerGrowth 1 (2 ^ k) R D L J H
    (by decide) (Nat.two_pow_pos _) (by simpa only [pow_one] using hbase)
  refine ⟨A, ?_⟩
  intro n Q h ha0 heven hQ hLow hBound hTwo hRemaining
  apply hA n Q h ha0 heven hQ hLow hBound hTwo
  rw [pow_one]
  exact hRemaining.trans (Nat.mul_le_mul_left _ (seedPowerLeTwoPowerGrowth _ _))

/-- Under the same aggregate product bound, the unitary perfect numbers
themselves are uniformly bounded. -/
theorem numberBoundByRemainingPrimePowerProduct (c R D L J H : ℕ)
    (hc : 0 < c) (hbase : 2 ^ (c - 1) < R) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 ≤ J * n.factorization q) →
      remainingPrimePowerProduct n (padicValNat 2 n) Q ≤
        H * (2 ^ padicValNat 2 n + 1) ^ (c - 1) →
      n ≤ B := by
  obtain ⟨A, hA⟩ := exponentBoundByRemainingPrimePowerProduct c R D L J H hc hbase
  let K := A + 2
  refine ⟨(2 * K * gapDenominator K + 1) ^ K, ?_⟩
  intro n Q h ha0 heven hQ hLow hBound hTwo hRemaining
  have hCount := (card_primeFactors_le h).trans
    (Nat.add_le_add_right (hA n Q h ha0 heven hQ hLow hBound hTwo hRemaining) 2)
  exact numberBoundWithFewPrimes h hCount

/-- The pointwise ratio may be rational. Only the odd prime bases
where d times the exponent exceeds (d+k) times the seed valuation need
a uniform size bound. -/
theorem exponentBoundByRationalPrimeValuationRatio (d k R D L : ℕ)
    (hd : 0 < d) (hbase : 2 ^ k < R ^ d) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ n.primeFactors.erase 2,
        (d + k) * (2 ^ padicValNat 2 n + 1).factorization p < d * n.factorization p → p ≤ L) →
      padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := exponentBoundByRemainingPrimePowerGrowth d (2 ^ k) R D L 1 1
    hd (Nat.two_pow_pos _) hbase
  refine ⟨A, ?_⟩
  intro n h ha0 heven hLow hBound
  obtain ⟨t, b, hbOdd, hFact⟩ := Nat.exists_eq_two_pow_mul_odd ha0.ne'
  have ht : 0 < t := by
    by_contra! ht
    have ht0 : t = 0 := by omega
    exact hbOdd.not_two_dvd_nat (by simpa [hFact, ht0] using even_iff_two_dvd.mp heven)
  let a := padicValNat 2 n
  let T := otherOddPrimes n a
  let Q := T.filter (fun q => d * n.factorization q ≤ (d + k) * (2 ^ a + 1).factorization q)
  have hQ : Q ⊆ T := Finset.filter_subset _ _
  have hTsub : T ⊆ n.primeFactors.erase 2 := Finset.sdiff_subset
  have hQsub : Q ⊆ n.primeFactors := hQ.trans (hTsub.trans (Finset.erase_subset _ _))
  have hShare (q : ℕ) (hq : q ∈ Q) :
      d * n.factorization q ≤ (d + k) * (2 ^ a + 1).factorization q := (Finset.mem_filter.mp hq).2
  have hSmall (p : ℕ) (hp : p ∈ T \ Q) : p ≤ L := by
    obtain ⟨hpT, hnQ⟩ := Finset.mem_sdiff.mp hp
    have hDeficit := lt_of_not_ge (fun hpShare => hnQ (Finset.mem_filter.mpr ⟨hpT, hpShare⟩))
    exact hBound p (hTsub hpT) hDeficit
  have hTwo (q : ℕ) (hq : q ∈ Q) : (component n q).factorization 2 ≤ 1 * n.factorization q := by
    have hPrime := Nat.prime_of_mem_primeFactors (hQsub hq)
    have hpos := hPrime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (hQsub hq))
    have hval : 1 ≤ (2 ^ a + 1).factorization q := by
      by_contra! hlt
      have hzero : (2 ^ a + 1).factorization q = 0 := by omega
      have hle := hShare q hq
      rw [hzero, Nat.mul_zero] at hle
      exact (Nat.not_le_of_lt (Nat.mul_pos hd hpos)) hle
    have hDiv := (hPrime.dvd_iff_one_le_factorization (by positivity)).mpr hval
    rw [show a = 2 ^ t * b from hFact] at hDiv
    rw [seedComponentTwoValuation ht hbOdd.pos (hTsub (hQ hq)) hDiv, one_mul]
    exact hpos
  have hRemaining := Nat.le_of_dvd (by positivity)
    (remainingPrimePowerProductPowDvdSeedPower hQsub hShare)
  exact hA n Q h ha0 heven hQ hLow hSmall hTwo (by
    rw [one_mul]
    exact hRemaining.trans (seedPowerLeTwoPowerGrowth a k))

/-- If odd primes below R have bounded exponents, a bound on the prime
bases with v_p(n) > c * v_p(2^a+1) controls the even binary exponent
whenever 2^(c-1) < R. -/
theorem exponentBoundByPrimeValuationRatio (c R D L : ℕ)
    (hc : 0 < c) (hbase : 2 ^ (c - 1) < R) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ n.primeFactors.erase 2,
        c * (2 ^ padicValNat 2 n + 1).factorization p < n.factorization p → p ≤ L) →
      padicValNat 2 n ≤ A := by
  have hComparison : 2 ^ (c - 1) < R ^ 1 := by simpa only [pow_one] using hbase
  have hRatio : 1 + (c - 1) = c := by rw [Nat.add_comm, Nat.sub_add_cancel hc]
  simpa only [hRatio, one_mul] using
    exponentBoundByRationalPrimeValuationRatio 1 (c - 1) R D L (by decide) hComparison

/-- The same hypotheses give a uniform bound on the unitary perfect
numbers themselves. -/
theorem numberBoundByPrimeValuationRatio (c R D L : ℕ)
    (hc : 0 < c) (hbase : 2 ^ (c - 1) < R) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ D) →
      (∀ p ∈ n.primeFactors.erase 2,
        c * (2 ^ padicValNat 2 n + 1).factorization p < n.factorization p → p ≤ L) →
      n ≤ B := by
  obtain ⟨A, hA⟩ := exponentBoundByPrimeValuationRatio c R D L hc hbase
  let K := A + 2
  refine ⟨(2 * K * gapDenominator K + 1) ^ K, ?_⟩
  intro n h ha0 heven hLow hBound
  have hCount := (card_primeFactors_le h).trans
    (Nat.add_le_add_right (hA n h ha0 heven hLow hBound) 2)
  exact numberBoundWithFewPrimes h hCount

/-- The factor-two version for general unitary perfect numbers with a
positive even binary exponent. -/
theorem exponentBoundByPrimeValuations (L : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2,
        2 * (2 ^ padicValNat 2 n + 1).factorization p < n.factorization p → p ≤ L) →
      padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := exponentBoundByPrimeValuationRatio 2 3 0 L (by decide) (by decide)
  refine ⟨A, fun n h ha0 heven hBound => hA n h ha0 heven ?_ hBound⟩
  intro p hp hlt
  have htwo := (Finset.mem_erase.mp hp).1
  have hprime := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
  omega

theorem numberBoundByPrimeValuations (L : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2,
        2 * (2 ^ padicValNat 2 n + 1).factorization p < n.factorization p → p ≤ L) →
      n ≤ B := by
  obtain ⟨B, hB⟩ := numberBoundByPrimeValuationRatio 2 3 0 L (by decide) (by decide)
  refine ⟨B, fun n h ha0 heven hBound => hB n h ha0 heven ?_ hBound⟩
  intro p hp hlt
  have htwo := (Finset.mem_erase.mp hp).1
  have hprime := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
  omega

private theorem smallOddValuationLeOne {n R : ℕ} (hn : n ≠ 0)
    (hRepeated : ∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → R ≤ p) :
    ∀ p ∈ n.primeFactors.erase 2, p < R → n.factorization p ≤ 1 := by
  intro p hp hlt
  by_contra! hval
  have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hd := (hpPrime.pow_dvd_iff_le_factorization (k := 2) hn).mpr (by omega)
  exact (not_le_of_gt hlt) (hRepeated p hp hd)

/-- The lower bound of 2626 on repeated odd prime factors in the thick
case permits a factor of twelve in the conditional criterion. -/
theorem exponentBoundByTwelveTimesSeedValuations (L : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ n.primeFactors.erase 2,
        12 * (2 ^ padicValNat 2 n + 1).factorization p < n.factorization p → p ≤ L) →
      padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := exponentBoundByPrimeValuationRatio 12 2626 1 L (by decide) (by decide)
  refine ⟨A, fun n h ha0 heven hRepeated hBound =>
    hA n h ha0 heven (smallOddValuationLeOne h.2.ne' hRepeated) hBound⟩

theorem numberBoundByTwelveTimesSeedValuations (L : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ n.primeFactors.erase 2,
        12 * (2 ^ padicValNat 2 n + 1).factorization p < n.factorization p → p ≤ L) →
      n ≤ B := by
  obtain ⟨B, hB⟩ := numberBoundByPrimeValuationRatio 12 2626 1 L (by decide) (by decide)
  refine ⟨B, fun n h ha0 heven hRepeated hBound =>
    hB n h ha0 heven (smallOddValuationLeOne h.2.ne' hRepeated) hBound⟩

private theorem repeatedOddPrimeGe2633 {n : ℕ}
    (hRepeated : ∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) :
    ∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2633 ≤ p := by
  intro p hp hd
  by_contra! hlt
  have hlow := hRepeated p hp hd
  have hPrime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hComposite : ∃ m, 1 < m ∧ m < p ∧ m ∣ p := by
    interval_cases p
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨37, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨11, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨2, by decide, by decide, by decide⟩
  obtain ⟨m, hm, hmp, hDiv⟩ := hComposite
  exact (Nat.ne_of_gt hm) ((Nat.prime_def_lt.mp hPrime).2 m hmp hDiv)

/-- In the thick case the first possible repeated odd prime is at
least 2633. The remaining product to the d-th power can therefore grow
exponentially at any base strictly below 2633^d. -/
theorem numberBoundByThickRemainingPrimePowerGrowth (d X L H : ℕ)
    (hd : 0 < d) (hX : 0 < X) (hbase : X < 2633 ^ d) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, q % 4 = 1 ∨ Even (n.factorization q)) →
      (remainingPrimePowerProduct n (padicValNat 2 n) Q) ^ d ≤ H * X ^ (padicValNat 2 n + 1) →
      n ≤ B := by
  obtain ⟨B, hB⟩ := numberBoundByRemainingPrimePowerGrowth d X 2633 1 L 1 H hd hX hbase
  refine ⟨B, ?_⟩
  intro n Q h ha0 heven hQ hRepeated hBound hParity hRemaining
  apply hB n Q h ha0 heven hQ
    (smallOddValuationLeOne h.2.ne' (repeatedOddPrimeGe2633 hRepeated)) hBound ?_ hRemaining
  intro q hq
  have hOddSupport : q ∈ n.primeFactors.erase 2 := (Finset.mem_sdiff.mp (hQ hq)).1
  obtain ⟨hqTwo, hqSupport⟩ := Finset.mem_erase.mp hOddSupport
  have hPrime := Nat.prime_of_mem_primeFactors hqSupport
  rw [twoValuationOfOddPower (hPrime.odd_of_ne_two hqTwo) (hParity q hq), one_mul]
  exact hPrime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hqSupport)

/-- A concrete base for the growth of the remaining product in the
thick case. -/
theorem numberBoundByThick2632Growth (L H : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, q % 4 = 1 ∨ Even (n.factorization q)) →
      remainingPrimePowerProduct n (padicValNat 2 n) Q ≤ H * 2632 ^ (padicValNat 2 n + 1) →
      n ≤ B := by
  simpa only [pow_one] using
    numberBoundByThickRemainingPrimePowerGrowth 1 2632 L H (by decide) (by decide) (by decide)

/-- The repeated-prime threshold in the thick case permits the
pointwise coefficient 309/25 in the seed valuation comparison. -/
theorem exponentBoundByThickRationalPrimeValuationRatio (L : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ n.primeFactors.erase 2,
        309 * (2 ^ padicValNat 2 n + 1).factorization p < 25 * n.factorization p → p ≤ L) →
      padicValNat 2 n ≤ A := by
  have hComparison : 2 ^ 284 < (2633 : ℕ) ^ 25 := by
    rw [show (284 : ℕ) = 142 + 142 by decide, pow_add]
    norm_num
  obtain ⟨A, hA⟩ := exponentBoundByRationalPrimeValuationRatio 25 284 2633 1 L
    (by decide) hComparison
  refine ⟨A, fun n h ha0 heven hRepeated hBound =>
    hA n h ha0 heven (smallOddValuationLeOne h.2.ne' (repeatedOddPrimeGe2633 hRepeated)) hBound⟩

/-- In the thick case, the product left over on Q may grow as the
eleventh power of the seed. The mod-four or parity condition supplies
the binary valuation bound for these prime powers. -/
theorem numberBoundByThickRemainingPrimePowerProduct (L H : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      (∀ q ∈ Q, q % 4 = 1 ∨ Even (n.factorization q)) →
      remainingPrimePowerProduct n (padicValNat 2 n) Q ≤ H * (2 ^ padicValNat 2 n + 1) ^ 11 →
      n ≤ B := by
  obtain ⟨B, hB⟩ := numberBoundByThickRemainingPrimePowerGrowth 1 (2 ^ 11) L H
    (by decide) (by decide) (by decide)
  refine ⟨B, ?_⟩
  intro n Q h ha0 heven hQ hRepeated hBound hParity hRemaining
  apply hB n Q h ha0 heven hQ hRepeated hBound hParity
  rw [pow_one]
  exact hRemaining.trans (Nat.mul_le_mul_left _ (seedPowerLeTwoPowerGrowth _ _))

/-- In the thick case the remaining product can grow at base 2100
even when the sum of excess binary valuations grows linearly with a. -/
theorem numberBoundByThick2100GrowthAndTwoValuationExcess (L H H₂ : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → Even (padicValNat 2 n) →
      Q ⊆ otherOddPrimes n (padicValNat 2 n) →
      (∀ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n → 2626 ≤ p) →
      (∀ p ∈ otherOddPrimes n (padicValNat 2 n) \ Q, p ≤ L) →
      80 * twoValuationExcess n 1 Q ≤ padicValNat 2 n + 1 + H₂ →
      remainingPrimePowerProduct n (padicValNat 2 n) Q ≤ H * 2100 ^ (padicValNat 2 n + 1) →
      n ≤ B := by
  have hComparison : 2100 ^ 40 < ((2633 : ℕ) ^ 1) ^ (40 - 1) := by norm_num
  obtain ⟨B, hB⟩ :=
    numberBoundByGrowthAndTwoValuationExcess 1 2100 40 2633 1 L 1 H H₂
      (by decide) (by decide) (by decide) hComparison
  refine ⟨B, ?_⟩
  intro n Q h ha0 heven hQ hRepeated hBound hExtra hGrowth
  apply hB n Q h ha0 heven hQ
    (smallOddValuationLeOne h.2.ne' (repeatedOddPrimeGe2633 hRepeated)) hBound hExtra
  simpa only [pow_one] using hGrowth

end Erdos1052SeedOrder

#print axioms Erdos1052SeedOrder.seedReciprocal
#print axioms Erdos1052SeedOrder.dyadicOfSupport
#print axioms Erdos1052SeedOrder.boundDyadicExponent
#print axioms Erdos1052SeedOrder.boundDyadicExponentOfSimple
#print axioms Erdos1052SeedOrder.smallMissingOrder
#print axioms Erdos1052SeedOrder.boundedOrSmallHighMultiplicity
#print axioms Erdos1052SeedOrder.boundPrimeWithSmallerMultiplicities
#print axioms Erdos1052SeedOrder.boundOddPrimePowerBase
#print axioms Erdos1052SeedOrder.boundedWithFewOddFactors
#print axioms Erdos1052SeedOrder.boundedNumbersWithFewOddFactors
#print axioms Erdos1052SeedOrder.smoothComponentExponent
#print axioms Erdos1052SeedOrder.exponentLeByOtherOddPrimes
#print axioms Erdos1052SeedOrder.exponentLeByOtherPrimeBounds
#print axioms Erdos1052SeedOrder.primePowerMultiplicityLeByOtherPrimes

#print axioms Erdos1052SeedOrder.smallOddComponentProductDvd
#print axioms Erdos1052SeedOrder.exponentialOutgrowsPolynomial
#print axioms Erdos1052SeedOrder.exponentBoundWithLargePrimePowerGrowth
#print axioms Erdos1052SeedOrder.exponentBoundByRemainingPrimePowerGrowth
#print axioms Erdos1052SeedOrder.numberBoundByRemainingPrimePowerGrowth
#print axioms Erdos1052SeedOrder.remainingPrimePowerProductFactorization
#print axioms Erdos1052SeedOrder.primePowerProductDvdSeedMulRemaining
#print axioms Erdos1052SeedOrder.exponentBoundByRemainingPrimePowerProduct
#print axioms Erdos1052SeedOrder.numberBoundByRemainingPrimePowerProduct
#print axioms Erdos1052SeedOrder.exponentBoundByPrimeValuations
#print axioms Erdos1052SeedOrder.numberBoundByPrimeValuations

#print axioms Erdos1052SeedOrder.existsPowerComparison
#print axioms Erdos1052SeedOrder.exponentBoundByPrimeValuationRatio
#print axioms Erdos1052SeedOrder.numberBoundByPrimeValuationRatio
#print axioms Erdos1052SeedOrder.exponentBoundByTwelveTimesSeedValuations
#print axioms Erdos1052SeedOrder.numberBoundByTwelveTimesSeedValuations

#print axioms Erdos1052SeedOrder.remainingPrimePowerProductEqDivGcd
#print axioms Erdos1052SeedOrder.twoValuationOfOddPower
#print axioms Erdos1052SeedOrder.numberBoundByThickRemainingPrimePowerProduct

#print axioms Erdos1052SeedOrder.remainingPrimePowerProductPowDvdSeedPower
#print axioms Erdos1052SeedOrder.exponentBoundByRationalPrimeValuationRatio
#print axioms Erdos1052SeedOrder.repeatedOddPrimeGe2633
#print axioms Erdos1052SeedOrder.numberBoundByThickRemainingPrimePowerGrowth
#print axioms Erdos1052SeedOrder.numberBoundByThick2632Growth
#print axioms Erdos1052SeedOrder.exponentBoundByThickRationalPrimeValuationRatio

#print axioms Erdos1052SeedOrder.twoValuationExcessMonotone
#print axioms Erdos1052SeedOrder.twoValuationExcessEqZero
#print axioms Erdos1052SeedOrder.exponentBoundByGrowthAndTwoValuationExcess
#print axioms Erdos1052SeedOrder.numberBoundByGrowthAndTwoValuationExcess
#print axioms Erdos1052SeedOrder.numberBoundByThick2100GrowthAndTwoValuationExcess
