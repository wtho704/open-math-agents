import Erdos1052ThickDyadicSupport
import Mathlib.NumberTheory.ArithmeticFunction.Misc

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
