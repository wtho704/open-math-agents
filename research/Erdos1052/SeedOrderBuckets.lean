import Erdos1052ThickDyadicSupport
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A seed bound by multiplicative order for Erdős 1052

This extends `DyadicSupport.reciprocal_log_packing` from @CBaquero's
[ThickDyadicSupport.lean](https://github.com/CBaquero/open-math-agents/blob/2b9cc5b5c5d542404006f6f29b0c0d367c2fe1a2/notes/ThickDyadicSupport.lean).
Build that source as the module `Erdos1052ThickDyadicSupport`.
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

private theorem logWeight {t d : ℕ} (hd : 0 < d) :
    (((2 ^ t * d + 1).log2:ℚ) + 2) / d ≤ ((t:ℚ) + 3) * (2/3:ℚ) ^ Ω d := by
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
  have hΩ : Ω d ≤ j := (Nat.le_log2 hd.ne').mpr (twoPowOmega hd.ne')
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
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hΩ) (by positivity)

private def decay : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else (2/3:ℚ) ^ Ω n, by simp⟩

private theorem decayApply {n : ℕ} (hn : n ≠ 0) : decay n = (2/3:ℚ) ^ Ω n := by
  change (if n = 0 then 0 else (2/3:ℚ) ^ Ω n) = _
  rw [if_neg hn]

private theorem decayMultiplicative : decay.IsMultiplicative := by
  refine ⟨by simp [decayApply], ?_⟩
  intro m n _
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [decayApply hm, decayApply hn, decayApply (Nat.mul_ne_zero hm hn),
    cardFactors_mul hm hn, pow_add]

private theorem divisorDecay (b : ℕ) :
    ∑ d ∈ b.divisors, (2/3:ℚ) ^ Ω d ≤ (3:ℚ) ^ b.primeFactors.card := by
  let f := decay * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)
  have hf : f.IsMultiplicative := decayMultiplicative.mul isMultiplicative_zeta.natCast
  have hsum (n : ℕ) : f n = ∑ d ∈ n.divisors, (2/3:ℚ) ^ Ω d := by
    change (decay * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)) n = _
    rw [coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d hd => decayApply (Nat.pos_of_mem_divisors hd).ne'
  induction b using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.sum_divisors_prime_pow hp]
      simp only [cardFactors_apply_prime_pow hp]
      have hg := geom_sum_eq (x := (2/3:ℚ)) (by norm_num) (j + 1 + 1)
      rw [hg]
      have hnonneg : 0 ≤ (2/3:ℚ) ^ (j + 1 + 1) := by positivity
      have hsingleton : (p ^ (j + 1)).primeFactors = {p} := by
        rw [Nat.primeFactors_pow_succ, hp.primeFactors]
      rw [hsingleton, Finset.card_singleton, pow_one]
      have heq : ((2/3:ℚ) ^ (j + 1 + 1) - 1) / (2/3 - 1) =
          3 - 3 * (2/3:ℚ) ^ (j + 1 + 1) := by ring
      rw [heq]
      linarith only [hnonneg]
  | coprime m n hm hn hc ihm ihn =>
    rw [← hsum (m*n), hf.map_mul_of_coprime hc, hsum m, hsum n,
      hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]
    exact mul_le_mul ihm ihn (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)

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
    let Qd := Q.filter fun p => orderPart t p = d
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdiv (p : ℕ) (hp : p ∈ Qd) :
        p.Prime ∧ (2 ^ (t + 1) * d ∣ p - 1) ∧ p ∣ 2 ^ (2 ^ t * d) + 1 := by
      obtain ⟨hpq, hporder⟩ := Finset.mem_filter.mp hp
      have h := (hseed p hpq).2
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
      _ ≤ _ := div_le_div_of_nonneg_right (logWeight hdpos) (by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => (1:ℚ) / p)]
  calc
    (∑ d ∈ b.divisors, ∑ p ∈ Q with orderPart t p = d, (1:ℚ) / p) ≤
        ∑ d ∈ b.divisors, ((t:ℚ) + 3) * (2/3:ℚ) ^ Ω d / 2 ^ (t + 1) :=
      Finset.sum_le_sum hfiber
    _ = ((t:ℚ) + 3) * (∑ d ∈ b.divisors, (2/3:ℚ) ^ Ω d) / 2 ^ (t + 1) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (divisorDecay b) (by positivity)) (by positivity)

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

/-- For a unitary perfect number with bounded odd support outside the seed, the
size of the dyadic part of the exponent is controlled by the odd cofactor's
number of distinct prime divisors. -/
theorem dyadicOfSupport {n t b k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 2 ^ t * b) (hb : Odd b)
    (hcount : (n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ (2 ^ t * b) + 1)).card ≤ k) :
    2 ^ t ≤ (8 * (k + 1)) ^ (2 ^ k) * (2 + (t + 3) * 3 ^ b.primeFactors.card) := by
  obtain ⟨G, hG, hGle, gap⟩ := DyadicSupport.rational_product_gap k 1 (by decide)
  let a := 2 ^ t * b
  let s := 2 ^ t
  let f := fun p : ℕ => p ^ n.factorization p
  let x := fun p : ℕ => (1:ℚ) / (f p : ℕ)
  let g := fun p : ℕ => 1 + x p
  let W := n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ p ∣ 2 ^ a + 1)
  let T := n.primeFactors \ W
  let Q := T.erase 2
  have hs : 0 < s := Nat.two_pow_pos _
  have hbpos : 0 < b := by obtain ⟨j, hj⟩ := hb; omega
  have hap : 0 < a := Nat.mul_pos hs hbpos
  have Wsub : W ⊆ n.primeFactors := Finset.filter_subset _ _
  have Tsub : T ⊆ n.primeFactors := Finset.sdiff_subset
  have Qsub : Q ⊆ T := Finset.erase_subset _ _
  have fpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < f p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have xn (p : ℕ) : 0 ≤ x p := by dsimp [x]; positivity
  have bal : (∏ p ∈ T, g p) * (∏ p ∈ W, g p) = 2 :=
    (Finset.prod_sdiff Wsub).trans (abundance h)
  have h2 : 2 ∈ T := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, h.2.ne'⟩, ?_⟩
    · exact dvd_of_one_le_padicValNat (ha.symm ▸ hap)
    · simp [W]
  have tprod : 1 < ∏ p ∈ T, g p := by
    have qpos := one_le_prod_one_add Q x (fun p _ => xn p)
    have x2 : 0 < x 2 := by
      dsimp [x]
      exact div_pos (by norm_num) (by exact_mod_cast fpos 2 (Tsub h2))
    rw [← Finset.mul_prod_erase T g h2]
    change 1 < (1 + x 2) * (∏ p ∈ Q, (1 + x p))
    nlinarith [mul_le_mul_of_nonneg_left qpos x2.le]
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
  have hqp (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ∣ 2 ^ a + 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpf, hnW⟩ := Finset.mem_sdiff.mp hmem
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hne,
      by_contra (fun hd => hnW (Finset.mem_filter.mpr ⟨hpf, hne, hd⟩))⟩
  have xle (p : ℕ) (hp : p ∈ Q) : x p ≤ 1 / (p:ℚ) := by
    have hprime := (hqp p hp).1
    have hfactor := hprime.factorization_pos_of_dvd h.2.ne'
      (Nat.dvd_of_mem_primeFactors (Tsub (Qsub hp)))
    have hp_le : p ≤ f p := by
      change p ≤ p ^ n.factorization p
      simpa using pow_le_pow_right₀ hprime.one_le (show 1 ≤ n.factorization p by omega)
    exact one_div_le_one_div_of_le (by exact_mod_cast hprime.pos) (by exact_mod_cast hp_le)
  have qbound := (Finset.sum_le_sum xle).trans (seedReciprocal hb hqp)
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
  have hgq : (0:ℚ) < G := by exact_mod_cast hG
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
  exact shift.trans (Nat.mul_le_mul_right _ (by simpa only [Nat.mul_one] using hGle))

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

end Erdos1052SeedOrder

#print axioms Erdos1052SeedOrder.seedReciprocal
#print axioms Erdos1052SeedOrder.dyadicOfSupport
#print axioms Erdos1052SeedOrder.boundDyadicExponent
#print axioms Erdos1052SeedOrder.boundDyadicExponentOfSimple
