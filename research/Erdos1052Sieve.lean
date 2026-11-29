import research.Erdos1052Mersenne
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# A finite sieve for odd exponents in Erdős problem 1052

Write a = 2^r m with m odd. Under the branch hypotheses, gcd(m, 2^a+1) must be 1.
This file counts failures of that necessary condition. For every N the failure count among
the first N odd multipliers is at most (r+8)N/2^r. At r ≥ 33 it is less than N/200000000
for every N > 0. The limiting proportion is at most (r+8)/2^(r+1).

A prime witness q has the form 2^(r+1)k+1. Its obstruction modulus is q times the
multiplicative order of −2^(2^r) modulo q. In a band of indices we count short orders
by how many prime divisors their corresponding power plus one can have. Long orders
have a small individual reciprocal weight. The resulting summable estimate supplies
an explicit error for a finite periodic sieve, uniformly in the sample size.

Carlo Sanna proves a general asymptotic-density theorem for coprimality with a
fixed nondegenerate recurrence (arXiv:1703.10478). Taking the recurrence
u(m)=2((2^(2^r))^m+1) makes its coprime inputs exactly the passing odd inputs.
Here the finite-sample bounds and
approximation errors also quantify the dependence on r. The underlying
unitary-perfect exponent bound remains open. Research by @wtho704.
-/

namespace Erdos1052Sieve

open Finset Filter
open scoped Topology

/- Prime witnesses and their orders -/

/-- Index k parametrizes all possible odd primes at level R=2^r. -/
def candidate (R k : ℕ) : ℕ := 2*R*k+1

/-- On odd exponents, the negative base changes the condition x^m = -1
into the order divisibility condition (-x)^m = 1. -/
noncomputable def oddOrder (R q : ℕ) : ℕ := orderOf (-(2 : ZMod q)^R)

def eligible (R k : ℕ) : Prop :=
  let q := candidate R k
  q.Prime ∧ 0 < oddOrder R q ∧ q ∣ 2^(R*oddOrder R q)+1

noncomputable def obstruction (R k : ℕ) : ℕ := candidate R k * oddOrder R (candidate R k)

/-- A positive odd multiplier fails the full exponent/seed coprimality test. -/
def excluded (r m : ℕ) : Prop := Odd m ∧ ¬m.Coprime (2^(2^r*m)+1)

theorem witness_order {R m q : ℕ} (hm : Odd m) (hp : q.Prime)
    (hq : q ∣ m) (bad : q ∣ 2^(R*m)+1) :
    0<oddOrder R q ∧ q ∣ 2^(R*oddOrder R q)+1 ∧ q*oddOrder R q ∣ m := by
  let : Fact q.Prime := ⟨hp⟩
  let x := (2 : ZMod q)^R
  have cast_zero (e : ℕ) : q ∣ 2^(R*e)+1 ↔ x^e+1=0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,x]
  have hx : x^m = -1 := eq_neg_of_add_eq_zero_left ((cast_zero m).mp bad)
  have nottwo : q ≠ 2 := by rintro rfl; exact hm.not_two_dvd_nat hq
  have nx : x ≠ 0 := by
    apply pow_ne_zero
    intro hz
    exact nottwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hd : oddOrder R q ∣ m := orderOf_dvd_of_pow_eq_one (by
    change (-x)^m=1
    rw [hm.neg_pow,hx,neg_neg])
  have hdo := hm.of_dvd_nat hd
  have hfinite : oddOrder R q ∣ q-1 := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nx)
  have cop : q.Coprime (oddOrder R q) := hp.coprime_iff_not_dvd.mpr (fun h => by
    have h1 := Nat.le_of_dvd (by have := hp.two_le; omega : 0<q-1) (h.trans hfinite)
    have := hp.two_le
    omega)
  refine ⟨hdo.pos,(cast_zero _).mpr ?_,cop.mul_dvd_of_dvd_of_dvd hq hd⟩
  have hg : (-x)^(oddOrder R q) = 1 := pow_orderOf_eq_one (-x)
  rw [hdo.neg_pow] at hg
  rw [neg_eq_iff_eq_neg.mp hg, neg_add_cancel]

theorem excluded_has_witness {r m : ℕ} (h : excluded r m) :
    ∃ k, 1≤k ∧ k≤m ∧ eligible (2^r) k ∧ obstruction (2^r) k ∣ m := by
  obtain ⟨hm,bad⟩ := h
  obtain ⟨q,hp,hqm,hqseed⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have h0 : 0<2^r*m := Nat.mul_pos (by positivity) hm.pos
  obtain ⟨k,hk,he⟩ := Erdos1052Mersenne.seed_root_form (dvd_mul_right (2^r) m) h0 hp hqseed
  have eqn : q=candidate (2^r) k := by simpa [candidate,pow_succ,Nat.mul_comm] using he
  have hbig : k≤q := by
    rw [eqn]
    dsimp [candidate]
    have h1 : 1 ≤ 2*2^r := Nat.mul_pos (by decide) (by positivity)
    have := Nat.mul_le_mul_right k h1
    omega
  have result := witness_order hm hp hqm hqseed
  refine ⟨k,hk,hbig.trans (Nat.le_of_dvd hm.pos hqm),?_,?_⟩
  · simpa only [eligible,←eqn] using And.intro hp (And.intro result.1 result.2.1)
  · simpa only [obstruction,←eqn] using result.2.2

theorem candidate_injective {R : ℕ} (hR : 0<R) : Function.Injective (candidate R) := by
  intro k l h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*R) (Nat.add_right_cancel h)

theorem prime_factor_count {b : ℕ} (hb : 0<b) : (2^b+1).primeFactors.card ≤ b := by
  let n := 2^b+1
  have hprod : 2^n.primeFactors.card ≤ n := by
    calc
      2^n.primeFactors.card = ∏ _q ∈ n.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ q ∈ n.primeFactors, q := Finset.prod_le_prod' (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ ≤ n := Nat.le_of_dvd (Nat.succ_pos _) n.prod_primeFactors_dvd
  have hpow : 1 < 2^b := Nat.one_lt_pow hb.ne' (by decide)
  have hlt : 2^n.primeFactors.card < 2^(b+1) := by dsimp [n] at *; rw [pow_succ]; omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hlt)

/- Bounding the weight of each interval -/

noncomputable def cost (R k : ℕ) : ℚ := by
  classical
  exact if eligible R k then 1 / (obstruction R k : ℚ) else 0

theorem cost_nonneg (R k : ℕ) : 0 ≤ cost R k := by
  classical
  unfold cost
  split <;> positivity

theorem sum_cost_le (R : ℕ) (S : Finset ℕ) {D : ℕ} (hD : 0<D)
    (low : ∀ k ∈ S, eligible R k → D ≤ obstruction R k) :
    ∑ k ∈ S, cost R k ≤ (S.card : ℚ) / D := by
  classical
  calc
    _ ≤ ∑ _k ∈ S, (1 / (D:ℚ)) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : eligible R k
      · rw [cost,if_pos h]
        exact one_div_le_one_div_of_le (by exact_mod_cast hD) (by exact_mod_cast low k hk h)
      · simp [cost,h]
    _ = _ := by simp [div_eq_mul_inv]

theorem small_band (R K : ℕ) (hR : 0<R) (hK : 0<K) :
    ∑ k ∈ Ico K (2*K), cost R k ≤ 1 / (2*(R:ℚ)) := by
  have pos : 0<2*R*K := by positivity
  have bound := sum_cost_le R (Ico K (2*K)) pos (by
    intro k hk he
    obtain ⟨hkK,_⟩ := mem_Ico.mp hk
    have ho := he.2.1
    have hq : 2*R*K ≤ candidate R k := by
      have h := Nat.mul_le_mul_left (2*R) hkK
      dsimp [candidate]
      omega
    exact hq.trans (by simpa only [obstruction,mul_one] using
      Nat.mul_le_mul_left (candidate R k) (show 1≤oddOrder R (candidate R k) from ho)))
  rw [Nat.card_Ico,show 2*K-K=K by omega] at bound
  convert! bound using 1
  push_cast
  field_simp

theorem order_fiber_bound {R J d : ℕ} (hR : 0<R) (hJ : 0<J) (hd : 0<d)
    (S : Finset ℕ) (hf : ∀ k ∈ S, J≤k ∧ eligible R k ∧ oddOrder R (candidate R k)=d) :
    ∑ k ∈ S, cost R k ≤ 1/(2*(J:ℚ)) := by
  classical
  have pos : 0<2*R*J*d := by positivity
  have mass := sum_cost_le R S pos (by
    intro k hk _
    obtain ⟨hjk,_,e⟩ := hf k hk
    rw [obstruction,e]
    apply Nat.mul_le_mul_right
    have h := Nat.mul_le_mul_left (2*R) hjk
    dsimp [candidate]
    omega)
  have sub : S.card ≤ (2^(R*d)+1).primeFactors.card := by
    apply Finset.card_le_card_of_injOn (candidate R) _ (candidate_injective hR).injOn
    intro k hk
    obtain ⟨_,el,e⟩ := hf k hk
    exact Nat.mem_primeFactors.mpr ⟨el.1, e ▸ el.2.2, Nat.succ_ne_zero _⟩
  have hc := sub.trans (prime_factor_count (Nat.mul_pos hR hd))
  calc
    _ ≤ (S.card : ℚ)/(2*R*J*d : ℕ) := mass
    _ ≤ ((R*d : ℕ):ℚ)/(2*R*J*d : ℕ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by push_cast; field_simp

/-- In the band R*U^2 ≤ k < 4*R*U^2, short orders are charged to the
prime divisors of 2^(R*d)+1 and long orders to the length of the band. -/
theorem far_band (R U : ℕ) (hR : 0<R) (hU : 0<U) :
    let J := R*U*U
    ∑ k ∈ Ico J (4*J), cost R k ≤ 2/((R:ℚ)*U) := by
  classical
  let J := R*U*U
  have hJ : 0<J := by dsimp [J]; positivity
  let S := Ico J (4*J)
  let ord (k : ℕ) := oddOrder R (candidate R k)
  let pr (k : ℕ) := eligible R k ∧ ord k ≤ U
  let A := S.filter pr
  let B := S.filter (fun k => ¬pr k)
  have fibers (k : ℕ) (hk : k ∈ A) : ord k ∈ Icc 1 U := by
    obtain ⟨_,e⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨e.1.2.1,e.2⟩
  have small : ∑ k ∈ A, cost R k ≤ (U:ℚ)/(2*J) := by
    rw [← Finset.sum_fiberwise_of_maps_to fibers (cost R)]
    calc
      _ ≤ ∑ _d ∈ Icc 1 U, (1/(2*(J:ℚ))) := by
        apply sum_le_sum
        intro d hd
        apply order_fiber_bound hR hJ (mem_Icc.mp hd).1
        intro k hk
        obtain ⟨hk,e⟩ := mem_filter.mp hk
        obtain ⟨hs,hel⟩ := mem_filter.mp hk
        exact ⟨(mem_Ico.mp hs).1,hel.1,e⟩
      _ = _ := by simp [div_eq_mul_inv]
  have large : ∑ k ∈ B, cost R k ≤ 3/((2:ℚ)*R*U) := by
    have pos : 0<2*R*J*U := by positivity
    have mass := sum_cost_le R B pos (by
      intro k hk hel
      obtain ⟨hs,hn⟩ := mem_filter.mp hk
      have ho : U ≤ ord k := by by_contra! hl; exact hn ⟨hel,hl.le⟩
      have jj := (mem_Ico.mp hs).1
      have hq : 2*R*J ≤ candidate R k := by
        have := Nat.mul_le_mul_left (2*R) jj
        dsimp [candidate]
        omega
      exact Nat.mul_le_mul hq ho)
    have hc : B.card ≤ 3*J := by
      have h := Finset.card_le_card (show B ⊆ S from filter_subset _ _)
      simpa only [S,Nat.card_Ico,show 4*J-J=3*J by omega] using h
    calc
      _ ≤ (B.card:ℚ)/(2*R*J*U : ℕ) := mass
      _ ≤ ((3*J : ℕ):ℚ)/(2*R*J*U : ℕ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by push_cast; field_simp
  change ∑ k ∈ S, cost R k ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S pr]
  calc
    _ ≤ (U:ℚ)/(2*J) + 3/((2:ℚ)*R*U) := add_le_add small large
    _ = _ := by dsimp [J]; push_cast; field_simp; ring

def bandStart (R j : ℕ) : ℕ := R*2^j*2^j

private theorem bandStart_pos {R : ℕ} (hR : 0<R) (j : ℕ) : 0<bandStart R j := by
  dsimp [bandStart]; positivity

private theorem bandStart_succ (R j : ℕ) : bandStart R (j+1) = 4*bandStart R j := by
  simp only [bandStart,pow_succ]; ring

private theorem increase (R : ℕ) : Monotone (bandStart R) := monotone_nat_of_le_succ (by
  intro j; rw [bandStart_succ]; omega)

def cap (R j : ℕ) : ℚ := 4/((R:ℚ)*2^j)

private theorem one_band {R : ℕ} (hR : 0<R) (j : ℕ) :
    ∑ k ∈ Ico (bandStart R j) (bandStart R (j+1)), cost R k ≤ cap R j-cap R (j+1) := by
  rw [bandStart_succ]
  have h := far_band R (2^j) hR (by positivity)
  calc
    _ ≤ 2/((R:ℚ)*((2^j : ℕ):ℚ)) := h
    _ = _ := by simp only [cap,Nat.cast_pow,Nat.cast_ofNat,pow_succ]; field_simp; ring

private theorem bands_telescope {R : ℕ} (hR : 0<R) (j len : ℕ) :
    ∑ k ∈ Ico (bandStart R j) (bandStart R (j+len)), cost R k ≤ cap R j-cap R (j+len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← Finset.sum_Ico_consecutive (cost R) (increase R (by omega : j≤j+len))
      (increase R (by omega : j+len≤j+(len+1)))]
    have h := add_le_add ih (one_band hR (j+len))
    rw [show (j+len)+1 = j+(len+1) by omega] at h
    exact h.trans_eq (by ring)

/-- An effective bound for all omitted indices, uniform in the endpoint. -/
theorem cost_tail {R : ℕ} (hR : 0<R) (j B : ℕ) :
    ∑ k ∈ Ico (bandStart R j) B, cost R k ≤ cap R j := by
  have big : B ≤ bandStart R (j+B) := by
    have h : B < 2^B := Nat.lt_two_pow_self
    have hl : 2^B ≤ 2^(j+B) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have hj : 1 ≤ R*2^(j+B) := Nat.mul_pos hR (by positivity)
    have z := Nat.mul_le_mul_right (2^(j+B)) hj
    dsimp [bandStart]
    omega
  have hsub : Ico (bandStart R j) B ⊆ Ico (bandStart R j) (bandStart R (j+B)) :=
    fun k hk => mem_Ico.mpr ⟨(mem_Ico.mp hk).1,lt_of_lt_of_le (mem_Ico.mp hk).2 big⟩
  have total := bands_telescope hR j B
  have positive : 0 ≤ cap R (j+B) := by dsimp [cap]; positivity
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => cost_nonneg R k)).trans (by linarith)

private theorem small_prefix {R : ℕ} (hR : 0<R) (r : ℕ) :
    ∑ k ∈ Ico 1 (2^r), cost R k ≤ (r:ℚ)/(2*R) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2^(r+1)=2*2^r by ring, ← Finset.sum_Ico_consecutive (cost R)
      (Nat.one_le_two_pow : 1≤2^r) (by omega : 2^r≤2*2^r)]
    have h := small_band R (2^r) hR (by positivity)
    push_cast
    rw [add_div]
    exact add_le_add ih h

theorem cost_prefix (r B : ℕ) :
    ∑ k ∈ Ico 1 B, cost (2^r) k ≤ ((r:ℚ)+8)/(2*(2:ℚ)^r) := by
  let R := 2^r
  have hR : 0<R := by dsimp [R]; positivity
  let K := max R B
  have h := cost_tail hR 0 K
  simp only [bandStart,cap,pow_zero,mul_one] at h
  have small := small_prefix hR r
  have sub : Ico 1 B ⊆ Ico 1 K :=
    fun k hk => mem_Ico.mpr ⟨(mem_Ico.mp hk).1,lt_of_lt_of_le (mem_Ico.mp hk).2 (le_max_right _ _)⟩
  change ∑ k ∈ Ico 1 B, cost R k ≤ _
  calc
    _ ≤ ∑ k ∈ Ico 1 K, cost R k := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => cost_nonneg R k)
    _ = (∑ k ∈ Ico 1 R, cost R k) + ∑ k ∈ Ico R K, cost R k :=
      (sum_Ico_consecutive (cost R) hR (le_max_left _ _)).symm
    _ ≤ (r:ℚ)/(2*R) + 4/(R:ℚ) := add_le_add small h
    _ = _ := by dsimp [R]; push_cast; field_simp; ring

noncomputable def badPrefix (r N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (excluded r)

/-- Covering by positive multiples gives a finite-sample union bound without
an endpoint error for any finite interval of candidate prime indices. -/
theorem cover_count {R N : ℕ} {A I : Finset ℕ} (positive : A ⊆ Ioc 0 N)
    (cover : ∀ m ∈ A, ∃ k ∈ I, eligible R k ∧ obstruction R k ∣ m) :
    (A.card : ℚ) ≤ N * ∑ k ∈ I, cost R k := by
  classical
  let S := I.filter (eligible R)
  let mult (k : ℕ) := (Ioc 0 N).filter (fun m => obstruction R k ∣ m)
  have included : A ⊆ S.biUnion mult := by
    intro m hm
    obtain ⟨k,hi,he,hd⟩ := cover m hm
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hi,he⟩,mem_filter.mpr ⟨positive hm,hd⟩⟩
  have natbound := (card_le_card included).trans (card_biUnion_le (s := S) (t := mult))
  calc
    (A.card : ℚ) ≤ ∑ k ∈ S, ((mult k).card : ℚ) := by exact_mod_cast natbound
    _ ≤ ∑ k ∈ S, (N:ℚ)*cost R k := by
      apply sum_le_sum
      intro k hk
      have h := (mem_filter.mp hk).2
      rw [cost, if_pos h]
      dsimp [mult]
      rw [Nat.Ioc_filter_dvd_card_eq_div,mul_one_div]
      exact Nat.cast_div_le
    _ ≤ ∑ k ∈ I, (N:ℚ)*cost R k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (cost_nonneg R k))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- For every N and level r, at most (r+8)N/2^(r+1) odd multipliers
up to N fail the full exponent/seed coprimality condition. -/
theorem uniform_exclusion_bound (r N : ℕ) :
    2^(r+1)*(badPrefix r N).card ≤ (r+8)*N := by
  classical
  have co : ((badPrefix r N).card:ℚ) ≤ N * ∑ k ∈ Ico 1 (N+1), cost (2^r) k := by
    apply cover_count (filter_subset _ _)
    intro m hm
    obtain ⟨hi,ex⟩ := mem_filter.mp hm
    obtain ⟨k,lo,km,he,hd⟩ := excluded_has_witness ex
    exact ⟨k,mem_Ico.mpr ⟨lo, by have := (mem_Ioc.mp hi).2; omega⟩,he,hd⟩
  have cb := co.trans (mul_le_mul_of_nonneg_left (cost_prefix r (N+1)) (Nat.cast_nonneg _))
  have hrat : (2:ℚ)^(r+1)*((badPrefix r N).card:ℚ) ≤ ((r:ℚ)+8)*N := by
    rw [←mul_div_assoc] at cb
    have hc := (le_div_iff₀ (by positivity : (0:ℚ)<2*2^r)).mp cb
    rw [pow_succ]
    linarith
  exact_mod_cast hrat

/- Finite samples and lower bounds -/

/-- Among the first N odd multipliers, this many fail at level r. -/
noncomputable def oddLoss (r N : ℕ) : ℕ := (badPrefix r (2*N)).card

theorem odd_sample_bound (r N : ℕ) : 2^r * oddLoss r N ≤ (r+8)*N := by
  have h := uniform_exclusion_bound r (2*N)
  rw [pow_succ,show 2^r*2*(badPrefix r (2*N)).card = 2*(2^r*oddLoss r N) by
    unfold oddLoss; ring, show (r+8)*(2*N) = 2*((r+8)*N) by ring] at h
  omega

private theorem high_level_growth {r : ℕ} (hr : 33≤r) : 200000000*(r+8)<2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

/-- At every unresolved high level, fewer than one in two hundred million
of the first N odd multipliers fail the full coprimality test, for every N>0. -/
theorem high_level_sample {r N : ℕ} (hr : 33≤r) (hN : 0<N) :
    200000000*oddLoss r N < N := by
  have growth := high_level_growth hr
  by_cases hz : oddLoss r N=0
  · simpa [hz] using hN
  have h := (Nat.mul_lt_mul_of_pos_right growth (Nat.pos_of_ne_zero hz)).trans_le (odd_sample_bound r N)
  rw [show 200000000*(r+8)*oddLoss r N=(r+8)*(200000000*oddLoss r N) by ring] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- A finite periodic sieve records only candidate indices below K. -/
def detected (r K m : ℕ) : Prop :=
  Odd m ∧ ∃ k ∈ Ico 1 K, eligible (2^r) k ∧ obstruction (2^r) k ∣ m

noncomputable def detectedPrefix (r K N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (detected r K)

theorem detected_is_excluded {r K m : ℕ} (h : detected r K m) : excluded r m := by
  obtain ⟨hm,k,_,he,hd⟩ := h
  let q := candidate (2^r) k
  let d := oddOrder (2^r) q
  have qdvd := (dvd_mul_right q d).trans hd
  have ddvd := (dvd_mul_left d q).trans hd
  obtain ⟨e,eqn⟩ := ddvd
  have heo := hm.of_dvd_nat (eqn ▸ dvd_mul_left e d)
  have lift : 2^(2^r*d)+1 ∣ 2^(2^r*m)+1 := by
    rw [eqn,←Nat.mul_assoc,pow_mul 2 (2^r*d) e]
    simpa using heo.nat_add_dvd_pow_add_pow (2^(2^r*d)) 1
  exact ⟨hm,Nat.not_coprime_of_dvd_of_dvd he.1.one_lt qdvd (he.2.2.trans lift)⟩

theorem detected_subset (r K N : ℕ) : detectedPrefix r K N ⊆ badPrefix r N := by
  classical
  intro m hm
  exact mem_filter.mpr ⟨(mem_filter.mp hm).1,detected_is_excluded (mem_filter.mp hm).2⟩

/-- The periodic approximation undercounts the failures. Its absolute
error in [1,N] is at most 4N/(2^r 2^j), uniformly for all N. -/
theorem finite_sieve_error (r j N : ℕ) :
    let K := bandStart (2^r) j
    ((badPrefix r N).card:ℚ) - ((detectedPrefix r K N).card:ℚ) ≤ (N:ℚ)*cap (2^r) j := by
  classical
  let R := 2^r
  let K := bandStart R j
  let A := badPrefix r N \ detectedPrefix r K N
  have ub : (A.card:ℚ) ≤ (N:ℚ)*∑ k ∈ Ico K (N+1), cost R k := by
    apply cover_count (fun m h => (mem_filter.mp (mem_sdiff.mp h).1).1)
    intro m hm
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hm
    obtain ⟨hi,ex⟩ := mem_filter.mp hb
    obtain ⟨k,hk,km,he,hd⟩ := excluded_has_witness ex
    have lower : K≤k := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hi,ex.1,k,mem_Ico.mpr ⟨hk,h⟩,he,hd⟩)
    exact ⟨k,mem_Ico.mpr ⟨lower,by have := (mem_Ioc.mp hi).2; omega⟩,he,hd⟩
  have eqc : A.card + (detectedPrefix r K N).card = (badPrefix r N).card :=
    card_sdiff_add_card_eq_card (detected_subset r K N)
  have eqr : (A.card:ℚ) + ((detectedPrefix r K N).card:ℚ) = ((badPrefix r N).card:ℚ) := by exact_mod_cast eqc
  change ((badPrefix r N).card:ℚ) - ((detectedPrefix r K N).card:ℚ) ≤ (N:ℚ)*cap R j
  rw [←eqr,add_sub_cancel_right]
  exact ub.trans (mul_le_mul_of_nonneg_left (cost_tail (by dsimp [R]; positivity) j (N+1)) (by positivity))

theorem excluded_odd_multiple {r b t : ℕ} (hb : excluded r b) (ht : Odd t) :
    excluded r (b*t) := by
  obtain ⟨p,hp,hpb,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb.2
  have lift : 2^(2^r*b)+1 ∣ 2^(2^r*(b*t))+1 := by
    rw [←Nat.mul_assoc,pow_mul 2 (2^r*b) t]
    simpa using ht.nat_add_dvd_pow_add_pow (2^(2^r*b)) 1
  exact ⟨hb.1.mul ht,Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hpb.trans (dvd_mul_right b t))
    (hps.trans lift)⟩

/-- One failure excludes at least floor(N/b) of the first N odd multipliers. -/
theorem multiple_lower_bound {r b : ℕ} (hb : excluded r b) (N : ℕ) :
    N/b ≤ oddLoss r N := by
  classical
  have hpos := hb.1.pos
  let f (i : ℕ) := b*(2*i+1)
  have inj : Function.Injective f := by
    intro i j eqn
    have h := Nat.eq_of_mul_eq_mul_left hpos eqn
    omega
  have sub (i : ℕ) (hi : i ∈ range (N/b)) : f i ∈ badPrefix r (2*N) := by
    have hc := mem_range.mp hi
    have upper : (i+1)*b ≤ N := (Nat.le_div_iff_mul_le hpos).mp hc
    have hlim : f i≤2*N := by dsimp [f]; nlinarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hpos (by omega),hlim⟩,
      excluded_odd_multiple hb (show Odd (2*i+1) from ⟨i,rfl⟩)⟩
  simpa only [card_range,oddLoss] using Finset.card_le_card_of_injOn f sub inj.injOn

theorem fermat_excluded (r : ℕ) : excluded r (2^(2^r)+1) := by
  let F := 2^(2^r)+1
  have hF : 1<F := by dsimp [F]; have := Nat.two_pow_pos (2^r); omega
  have h := dvd_pow_self 2 (by positivity : 2^r≠0)
  have oddF : Odd F := Nat.odd_iff.mpr (by dsimp [F]; omega)
  have hd : F ∣ 2^(2^r*F)+1 := by
    rw [pow_mul]
    simpa [F] using oddF.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  exact ⟨oddF,Nat.not_coprime_of_dvd_of_dvd hF dvd_rfl hd⟩

theorem fermat_lower_bound (r N : ℕ) :
    N/(2^(2^r)+1) ≤ oddLoss r N := multiple_lower_bound (fermat_excluded r) N

/- Periods and natural density -/

noncomputable def sievePeriod (r K : ℕ) : ℕ := by
  classical
  exact 2 * ∏ k ∈ (Ico 1 K).filter (eligible (2^r)), obstruction (2^r) k

theorem sievePeriod_pos (r K : ℕ) : 0<sievePeriod r K := by
  classical
  apply Nat.mul_pos (by decide)
  apply Finset.prod_pos
  intro k hk
  exact Nat.mul_pos (Nat.succ_pos _) (mem_filter.mp hk).2.2.1

theorem detected_periodic {r K a b : ℕ} (h : a ≡ b [MOD sievePeriod r K]) :
    detected r K a ↔ detected r K b := by
  classical
  have evenPeriod : 2 ∣ sievePeriod r K := dvd_mul_right 2 _
  have parity : Odd a ↔ Odd b := by
    simp only [Nat.odd_iff]; rw [show a%2=b%2 from h.of_dvd evenPeriod]
  refine and_congr parity ?_
  constructor <;> rintro ⟨k,hk,he,hd⟩ <;> refine ⟨k,hk,he,?_⟩
  · have dv := (Finset.dvd_prod_of_mem (obstruction (2^r)) (mem_filter.mpr ⟨hk,he⟩)).mul_left 2
    exact Nat.modEq_zero_iff_dvd.mp ((h.of_dvd dv).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · have dv := (Finset.dvd_prod_of_mem (obstruction (2^r)) (mem_filter.mpr ⟨hk,he⟩)).mul_left 2
    exact Nat.modEq_zero_iff_dvd.mp ((h.of_dvd dv).trans (Nat.modEq_zero_iff_dvd.mpr hd))

/-- The exact number detected in one period of the finite sieve. -/
noncomputable def periodHits (r K : ℕ) : ℕ := (detectedPrefix r K (sievePeriod r K)).card

private noncomputable def hit (r K i : ℕ) : ℕ := by
  classical
  exact if detected r K (i+1) then 1 else 0

private theorem hits_as_sum (r K N : ℕ) :
    (detectedPrefix r K N).card = ∑ i ∈ range N, hit r K i := by
  classical
  rw [show (∑ i ∈ range N, hit r K i) = ((range N).filter (fun i => detected r K (i+1))).card by
    simp only [hit,Finset.sum_boole,Nat.cast_id]]
  apply Finset.card_bij (fun m _ => m-1)
  · intro m hm
    obtain ⟨hi,h⟩ := mem_filter.mp hm
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [Nat.sub_add_cancel lo] using h⟩
  · intro a ha b hb e
    have pa := (mem_Ioc.mp (mem_filter.mp ha).1).1
    have pb := (mem_Ioc.mp (mem_filter.mp hb).1).1
    omega
  · intro i hi
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    exact ⟨i+1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,mem_range.mp hm⟩,h⟩,by omega⟩

private theorem sum_hits_le (r K : ℕ) (A : Finset ℕ) : ∑ i ∈ A, hit r K i ≤ A.card := by
  calc
    _ ≤ ∑ _i ∈ A, (1:ℕ) := by apply sum_le_sum; intro i _; unfold hit; split <;> omega
    _ = _ := by simp

theorem whole_periods (r K u : ℕ) :
    (detectedPrefix r K (u*sievePeriod r K)).card = u*periodHits r K := by
  classical
  let D := sievePeriod r K
  have shift (v i : ℕ) : hit r K (v*D+i)=hit r K i := by
    have h : v*D+i+1 ≡ i+1 [MOD D] := by
      rw [Nat.add_assoc]
      simp [Nat.ModEq]
    simp only [hit,detected_periodic h]
  rw [hits_as_sum]
  change ∑ i ∈ range (u*D), hit r K i = _
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp only [shift,←hits_as_sum]
    rw [Nat.succ_mul]
    rfl

/-- Since the finite exclusion set is periodic, at most one period is
truncated at either endpoint of the rational density comparison. -/
theorem periodic_discrepancy (r K N : ℕ) :
    let D := sievePeriod r K
    let c := periodHits r K
    let n := (detectedPrefix r K N).card
    n*D ≤ N*c+D^2 ∧ N*c ≤ n*D+D^2 := by
  classical
  let D := sievePeriod r K
  let c := periodHits r K
  let u := N/D
  let s := N%D
  have hD : 0<D := sievePeriod_pos _ _
  have hs : s ≤ D := (Nat.mod_lt _ hD).le
  have cut : u*D+s=N := Nat.div_add_mod' N D
  have hc : c ≤ D := by
    change (detectedPrefix r K D).card ≤ D
    rw [hits_as_sum]
    simpa using sum_hits_le r K (range D)
  let rem := ∑ i ∈ range s, hit r K (u*D+i)
  have hr : rem ≤ D := by
    refine le_trans ?_ hs
    calc
      _ ≤ ∑ _i ∈ range s, (1:ℕ) := by
        apply sum_le_sum; intro i _; unfold hit; split <;> omega
      _ = _ := by simp
  have count : (detectedPrefix r K N).card=u*c+rem := by
    rw [hits_as_sum,←cut,Finset.sum_range_add,←hits_as_sum,whole_periods]
  change _*D ≤ N*c+D^2 ∧ N*c ≤ _*D+D^2
  rw [count]
  constructor
  · calc
      (u*c+rem)*D = (u*D)*c + rem*D := by ring
      _ ≤ N*c+D*D := Nat.add_le_add (Nat.mul_le_mul_right c (by omega)) (Nat.mul_le_mul_right D hr)
      _ = _ := by ring
  · calc
      N*c = (u*D)*c+s*c := by rw [←cut]; ring
      _ ≤ (u*c+rem)*D+D*D := Nat.add_le_add (by nlinarith) (Nat.mul_le_mul hs hc)
      _ = _ := by ring

noncomputable def frequency (r N : ℕ) : ℝ := ((badPrefix r N).card:ℝ)/N

/-- A rational approximation to the limiting frequency, obtained by checking
one period of the finite sieve with K(r,j) candidate indices. -/
noncomputable def approximation (r j : ℕ) : ℚ :=
  let K := bandStart (2^r) j
  (periodHits r K : ℚ)/sievePeriod r K

theorem frequency_bracket (r j : ℕ) {N : ℕ} (hN : 0<N) :
    let D : ℝ := sievePeriod r (bandStart (2^r) j)
    (approximation r j:ℝ)-D/N ≤ frequency r N ∧
    frequency r N ≤ (approximation r j:ℝ)+D/N+4/((2:ℝ)^r*2^j) := by
  let K := bandStart (2^r) j
  let D := sievePeriod r K
  let c := periodHits r K
  let a := (detectedPrefix r K N).card
  let b := (badPrefix r N).card
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : (0:ℝ)<D := by exact_mod_cast sievePeriod_pos r K
  have hdis := periodic_discrepancy r K N
  have l : (N:ℝ)*c ≤ (a:ℝ)*D+(D:ℝ)^2 := by exact_mod_cast hdis.2
  have u : (a:ℝ)*D ≤ (N:ℝ)*c+(D:ℝ)^2 := by exact_mod_cast hdis.1
  have hab : (a:ℝ)≤b := by exact_mod_cast Finset.card_le_card (detected_subset r K N)
  have err : (b:ℝ)-a ≤ (N:ℝ)*(4/((2:ℝ)^r*2^j)) := by
    have h := finite_sieve_error r j N
    dsimp only [cap] at h
    push_cast at h
    have eqr : (b:ℚ)-(a:ℚ) ≤ (N:ℚ)*(4/((2:ℚ)^r*2^j)) := h
    have up : (((b:ℚ)-(a:ℚ):ℚ):ℝ) ≤ (((N:ℚ)*(4/((2:ℚ)^r*2^j)):ℚ):ℝ) :=
      Rat.cast_le.mpr eqr
    push_cast at up
    exact up
  have hi : (a:ℝ)/N ≤ (c:ℝ)/D+(D:ℝ)/N := by
    field_simp
    nlinarith
  have lo : (c:ℝ)/D-(D:ℝ)/N ≤ (a:ℝ)/N := by
    field_simp
    nlinarith
  have eb : (b:ℝ)/N ≤ (a:ℝ)/N + 4/((2:ℝ)^r*2^j) := by
    rw [← sub_le_iff_le_add',←sub_div]
    exact (div_le_iff₀ hn).mpr (by linarith)
  have rat : (approximation r j:ℝ) = (c:ℝ)/D := by simp [approximation,c,D,K]
  change (approximation r j:ℝ) - (D:ℝ)/N ≤ (b:ℝ)/N ∧
    (b:ℝ)/N ≤ (approximation r j:ℝ)+(D:ℝ)/N+_
  rw [rat]
  exact ⟨lo.trans (div_le_div_of_nonneg_right hab hn.le),by linarith⟩

theorem frequency_cauchy (r : ℕ) : CauchySeq (frequency r) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt ((16:ℝ)/ε)
  have hpow : (j:ℝ) < (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self : j<2^j)
  have hr : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have bigger : (2:ℝ)^j ≤ 2^r*2^j := by
    calc
      (2:ℝ)^j = 1*2^j := by ring
      _ ≤ 2^r*2^j := mul_le_mul_of_nonneg_right hr (by positivity)
  have hb := (div_lt_iff₀ hε).mp (hj.trans (hpow.trans_le bigger))
  have small : 4/((2:ℝ)^r*2^j) < ε/4 := by
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  let D := sievePeriod r (bandStart (2^r) j)
  obtain ⟨P,hP⟩ := exists_nat_gt ((4:ℝ)*D/ε)
  have boundary {n : ℕ} (hn : P+1≤n) : (D:ℝ)/n < ε/4 := by
    have pn : (P:ℝ)≤n := by exact_mod_cast (by omega : P≤n)
    have b := (div_lt_iff₀ hε).mp (hP.trans_le pn)
    apply (div_lt_div_iff₀ (by exact_mod_cast (by omega : 0<n)) (by norm_num)).mpr
    nlinarith
  refine ⟨P+1,?_⟩
  intro m hm n hn
  have em := frequency_bracket r j (N := m) (by omega)
  have en := frequency_bracket r j (N := n) (by omega)
  change _-(D:ℝ)/m ≤ _ ∧ _ ≤ _+(D:ℝ)/m+_ at em
  change _-(D:ℝ)/n ≤ _ ∧ _ ≤ _+(D:ℝ)/n+_ at en
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [em.1,em.2,en.1,en.2,boundary hm,boundary hn]

/-- The natural density exists at each fixed level. Its error after the
finite computation j is at most 4/(2^r*2^j). -/
theorem effective_natural_density (r : ℕ) :
    ∃ δ : ℝ, Tendsto (frequency r) atTop (𝓝 δ) ∧ ∀ j : ℕ,
      (approximation r j:ℝ) ≤ δ ∧ δ ≤ (approximation r j:ℝ)+4/((2:ℝ)^r*2^j) := by
  obtain ⟨δ,lim⟩ := cauchySeq_tendsto_of_complete (frequency_cauchy r)
  refine ⟨δ,lim,?_⟩
  intro j
  let D : ℝ := sievePeriod r (bandStart (2^r) j)
  let A : ℝ := approximation r j
  let e : ℝ := 4/((2:ℝ)^r*2^j)
  have zero : Tendsto (fun n : ℕ => D/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_nhds_zero_nat.const_mul D
  have lower : Tendsto (fun n : ℕ => A-D/n) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).sub zero
  have upper : Tendsto (fun n : ℕ => A+D/n+e) atTop (𝓝 (A+e)) := by
    simpa using ((tendsto_const_nhds (x := A)).add zero).add_const e
  constructor
  · apply le_of_tendsto_of_tendsto lower lim
    exact Filter.eventually_atTop.mpr ⟨1,fun n hn => (frequency_bracket r j hn).1⟩
  · apply le_of_tendsto_of_tendsto lim upper
    exact Filter.eventually_atTop.mpr ⟨1,fun n hn => (frequency_bracket r j hn).2⟩

/-- Counts relative to the first N positive odd multipliers. -/
noncomputable def oddFrequency (r N : ℕ) : ℝ := (oddLoss r N : ℝ)/N

/-- The odd-input density is positive, has effective finite periodic
approximations, and admits a lower bound from every individual failure. -/
theorem effective_odd_density (r : ℕ) :
    ∃ δ : ℝ, Tendsto (oddFrequency r) atTop (𝓝 δ) ∧
      (∀ j : ℕ, 2*(approximation r j:ℝ) ≤ δ ∧
        δ ≤ 2*(approximation r j:ℝ)+8/((2:ℝ)^r*2^j)) ∧
      δ ≤ ((r:ℝ)+8)/2^r ∧ ∀ b : ℕ, excluded r b → 1/(b:ℝ) ≤ δ := by
  obtain ⟨d,lim,ap⟩ := effective_natural_density r
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have reindex : (fun n : ℕ => 2*frequency r (2*n)) = oddFrequency r := by
    funext n
    simp only [frequency,oddFrequency,oddLoss,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have seq : Tendsto (oddFrequency r) atTop (𝓝 (2*d)) := by
    rw [←reindex]
    exact (lim.comp twice).const_mul 2
  refine ⟨2*d,seq,?_,?_,?_⟩
  · intro j
    obtain ⟨l,u⟩ := ap j
    constructor
    · linarith
    · calc
        2*d ≤ 2*((approximation r j:ℝ)+4/((2:ℝ)^r*2^j)) := by linarith
        _ = _ := by ring
  · apply le_of_tendsto seq
    apply Filter.eventually_atTop.mpr
    refine ⟨1,?_⟩
    intro N hN
    have z : (0:ℝ)<N := by exact_mod_cast hN
    have h : (2:ℝ)^r*(oddLoss r N:ℝ) ≤ ((r:ℝ)+8)*N := by exact_mod_cast odd_sample_bound r N
    exact (div_le_div_iff₀ z (by positivity)).mpr (by linarith)
  · intro b hb
    have pos := hb.1.pos
    have bz : (0:ℝ)<b := by exact_mod_cast pos
    have seqb : Tendsto (fun n : ℕ => b*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by
        dsimp
        simpa using Nat.mul_le_mul_right n (show 1≤b from pos)) tendsto_id
    apply ge_of_tendsto (seq.comp seqb)
    apply Filter.eventually_atTop.mpr
    refine ⟨1,?_⟩
    intro N hN
    have nz : (0:ℝ)<N := by exact_mod_cast hN
    have h : N ≤ oddLoss r (b*N) := by simpa [Nat.mul_div_cancel_left _ pos] using multiple_lower_bound hb (b*N)
    have up : (N:ℝ) ≤ oddLoss r (b*N) := by exact_mod_cast h
    change 1/(b:ℝ) ≤ (oddLoss r (b*N):ℝ)/(b*N:ℕ)
    rw [Nat.cast_mul]
    exact (div_le_div_iff₀ bz (mul_pos bz nz)).mpr (by nlinarith)

/-- There are at most u odd multiples of L in the first 2*L*u integers. -/
theorem odd_multiples_in_period {L : ℕ} (hL : 0<L) (u : ℕ) :
    ((Ioc 0 (2*L*u)).filter (fun m => Odd m ∧ L ∣ m)).card ≤ u := by
  classical
  let f (m : ℕ) := (m/L-1)/2
  let A := (Ioc 0 (2*L*u)).filter (fun m => Odd m ∧ L ∣ m)
  have form {m : ℕ} (hm : m ∈ A) : m = L*(2*(f m)+1) := by
    obtain ⟨_,oddm,t,et⟩ := mem_filter.mp hm
    have oddt := oddm.of_dvd_nat (show t ∣ m from et ▸ dvd_mul_left t L)
    have ep : m/L=t := by rw [et,Nat.mul_div_cancel_left t hL]
    dsimp only [f]
    rw [ep,et]
    obtain ⟨j,hj⟩ := oddt
    congr 1
    omega
  have sub (m : ℕ) (hm : m∈A) : f m ∈ range u := by
    have up := (mem_Ioc.mp (mem_filter.mp hm).1).2
    rw [form hm,show 2*L*u=L*(2*u) by ring] at up
    have := Nat.le_of_mul_le_mul_left up hL
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn f A := by
    intro a ha b hb h
    exact (form ha).trans (h ▸ (form hb).symm)
  simpa only [card_range,A] using card_le_card_of_injOn f sub inj

/-- In a full period an odd obstruction costs at most half as much among
all integers as a union bound which ignores parity. -/
theorem period_weight (r K : ℕ) :
    2*approximation r K ≤ ((r:ℚ)+8)/(2*(2:ℚ)^r) := by
  classical
  let R := 2^r
  let B := bandStart R K
  let J := Ico 1 B
  let S := J.filter (eligible R)
  let D := sievePeriod r B
  let A (k : ℕ) := (Ioc 0 D).filter (fun m => Odd m ∧ obstruction R k ∣ m)
  have pos : 0<D := sievePeriod_pos _ _
  have cover : detectedPrefix r B D ⊆ S.biUnion A := by
    intro m hm
    obtain ⟨inD,hm,k,hk,hel,hd⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,hel⟩,mem_filter.mpr ⟨inD,hm,hd⟩⟩
  have single (k : ℕ) (hk : k∈S) : 2*((A k).card:ℚ) ≤ (D:ℚ)*cost R k := by
    let L := obstruction R k
    have el := (mem_filter.mp hk).2
    have pl : 0<L := Nat.mul_pos (Nat.succ_pos _) el.2.1
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem (obstruction R) hk
    have dform : D=2*L*u := by dsimp only [D,sievePeriod]; change 2*(∏ i ∈ S, obstruction R i)=_; rw [hu]; ring
    have count : (A k).card ≤ u := by
      dsimp only [A]; rw [dform]; exact odd_multiples_in_period pl u
    rw [cost,if_pos el,←mul_div_assoc,mul_one]
    change 2*((A k).card:ℚ) ≤ (D:ℚ)/(L:ℚ)
    apply (le_div_iff₀ (by exact_mod_cast pl : (0:ℚ)<L)).mpr
    have bound : ((A k).card:ℚ) ≤ u := by exact_mod_cast count
    rw [dform]; push_cast
    exact (by nlinarith [mul_le_mul_of_nonneg_right bound (show (0:ℚ)≤L by positivity)])
  have covered : ((detectedPrefix r B D).card:ℚ) ≤ ∑ k ∈ S, ((A k).card:ℚ) := by
    exact_mod_cast (card_le_card cover).trans (card_biUnion_le (s := S) (t := A))
  have tot : 2*((detectedPrefix r B D).card:ℚ) ≤ (D:ℚ)*(((r:ℚ)+8)/(2*(2:ℚ)^r)) := by
    calc
      _ ≤ 2*∑ k ∈ S, ((A k).card:ℚ) := by linarith
      _ = ∑ k ∈ S, 2*((A k).card:ℚ) := mul_sum _ _ _
      _ ≤ ∑ k ∈ S, (D:ℚ)*cost R k := sum_le_sum single
      _ = (D:ℚ)*∑ k ∈ S, cost R k := (mul_sum _ _ _).symm
      _ ≤ (D:ℚ)*∑ k ∈ J, cost R k := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => cost_nonneg R i)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (cost_prefix r B) (by positivity)
  change 2*(((detectedPrefix r B D).card:ℚ)/D) ≤ _
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (by exact_mod_cast pos)).mpr (by linarith)

theorem odd_density_bounds (r : ℕ) :
    ∃ δ : ℝ, Tendsto (oddFrequency r) atTop (𝓝 δ) ∧
      (∀ b : ℕ, excluded r b → 1/(b:ℝ) ≤ δ) ∧
      δ ≤ ((r:ℝ)+8)/(2*(2:ℝ)^r) := by
  obtain ⟨δ,lim,approx,_,lower⟩ := effective_odd_density r
  refine ⟨δ,lim,lower,?_⟩
  let C := ((r:ℝ)+8)/(2*(2:ℝ)^r)
  change δ ≤ C
  by_contra! gap
  obtain ⟨j,hj⟩ := exists_nat_gt ((8:ℝ)/(δ-C))
  have hp : (j:ℝ) < 2^j := by exact_mod_cast (Nat.lt_two_pow_self : j<2^j)
  have hR : (1:ℝ)≤2^r := one_le_pow₀ (by norm_num)
  have big : (2:ℝ)^j ≤ 2^r*2^j := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (by positivity : (0:ℝ)≤2^j)
  have e : 8/((2:ℝ)^r*2^j) < δ-C := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ (sub_pos.mpr gap)).mp (hj.trans (hp.trans_le big))
    linarith
  have mass : 2*(approximation r j:ℝ) ≤ C := by
    have q := (Rat.cast_le (K := ℝ)).mpr (period_weight r j)
    push_cast at q
    exact q
  linarith [(approx j).2]

theorem high_level_odd_density {r : ℕ} (hr : 33≤r) :
    ∃ δ : ℝ, Tendsto (oddFrequency r) atTop (𝓝 δ) ∧ 0<δ ∧ δ<1/400000000 := by
  obtain ⟨δ,lim,lower,upper⟩ := odd_density_bounds r
  have positive := lower _ (fermat_excluded r)
  have growth : (200000000:ℝ)*((r:ℝ)+8)<2^r := by exact_mod_cast high_level_growth hr
  refine ⟨δ,lim,lt_of_lt_of_le (by positivity) positive,lt_of_le_of_lt upper ?_⟩
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith

end Erdos1052Sieve
