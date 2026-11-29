import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
Seven repeated odd primes in the three-free unitary-perfect family.

If n is unitary perfect and 3 does not divide n, at least seven distinct odd
primes p satisfy p^2 ∣ n. Thus n ≥ 2^125 (5·7·11·13·17·19·23)^2.
No assumption on a supplier, the exponent of 17 or the size of the primes is
needed for either theorem. The assigned 17-supplier family is a special case.

Write S for the repeated odd primes. In the forest of simple primes let q = 2m−1
be a leaf. Its half-successor m is smooth over {2} ∪ S. Each edge between
simple primes has quotient 2 or at least 8. This allows sharper rational
weights at the smallest primes. For a finite smooth set D closed under halving,
the omitted leaves m and their doubles are disjoint from D and from one another
by their residues modulo 3. Their reciprocal mass is therefore at most
(2/3) times the mass left in the Euler product after subtracting D.

The ordered-prime tree eliminates every S of size at most six. Each of its
309 terminal certificates accounts for all larger primes through a monotone
Euler bound. At a terminal line D is written as a sorted list. Its hexadecimal
bit mask checks closure under halving. The seven-bit fields of the trial
divisor table provide candidates for factoring 2m−1. The proof checks every
divisor it uses, and integer products and a common denominator certify the
rational inequality. The table and all estimates are checked in Lean.

For a = v₂(n), a+1 equals the number of odd prime divisors plus the sum of
v₂(q+1)−1 over odd-exponent primes q≡7 (mod 12). The two remaining hypotheses
bound those quantities separately in the assigned family of seven or more
repeated odd primes.

The path estimate and the lower bound a ≥ 125 use the merged work of
@adammcarter. The reciprocal Euler-product argument adapts smooth_recip
from @adammcarter's PR #2626, also reproduced in @Dugongue's 607-family
reduction. The supplier assumptions come from the merged parent reduction.
Credit for this contribution goes to @wtho704.
-/

namespace ThreeFreeSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step B_anti one_add_le_B two_mul_le)

/-- Along an edge between two simple primes congruent to one modulo three,
the quotient (p+1)/c is either 2 or at least 8. -/
theorem split_parent {p c : ℕ} (pp : p.Prime) (cp : c.Prime) (p3 : p%3=1)
    (c3 : c%3=1) (dv : c ∣ p+1) : p=2*c-1 ∨ 8*c ≤ p+1 := by
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by rintro rfl; norm_num at p3))
  have co := Nat.odd_iff.mp (cp.odd_of_ne_two (by rintro rfl; norm_num at c3))
  have h6 : c%6=1 := by omega
  obtain ⟨k,hk⟩ := dv
  have mod := congrArg (fun t : ℕ => t%6) hk
  change (p+1)%6=(c*k)%6 at mod
  rw [Nat.mul_mod,h6,one_mul,Nat.mod_mod] at mod
  by_cases h : k=2
  · left
    subst k
    omega
  · right
    have g : 8 ≤ k := by omega
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_left c g).trans_eq hk.symm

theorem path_weights :
  let w : ℕ → ℚ := fun (p : ℕ) => if p=7 then (64/51 : ℚ) else
    if p=13 then (56/51 : ℚ) else
    if p=19 then (320/291 : ℚ) else
    if p=31 then (256/243 : ℚ) else
    if p=37 then (304/291 : ℚ) else
    if p=43 then (176/171 : ℚ) else
    if p=61 then (248/243 : ℚ) else
    if p=67 then (272/267 : ℚ) else
    if p=73 then (296/291 : ℚ) else
    if p=103 then (416/411 : ℚ) else
    if p=109 then (88/87 : ℚ) else
    if p=127 then (512/507 : ℚ) else
    ((p:ℚ)+1)/(p-1)
  (∀ q : ℕ, q.Prime → q%3=1 →
     1+1/(q:ℚ) ≤ w q ∧ w q ≤ ((q:ℚ)+1)/(q-1)) ∧
  (∀ p c : ℕ, p.Prime → c.Prime → p%3=1 → c%3=1 → c ∣ p+1 →
     (1+1/(c:ℚ))*w p ≤ w c) := by
  intro w
  have regular {c : ℕ} (h : 128 ≤ c) : w c=((c:ℚ)+1)/(c-1) := by
    simp [w,show ∀ k < 128, c ≠ k from fun k hk => by omega]
  have hb (q : ℕ) (pq : q.Prime) (q3 : q%3=1) :
      1+1/(q:ℚ) ≤ w q ∧ w q ≤ ((q:ℚ)+1)/(q-1) := by
    by_cases small : q < 128
    · exact (by decide +kernel : ∀ c : Fin 128, c.val.Prime → c.val%3=1 →
        1+1/(c.val:ℚ) ≤ w c.val ∧ w c.val ≤ ((c.val:ℚ)+1)/(c.val-1)) ⟨q,small⟩ pq q3
    rw [regular (by omega)]
    exact ⟨one_add_le_B pq.two_le,le_rfl⟩
  refine ⟨hb,?_⟩
  intro p c pp cp p3 c3 dv
  by_cases small : c < 128
  · rcases split_parent pp cp p3 c3 dv with eq | far
    · subst p
      exact (by decide +kernel : ∀ c : Fin 128, c.val.Prime → c.val%3=1 → (2*c.val-1).Prime →
        (1+1/(c.val:ℚ))*w (2*c.val-1) ≤ w c.val) ⟨c,small⟩ cp c3 pp
    · have lower : 2 ≤ 8*c-1 := by have := cp.two_le; omega
      have est := B_anti lower (show 8*c-1 ≤ p by omega)
      apply (mul_le_mul_of_nonneg_left ((hb p pp p3).2.trans est) (by positivity : 0 ≤ 1+1/(c:ℚ))).trans
      exact (by decide +kernel : ∀ c : Fin 128, c.val.Prime → c.val%3=1 →
        (1+1/(c.val:ℚ))*((((8*c.val-1:ℕ):ℚ)+1)/(((8*c.val-1:ℕ):ℚ)-1)) ≤ w c.val)
        ⟨c,small⟩ cp c3
  · rw [regular (c:=c) (by omega)]
    have h2 := two_mul_le cp (by rintro rfl; norm_num at c3) pp (by rintro rfl; norm_num at p3) dv
    exact (mul_le_mul_of_nonneg_left (hb p pp p3).2 (by positivity : 0 ≤ 1+1/(c:ℚ))).trans
      (B_step cp.two_le h2)

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (kernel_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound factor_le_two)

/-- Collect half-successors of the terminal simple primes, after choosing one simple
successor at each available edge. Every prime dividing a half-successor lies in {2} ∪ S. -/
theorem half_leaves {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n)
    (w : ℕ → ℚ)
    (caps : ∀ q : ℕ, q.Prime → q%3=1 → 1+1/(q:ℚ) ≤ w q ∧ w q ≤ ((q:ℚ)+1)/(q-1))
    (step : ∀ p c : ℕ, p.Prime → c.Prime → p%3=1 → c%3=1 → c ∣ p+1 →
      (1+1/(c:ℚ))*w p ≤ w c) :
    ∃ U : Finset ℕ, (∀ m ∈ U, 1 < m ∧ (2*m-1).Prime ∧ (2*m-1)%3=1 ∧
        2*m-1 ∉ S ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=2 ∨ r ∈ S) ∧
      (2:ℚ) ≤ 1001/1000 * (∏ z ∈ S,(1+1/(z:ℚ)^2)) * ∏ m ∈ U,w (2*m-1) := by
  classical
  have hn := h.2.ne'
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ S)
  have hs (q : ℕ) (hq : q ∈ n.primeFactors) (h2 : q ≠ 2) (out : q ∉ S) : n.factorization q=1 := by
    have pq := Nat.prime_of_mem_primeFactors hq
    have hpos := fact_pos hq
    by_contra ne
    exact out ((hS q).mpr ⟨pq,h2,(pq.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ q ≠ 2 ∧ q%3=1 ∧ q ∉ S := by
    obtain ⟨er,out⟩ := mem_filter.mp hq
    obtain ⟨h2,mem⟩ := mem_erase.mp er
    exact ⟨Nat.prime_of_mem_primeFactors mem,h2,(branch_none h hS h3).2.2.1 q mem h2 (hs q mem h2 out),out⟩
  have repeated (z : ℕ) (hz : z ∈ S) : z ∈ n.primeFactors ∧ 2 ≤ n.factorization z := by
    obtain ⟨pr,_,dvd⟩ := (hS z).mp hz
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans dvd,hn⟩,
      (pr.pow_dvd_iff_le_factorization hn).mp dvd⟩
  have zeq : (n.primeFactors.erase 2).filter (fun q => q ∈ S) = S := by
    ext z
    exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr
      ⟨mem_erase.mpr ⟨((hS z).mp hz).2.1,(repeated z hz).1⟩,hz⟩⟩
  have eq := kernel_balance h (two_dvd_of_isUnitaryPerfect h) hs
  rw [zeq] at eq
  let K := ∏ z ∈ S,z^n.factorization z
  let J := ∏ z ∈ S,(1+z^n.factorization z)
  have Kpos : 0 < K := prod_pos (fun z hz => pow_pos ((hS z).mp hz).1.pos _)
  have Ksmooth (c : ℕ) (hc : c.Prime) (dvd : c ∣ K) : c ∈ S := by
    obtain ⟨z,hz,dv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp dvd
    have eqz := (Nat.prime_dvd_prime_iff_eq hc ((hS z).mp hz).1).mp (hc.dvd_of_dvd_pow dv)
    exact eqz ▸ hz
  obtain ⟨L,sub,leaf,envelope⟩ := master_gen
    (P:=P) (fun q hq => ⟨(hP q hq).1,(hP q hq).2.1⟩) Ksmooth Kpos eq w
    (fun q hq => caps q (hP q hq).1 (hP q hq).2.2.1)
    (fun p hp c hc dv _ _ => step p c (hP p hp).1 (hP c hc).1 (hP p hp).2.2.1 (hP c hc).2.2.1 dv)
  let U := L.image (fun q => (q+1)/2)
  have recov (q : ℕ) (hq : q ∈ L) : 2*((q+1)/2)-1=q := by
    obtain ⟨pq,h2,_⟩ := hP q (sub hq)
    have := Nat.odd_iff.mp (pq.odd_of_ne_two h2)
    omega
  have uq (m : ℕ) (hm : m ∈ U) : 1 < m ∧ (2*m-1).Prime ∧ (2*m-1)%3=1 ∧
        2*m-1 ∉ S ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=2 ∨ r ∈ S := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    rw [recov q hq]
    obtain ⟨pq,h2,q3,out⟩ := hP q (sub hq)
    have := pq.two_le
    refine ⟨by omega,pq,q3,out,?_⟩
    intro r pr dv
    apply or_iff_not_imp_left.mpr
    intro ne
    have even := Nat.odd_iff.mp (pq.odd_of_ne_two h2)
    have dr := dv.trans (show (q+1)/2 ∣ q+1 from ⟨2,by omega⟩)
    exact leaf q hq r pr ne dr
  have prodEq : (∏ m ∈ U,w (2*m-1)) = ∏ q ∈ L,w q := by
    dsimp only [U]
    rw [prod_image (fun p hp q hq eq => by have := recov p hp; have := recov q hq; omega)]
    exact prod_congr rfl (fun q hq => by rw [recov q hq])
  have rle : (J:ℚ)/K ≤ ∏ z ∈ S,(1+1/(z:ℚ)^2) := by
    dsimp only [J,K]
    push_cast
    rw [← prod_div_distrib]
    apply prod_le_prod (fun z hz => by positivity)
    intro z hz
    have pz := ((hS z).mp hz).1
    have nz : (z:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pz.ne_zero
    have zz : (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z = 1+1/(z:ℚ)^n.factorization z := by
      field_simp
      ring
    rw [zz]
    exact factor_le_two pz.one_lt.le (repeated z hz).2
  have two : 1+1/(2:ℚ)^n.factorization 2 ≤ 1001/1000 := by
    have v := lower_bound h hS h3
    rw [← Nat.factorization_def n Nat.prime_two] at v
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 10 ≤ n.factorization 2 by omega)
    norm_num at pow
    have iv := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1024) pow
    linarith
  have lp : 0 ≤ ∏ q ∈ L,w q := prod_nonneg fun q hq =>
    (show 0 ≤ 1+1/(q:ℚ) by positivity).trans (caps q (hP q (sub hq)).1 (hP q (sub hq)).2.2.1).1
  refine ⟨U,uq,?_⟩
  rw [prodEq]
  change (2:ℚ) ≤ (1+1/(2:ℚ)^n.factorization 2)*((J:ℚ)/K)*(∏ q ∈ L,w q) at envelope
  exact envelope.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul two rle (by positivity) (by norm_num)) lp)

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

-- The finite reciprocal Euler product follows the existing Erdos1052C7 proof.
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

theorem cutoff_prod {S K : Finset ℕ} (sub : K ⊆ S) {h : ℕ} (num : (S \ K).card ≤ h)
    (f : ℕ → ℚ) (pos : ∀ z ∈ S, 0 ≤ f z) {C : ℚ} (one : 1 ≤ C)
    (bound : ∀ z ∈ S \ K, f z ≤ C) :
    ∏ z ∈ S,f z ≤ (∏ z ∈ K,f z)*C^h := by
  have small : (∏ z ∈ S \ K,f z) ≤ C^((S \ K).card) := by
    simpa using (prod_le_prod (f:=f) (g:=fun _ => C) (fun z hz => pos z (mem_sdiff.mp hz).1) bound)
  rw [← prod_sdiff (f:=f) sub,mul_comm]
  exact mul_le_mul_of_nonneg_left (small.trans (pow_le_pow_right₀ one num)) (prod_nonneg fun z hz => pos z (sub hz))

/-- The smooth half-successors left after a finite cutoff occupy a single residue modulo three.
Doubling sends them to a disjoint residue and increases their measured reciprocal mass by half. -/
theorem twin_tail {S D T : Finset ℕ} (sp : ∀ z ∈ S, Nat.Prime z) (h2 : 2 ∉ S)
    (ts : ∀ m ∈ T, 0 < m ∧ m%3=1 ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=2 ∨ r ∈ S)
    (ds : ∀ m ∈ D, 0 < m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=2 ∨ r ∈ S)
    (half : ∀ m ∈ D, m%2=0 → m/2 ∈ D) (outside : Disjoint T D) :
    (∑ m ∈ T,1/(m:ℚ)) ≤ (2/3:ℚ)*(2*(∏ z ∈ S,((z:ℚ)/(z-1)))-(∑ m ∈ D,1/(m:ℚ))) := by
  classical
  let V := T.image (fun m => 2*m)
  have dis : Disjoint T V := by
    apply disjoint_left.mpr
    intro t ht htv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp htv
    have := (ts m hm).2.1
    have := (ts _ ht).2.1
    omega
  have vd : Disjoint V D := by
    apply disjoint_left.mpr
    intro t ht htd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    have halfmem := half _ htd (by omega)
    exact disjoint_left.mp outside hm (by simpa using halfmem)
  have good (m : ℕ) (hm : m ∈ (T ∪ V) ∪ D) :
      m ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ m → r ∈ insert 2 S := by
    rcases mem_union.mp hm with ht|hd
    · rcases mem_union.mp ht with ht|hv
      · exact ⟨(ts m ht).1.ne',fun r pr dv => mem_insert.mpr ((ts m ht).2.2 r pr dv)⟩
      · obtain ⟨t,mt,rfl⟩ := mem_image.mp hv
        refine ⟨Nat.mul_ne_zero (by decide) (ts t mt).1.ne',?_⟩
        intro r pr dv
        rcases pr.dvd_mul.mp dv with d2|dt
        · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d2))
        · exact mem_insert.mpr ((ts t mt).2.2 r pr dt)
    · exact ⟨(ds m hd).1.ne',fun r pr dv => mem_insert.mpr ((ds m hd).2 r pr dv)⟩
  have eu := smooth_recip (insert 2 S) (fun z hz => by
    rcases mem_insert.mp hz with rfl|old
    · exact Nat.prime_two
    · exact sp z old) _ good
  have vSum : (∑ m ∈ V,1/(m:ℚ))=(1/2:ℚ)*(∑ m ∈ T,1/(m:ℚ)) := by
    dsimp only [V]
    rw [sum_image (fun a _ b _ eq => by omega),mul_sum]
    apply sum_congr rfl
    intro i hi
    push_cast
    ring
  rw [sum_union (Finset.disjoint_union_left.mpr ⟨outside,vd⟩),sum_union dis,vSum,prod_insert h2] at eu
  rw [show ((2:ℕ):ℚ)/(((2:ℕ):ℚ)-1)=2 by norm_num] at eu
  linarith

theorem deficit_prod {T : Finset ℕ} (x v : ℕ → ℚ)
    (hx : ∀ m ∈ T, 0 ≤ x m ∧ x m ≤ 1) (hv : ∀ m ∈ T, 0 ≤ v m)
    (edge : ∀ m ∈ T, (1-x m)*v m ≤ 1) :
    (1-(∑ m ∈ T,x m))*(∏ m ∈ T,v m) ≤ 1 := by
  classical
  have bern (D : Finset ℕ) (hd : D ⊆ T) :
      1-(∑ m ∈ D,x m) ≤ ∏ m ∈ D,(1-x m) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert m D out ih =>
      have mt := hd (mem_insert_self m D)
      have st : D ⊆ T := fun z hz => hd (mem_insert_of_mem hz)
      have lower := mul_le_mul_of_nonneg_left (ih st) (sub_nonneg.mpr (hx m mt).2)
      rw [sum_insert out,prod_insert out]
      have pos := sum_nonneg (s:=D) (fun z hz => (hx z (st hz)).1)
      nlinarith [mul_nonneg (hx m mt).1 pos]
  apply (mul_le_mul_of_nonneg_right (bern T (Subset.refl _)) (prod_nonneg hv)).trans
  rw [← prod_mul_distrib]
  exact prod_le_one (fun m hm => mul_nonneg (sub_nonneg.mpr (hx m hm).2) (hv m hm)) edge

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

/-- A finite set of certified smooth half-successors is removed exactly. The remaining primes
are handled by the reciprocal Euler product and the disjoint doubling estimate. -/
theorem reject_pattern {S U : Finset ℕ} (w : ℕ → ℚ)
    (sp : ∀ z ∈ S, Nat.Prime z) (s2 : 2 ∉ S)
    (wcap : ∀ q : ℕ, q.Prime → q%3=1 → 1+1/(q:ℚ) ≤ w q ∧ w q ≤ ((q:ℚ)+1)/(q-1))
    (uq : ∀ m ∈ U, 1 < m ∧ (2*m-1).Prime ∧ (2*m-1)%3=1 ∧
        2*m-1 ∉ S ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=2 ∨ r ∈ S)
    (env : (2:ℚ) ≤ 1001/1000 * (∏ z ∈ S,(1+1/(z:ℚ)^2)) * ∏ m ∈ U,w (2*m-1))
    (K D : Finset ℕ) (u h : ℕ) (hu : 2 ≤ u)
    (sub : K ⊆ S) (enough : (S \ K).card ≤ h) (large : ∀ z ∈ S \ K,u ≤ z)
    (dd : ∀ m ∈ D, m ∣ (2*(∏ z ∈ K,z))^16 ∧ (m%2=0 → m/2 ∈ D))
    (certificate :
      1001/1000 * (∏ z ∈ K,(1+1/(z:ℚ)^2)) * (1+1/(u:ℚ)^2)^h *
        (∏ m ∈ D,if (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K then w (2*m-1) else 1) <
      2*(1-(2/3:ℚ)*(2*(∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h-(∑ m ∈ D,1/(m:ℚ))))) : False := by
  classical
  let T := U \ D
  let V := U ∩ D
  let Y : ℚ := (2/3)*(2*(∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h-(∑ m ∈ D,1/(m:ℚ)))
  let C : ℚ := 1001/1000 * (∏ z ∈ K,(1+1/(z:ℚ)^2)) * (1+1/(u:ℚ)^2)^h
  let fw (m : ℕ) : ℚ := if (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K then w (2*m-1) else 1
  change C*(∏ m ∈ D,fw m) < 2*(1-Y) at certificate
  have zp (z : ℕ) (hz : z ∈ S) : (2:ℚ) ≤ z := by exact_mod_cast (sp z hz).two_le
  have u2 : (2:ℚ) ≤ u := by exact_mod_cast hu
  have eBound : (∏ z ∈ S,((z:ℚ)/(z-1))) ≤ (∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h := by
    apply cutoff_prod sub enough (fun z : ℕ => (z:ℚ)/(z-1)) (fun z hz => div_nonneg (by positivity) (by linarith [zp z hz]))
    · rw [le_div_iff₀ (by linarith)]; linarith
    · intro z hz
      have uz : (u:ℚ) ≤ z := by exact_mod_cast large z hz
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have rBound : (∏ z ∈ S,(1+1/(z:ℚ)^2)) ≤ (∏ z ∈ K,(1+1/(z:ℚ)^2))*(1+1/(u:ℚ)^2)^h := by
    apply cutoff_prod sub enough (fun z : ℕ => 1+1/(z:ℚ)^2) (fun _ _ => by positivity)
      (le_add_of_nonneg_right (by positivity))
    intro z hz
    have uz : (u:ℚ) ≤ z := by exact_mod_cast large z hz
    have pp : 0 < (u:ℚ)^2 := by positivity
    exact add_le_add_right (one_div_le_one_div_of_le pp (by gcongr)) _
  have ts (m : ℕ) (hm : m ∈ T) := uq m (mem_sdiff.mp hm).1
  have dp : 0 < (∏ z ∈ K,z : ℕ) := prod_pos fun z hz => (sp z (sub hz)).pos
  have ds (m : ℕ) (hm : m ∈ D) : 0 < m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=2 ∨ r ∈ S := by
    have dv := (dd m hm).1
    refine ⟨Nat.pos_of_dvd_of_pos dv (pow_pos (by positivity) _),?_⟩
    intro r pr div
    rcases pr.dvd_mul.mp (pr.dvd_of_dvd_pow (div.trans dv)) with d2|dK
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d2)
    · obtain ⟨z,hz,dr⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp dK
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq pr (sp _ (sub hz))).mp dr) ▸ sub hz)
  have tMass := twin_tail sp s2 (fun m hm => by
    have h := ts m hm
    exact ⟨by omega,by omega,h.2.2.2.2⟩) ds (fun m hm => (dd m hm).2) (T:=T) Finset.sdiff_disjoint
  have mass : (∑ m ∈ T,1/(m:ℚ)) ≤ Y := by dsimp only [Y]; linarith
  have uOne (m : ℕ) (hm : m ∈ U) : 1 ≤ w (2*m-1) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/((2*m-1:ℕ):ℚ))).trans
        (wcap _ (uq m hm).2.1 (uq m hm).2.2.1).1
  have tpos : 0 < ∏ m ∈ T,w (2*m-1) := by
    apply lt_of_lt_of_le zero_lt_one
    exact one_le_prod fun m hm => uOne m (mem_sdiff.mp hm).1
  have debt := deficit_prod (T:=T) (fun m : ℕ => 1/(m:ℚ)) (fun m => w (2*m-1))
    (fun m hm => ⟨by positivity,by
      have h : (1:ℚ) < m := by exact_mod_cast (ts m hm).1
      rw [div_le_one (by linarith)]; linarith⟩)
    (fun m hm => (zero_le_one.trans (uOne m (mem_sdiff.mp hm).1))) (fun m hm => by
      have m1 : (1:ℚ) < m := by exact_mod_cast (ts m hm).1
      have inv : 1/(m:ℚ) ≤ 1 := (div_le_one (by linarith)).mpr m1.le
      have le := (wcap _ (ts m hm).2.1 (ts m hm).2.2.1).2
      apply (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr inv)).trans
      have cast : (((2*m-1 : ℕ):ℚ))=2*(m:ℚ)-1 := by
        rw [Nat.cast_sub (by have := (ts m hm).1; omega)]
        push_cast; rfl
      rw [cast]
      have ident : (1-1/(m:ℚ))*((2*(m:ℚ)-1+1)/(2*(m:ℚ)-1-1)) = 1 := by
        have m0 : (m:ℚ) ≠ 0 := by linarith
        have d0 : 2*(m:ℚ)-1-1 ≠ 0 := by linarith
        rw [show 1-1/(m:ℚ)=((m:ℚ)-1)/m by field_simp,div_mul_div_comm,div_eq_iff (mul_ne_zero m0 d0)]
        ring
      exact ident.le)
  have endTail : (1-Y)*(∏ m ∈ T,w (2*m-1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left mass 1) tpos.le).trans debt
  have sm (m : ℕ) (hm : m ∈ V) : fw m = w (2*m-1) := by
    obtain ⟨mu,_⟩ := mem_inter.mp hm
    exact if_pos ⟨(uq m mu).2.1,(uq m mu).2.2.1,fun h => (uq m mu).2.2.2.1 (sub h)⟩
  have fwOne (m : ℕ) : 1 ≤ fw m := by
    dsimp only [fw]; split
    · rename_i good
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1/((2*m-1:ℕ):ℚ))).trans (wcap _ good.1 good.2.1).1
    · rfl
  have small : (∏ m ∈ V,w (2*m-1)) ≤ ∏ m ∈ D,fw m := by
    rw [prod_congr rfl (fun m hm => (sm m hm).symm)]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun m _ => zero_le_one.trans (fwOne m))
      (fun m _ _ => fwOne m)
  have eq : U=T ∪ V := by dsimp only [T,V]; ext x; simp; tauto
  have dis : Disjoint T V := disjoint_left.mpr fun m ht hv => (mem_sdiff.mp ht).2 (mem_inter.mp hv).2
  rw [eq,prod_union dis] at env
  have total : (2:ℚ) ≤ (C*(∏ m ∈ D,fw m))*(∏ m ∈ T,w (2*m-1)) := by
    apply env.trans
    rw [show C=1001/1000*((∏ z ∈ K,(1+1/(z:ℚ)^2))*(1+1/(u:ℚ)^2)^h) by dsimp only [C]; ring]
    rw [mul_comm (∏ m ∈ T,_),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ tpos.le
    apply mul_le_mul (mul_le_mul_of_nonneg_left rBound (by norm_num)) small
      (prod_nonneg fun m hm => zero_le_one.trans (uOne m (mem_inter.mp hm).1)) (by positivity)
  have final := mul_lt_mul_of_pos_right certificate tpos
  nlinarith only [total,final,endTail]

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

/-- Evaluate the certificate with integer arithmetic. The common denominator A is
divisible by each m in the list. Trial division only needs to retain every prime. -/
theorem list_certificate (w : ℕ → ℚ) (W : ℕ → ℕ × ℕ)
    (ratio : ∀ q : ℕ, 2 ≤ q → 0 < (W q).2 ∧ (W q).2 ≤ (W q).1 ∧
      (q.Prime → q%3=1 → w q = ((W q).1:ℚ)/(W q).2))
    (trial : ℕ → List ℕ) (K : Finset ℕ) (D : List ℕ) (u h : ℕ)
    (kp : ∀ z ∈ K, z.Prime) :
    let A := (2*(∏ z ∈ K,z))^16
    let f := fun (m : ℕ) =>
      let q := 2*m-1
      if 2 ≤ q ∧ q%3=1 ∧ q ∉ K ∧
        (trial q).all (fun d => d ≤ 1 || q == d || q % d != 0) then W q else (1,1)
    D.IsChain (·<·) →
    (∀ m ∈ D, m%2=0 → m/2 ∈ D) →
    D.all (fun m => A % m == 0) = true →
    1001/1000 * (∏ z ∈ K,(1+1/(z:ℚ)^2)) * (1+1/(u:ℚ)^2)^h *
      (((D.map (fun m => (f m).1)).prod:ℕ):ℚ) / ((D.map (fun m => (f m).2)).prod:ℕ) <
      2*(1-(2/3:ℚ)*(2*(∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h-
        (((D.map (fun m => A / m)).sum:ℕ):ℚ)/A)) →
    (∀ m ∈ D.toFinset, m ∣ A ∧ (m%2=0 → m/2 ∈ D.toFinset)) ∧
    1001/1000 * (∏ z ∈ K,(1+1/(z:ℚ)^2)) * (1+1/(u:ℚ)^2)^h *
        (∏ m ∈ D.toFinset,if (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K then w (2*m-1) else 1) <
      2*(1-(2/3:ℚ)*(2*(∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h-(∑ m ∈ D.toFinset,1/(m:ℚ)))) := by
  intro A f order halves dvd cert
  have nd : D.Nodup := (List.isChain_iff_pairwise.mp order).imp (fun h => ne_of_lt h)
  have dv (m : ℕ) (hm : m ∈ D) : m ∣ A :=
    Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp dvd _ hm))
  have ds : ∀ m ∈ D.toFinset, m ∣ A ∧ (m%2=0 → m/2 ∈ D.toFinset) := by
    intro m hm
    have hD := List.mem_toFinset.mp hm
    exact ⟨dv m hD,fun he => List.mem_toFinset.mpr (halves m hD he)⟩
  refine ⟨ds,?_⟩
  have Apos : 0 < A := pow_pos (mul_pos (by decide) (prod_pos fun z hz => (kp z hz).pos)) _
  have hsum : (∑ m ∈ D.toFinset,1/(m:ℚ)) = (((D.map (fun m => A/m)).sum:ℕ):ℚ)/A := by
    rw [← List.sum_toFinset _ nd,eq_div_iff (by exact_mod_cast Apos.ne' : (A:ℚ) ≠ 0),Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm'
    have hm := List.mem_toFinset.mp hm'
    have mp := Nat.pos_of_dvd_of_pos (dv m hm) Apos
    have prod := Nat.div_mul_cancel (dv m hm)
    have eq : ((A/m:ℕ):ℚ) * (m:ℚ) = A := by exact_mod_cast prod
    field_simp [show (m:ℚ) ≠ 0 by exact_mod_cast mp.ne']
    linarith
  have passed (q : ℕ) (hp : q.Prime) :
      (trial q).all (fun d => d ≤ 1 || q == d || q % d != 0) = true := by
    apply List.all_eq_true.mpr
    intro d _
    by_cases d1 : d ≤ 1
    · simp [d1]
    by_cases eq : q = d
    · simp [eq]
    have d0 : q%d ≠ 0 := fun hz => eq ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by omega)).symm
    simp [d0]
  have props (m : ℕ) : 0 < (f m).2 ∧ (f m).2 ≤ (f m).1 := by
    dsimp only [f]
    split
    · rename_i a; exact ⟨(ratio _ a.1).1,(ratio _ a.1).2.1⟩
    · decide
  have each (m : ℕ) :
      (if (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K then w (2*m-1) else 1)
        ≤ ((f m).1:ℚ)/(f m).2 := by
    split
    · rename_i good
      have hf : f m = W (2*m-1) := if_pos ⟨good.1.two_le,good.2.1,good.2.2,passed _ good.1⟩
      rw [hf,(ratio _ good.1.two_le).2.2 good.1 good.2.1]
    · exact (one_le_div (by exact_mod_cast (props m).1)).mpr (by exact_mod_cast (props m).2)
  have prodId : (∏ m ∈ D.toFinset,((f m).1:ℚ)/(f m).2) =
      (((D.map (fun m => (f m).1)).prod:ℕ):ℚ)/((D.map (fun m => (f m).2)).prod:ℕ) := by
    rw [prod_div_distrib,← List.prod_toFinset _ nd,← List.prod_toFinset _ nd]
    push_cast
    rfl
  have hprod : (∏ m ∈ D.toFinset,if (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K then w (2*m-1) else 1)
      ≤ ∏ m ∈ D.toFinset,((f m).1:ℚ)/(f m).2 := by
    apply prod_le_prod _ (fun m _ => each m)
    intro m _
    split
    · rename_i good
      rw [(ratio _ good.1.two_le).2.2 good.1 good.2.1]
      positivity
    · norm_num
  rw [hsum]
  rw [prodId] at hprod
  rw [mul_div_assoc] at cert
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_lt cert

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

theorem ordered_list : ∀ D : List ℕ, (D.zipWith (fun a b => decide (a < b)) D.tail).all id = true →
    D.IsChain (·<·)
  | [] => by simp
  | [a] => by simp
  | a::b::t => by
    intro h
    have hh : a < b ∧ ((b::t).zipWith (fun a b => decide (a < b)) t).all id = true := by
      simpa only [List.tail_cons,List.zipWith_cons_cons,List.all_cons,id_eq,Bool.and_eq_true,decide_eq_true_eq] using h
    exact List.isChain_cons_cons.mpr ⟨hh.1,ordered_list (b::t) hh.2⟩

theorem mask_member (D : List ℕ) (x : ℕ) :
    ((D.map (fun m => 2^m)).foldr (· ||| ·) 0).testBit x = true ↔ x ∈ D := by
  induction D with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih]; tauto

theorem checked_halves {D : List ℕ} (M : ℕ)
    (mask : (D.map (fun m => 2^m)).foldr (· ||| ·) 0 = M)
    (closed : D.all (fun m => m%2 != 0 || M.testBit (m/2)) = true) :
    ∀ m ∈ D, m%2=0 → m/2 ∈ D := by
  intro m hm he
  apply (mask_member D _).mp
  rw [mask]
  simpa [he] using List.all_eq_true.mp closed _ hm
end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

/- Exhaustive decision tree for the ordered repeated primes. Each terminal line supplies
an exact cutoff, a smooth set and its binary membership table. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
theorem support_table (P : Finset ℕ → ℕ → Prop) :
  let W : ℕ → ℕ × ℕ := fun (q : ℕ) => if q=7 then (64,51) else if q=13 then (56,51) else if q=19 then (320,291) else if q=31 then (256,243) else if q=37 then (304,291) else if q=43 then (176,171) else if q=61 then (248,243) else if q=67 then (272,267) else if q=73 then (296,291) else if q=103 then (416,411) else if q=109 then (88,87) else if q=127 then (512,507) else (q+1,q-1)
  let trial : ℕ → List ℕ := (fun (q : ℕ) => [((0x78e2c2bd00443856a009800a1c00d3a140000f4c28bdb940051a4c0250a003975e14011761c280002c0050e000000a006871614b8000d429f7a000054a1c0470a44e800e145801a5c287c200985562c3800a34f80001403b160029d0e4c685010c0070a01a80001438d0164280221f28501257ab0a2c0000014007004429316343850000be70a1c00b3e146800e7428000a4585000000d0a5c3918614025001c2801b3de850e00e800a000072e1400b26002f10001485001c5800b1c0000e14f936a2c2875e0088500003800a000001a14980000028b0e000053a340070a94580001438022002809e1c00500029af0ad400d16170873e002808e003851a012800a1c89300145d90e342ab0000e857a2e1910a00380d615780161c2800001a850ea400b0a4cb8700140001a002cf0045585921c06d0a2c0470e14000000028716bc68500f43930a7c00b001400d2e002800e00585b2ac9870a75d80221438000942973e1c005164c0290a44000001468701242eb0000385279458d0a1c01fa6152800e2c2801a00005005c01d0aec380001402fce1c28b22009850e006800a0058700140003a4428d002c005001c03d0aa64970e14880013c287260178500343c30a0001100145d300002930e000053e2f2870a0148d0014380165c280001c0051a4400b0abc000001400700342e72e003858f8403b0a1c6a900161800e0029116012850000fb50a0038b3a140131a1c28056005850e00b800a340075214980007c2a50074685161dde50a5c8800e1400b92002876b0c00500003910a00ed9261404f4a2c2800e3708522000070a01e930014397000028b001c00500ed58d0a00580001548700002801a2c38500023800a1cf8016140110e00280005c00500006800aac3bd22145a9001c28db27c0050e2da930a440071a1400016002e10000005a61c88b0a000000e14043531c28700024855e4c3800a2cb8d7a1401d00002b50e000051a000070a0000b00143ab0034280001c5853a000000b646af00148872e00280009438516000530a1c0116a1400b0e00297004dd85007c5800a343800014000001c28026006850e440000a000079e1400d3e0028b00ac885001c0000b0c59d0e15ea50000287002c00500bc39f0a029801614680224c2800e0000556000070a000174a1438026002801a1c005002c0000a748cf5e14b87160028076a4385000068b0a1e38000149800e5c28d012400522000590a2c3b51a14000001c2af16454850e3529d0a0158726140007a002bb0000585001c0000a0278d0e140113a00287011c00516003800a00980221648b00342800e00f8500745870a446800014380a62c2804a1c00552008800a021802e14e871ad428b000038500000130a1c5808e140170e94280222c6853ea49c90a00380161400d001c2ab5e000050e4c0000a01a873a1459f010c2d30034005261d4800a000110e14680160028700755852e0038b0a00025001400076002bd0e0098500440070a2ce800014380007c280161c88586ac6800a00b8b0015787000028d260038500000000a1c0001a163bb0e002937a00005163404f0a00380001400b2e1c29f00bc0050e005800aa48870014000002c29700012851a1c0110ad4fab0e15d80263428700f4b85231c3800a00580001401300002a50e2c005005e4870a00000161439d1a00280001da8500000000a340293e145874a0028000003853a2c0000a1c017221400d0eac2800000005000000b0a443935214bb5001c2c900357850f0c8800a2c9877614680005c2801600e85001c00d0a4d28b0e1400000002871a00585007c3c70abc01d001400000442800e0000516006870a0003b861438b3e0028d3a1c0057a005800a000111a140075e2c28000d43854a3559f0a1c00000140290e0028b000000526440000a0038d2e14000001c2c3002c8850ef40000aac0071615a9752342910000985001c01d0a7c6800e145802200287004c005002c3800aed780561400016a42800e5c0050001e870a3488000143a50000293001c6852e740110a2c01f001400700bc280160038522000170a1c00b4a14e800e4c2806a34585000003d0a003800014680261c2a900000050e0000d0a94007001400b00002801a00005001c5bb0a000000e149802e2c28752ac0053e003800a4402f0014000000028b0e7400500008870a005801a1439f0000280001cb855635a800a00e93161400700002802200385005cf800a1c98d00145800e4429d4a014851a2c02b0a4c3800014880161c2b500000050ebc00b0a00687001400000942800000005001c0130a2d5800e14b801a74287160000500443800a3400b5e15280005c29f0e00585524ce870a00000001438d00002912e1c00516000000a00fa5001400722002af003438500a45800a1c00000146800e2c280007c9853a00b8d0a003800014000001c28b1a4c0050e014910a5c5873e1400000002ab262c005221c6800a000000e1400000002870044e8500003a90a000001a1459700002800e01285002c0070a0001d0014391164c280001c005000000b0a0000d221400726002a53a5c3851a7c0000a1c00000140130e3428016000052e008800a7438b00149803e1c28000005850e000170a0000700140001a002802200005161c01f0a34b800e1400b00442870000685000039d0a00013001488d002c2800e0000500000070a0099100143802e0028b001c00500000000a4c58000146870000297002c385004400d0a1c00016140000e002801a0088500000130a003800014580001c29100000050e2c6800a000070014000160028d0000005001c00b0a000000e14000000028700000050000000 : ℕ) >>> (7*(q/6)))%128])
  let ok (K : Finset ℕ) (D : List ℕ) (u h M : ℕ) : Prop :=
    let A := (2*(∏ z ∈ K,z))^16
    let f := fun (m : ℕ) =>
      let q := 2*m-1
      if 2 ≤ q ∧ q%3=1 ∧ q ∉ K ∧
        (trial q).all (fun d => d ≤ 1 || q == d || q % d != 0) then W q else (1,1)
    (D.zipWith (fun a b => decide (a < b)) D.tail).all id = true ∧
    (D.map (fun m => 2^m)).foldr (· ||| ·) 0 = M ∧
    D.all (fun m => m%2 != 0 || M.testBit (m/2)) = true ∧
    D.all (fun m => A % m == 0) = true ∧
    1001/1000 * (∏ z ∈ K,(1+1/(z:ℚ)^2)) * (1+1/(u:ℚ)^2)^h *
      (((D.map (fun m => (f m).1)).prod:ℕ):ℚ) / ((D.map (fun m => (f m).2)).prod:ℕ) <
      2*(1-(2/3:ℚ)*(2*(∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h-
        (((D.map (fun m => A / m)).sum:ℕ):ℚ)/A))
  (∀ K D u h M, 2 ≤ u → K.card + h = 6 → ok K D u h M → P K u) →
  (∀ (K : Finset ℕ) (u v : ℕ), (∀ z : Fin v, z.val.Prime → u ≤ z.val → z.val = u) →
    P (insert u K) v → P K v → P K u) → P ∅ 5 := by
  intro W trial ok leaf branch
  have case0 := leaf ({19,17,13,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,13,14,16,17,19,20,22,25,26,28,32,34,35,38,40,44,49,50,52,55,56,64,65,68,70,76,77,80,85,88,91,95,98,100,104,110,112,119,121,125,128,130,133,136,140,143,152,154,160,169,170,175,176,182,187,190,196,200,208,209,220,221,224,238,242,245,247,250,256,260,266,272,275,280,286,289,304,308,320,323,325,338,340,343,350,352,361,364,374,380,385,392,400,416,418] 23 0 0x5000101021040120140940029001100024109041104a4400130030110484186010500912522814114892130530196114d165b6db6 (by decide) (by decide) (by decide +kernel)
  have case1 := leaf ({17,13,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,13,14,16,17,20,22,25,26,28,32,34,35,40,44,49,50,52,55,56,64,65,68,70,77,80,85,88,91,98,100,104,110,112,119,121,125,128,130,136,140,143,154,160,169,170,175,176,182,187,196,200,208,220,221,224,238,242,245,250,256,260,272,275,280,286,289,308,320,325,338,340,343,350,352,364,374,385,392,400,416,425,440,442,448,455,476,484,490,500,512,520,539,544,550,560,572,578,595,605,616,625,637,640,650,676,680,686,700,704,715,728,748,770,784,800,832,833,845,847,850,875,880,884,896,910,935,952,968,980,1000,1001,1024,1040] 23 1 0x1000100000300001001000100008000004001001108000004a0030000000100010004000010000100080110004110000004012002010020080004100100410800010100100410100000810500020100010102004010014094002100100002410900110424400130010110084186010400910522814114092120530196110d16536db6 (by decide) (by decide) (by decide +kernel)
  have gap19 : ∀ z : Fin 23, z.val.Prime → 19 ≤ z.val → z.val = 19 := by decide +kernel
  have case3 := branch ({17,13,11,7,5} : Finset ℕ) 19 23 gap19 case0 case1
  have case4 := leaf ({19,13,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,13,14,16,19,20,22,25,26,28,32,35,38,40,44,49,50,52,55,56,64,65,70,76,77,80,88,91,95,98,100,104,110,112,121,125,128,130,133,140,143,152,154,160,169,175,176,182,190,196,200,208,209,220,224,242,245,247,250,256,260,266,275,280,286,304,308,320,325,338,343,350,352,361,364,380,385,392,400,416,418] 23 1 0x5000101021000120140840021001100004108041104a4000110030110404182010500902522014114890130430196114916596db6 (by decide) (by decide) (by decide +kernel)
  have case5 := leaf ({23,13,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,13,14,16,20,22,23,25,26,28,32,35,40,44,46,49,50,52,55,56,64,65,70,77,80,88,91,92,98,100,104,110,112,115,121,125,128,130,140,143,154,160,161,169,175,176,182,184,196,200,208,220,224,230,242,245,250,253,256,260,275,280,286,299,308,320,322,325,338,343,350,352,364,368,385,392,400,416] 29 1 0x100010102000110014084002500100800410800112424004110010110014182030400900522094114190120430196510916d16db6 (by decide) (by decide) (by decide +kernel)
  have case6 := leaf ({13,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,13,14,16,20,22,25,26,28,32,35,40,44,49,50,52,55,56,64,65,70,77,80,88,91,98,100,104,110,112,121,125,128,130,140,143,154,160,169,175,176,182,196,200,208,220,224,242,245,250,256,260,275,280,286,308,320,325,338,343,350,352,364,385,392,400,416,440,448,455,484,490,500,512,520,539,550,560,572,605,616,625,637,640,650,676,686,700,704,715,728,770,784,800,832,845,847,875,880,896,910,968,980,1000,1001,1024,1040] 29 2 0x1000100000300001001000000000000004001000108000000a0010000000100010004000000000100080110004010000004012002010020000000100100400800010100100410000000810100000100010102000010014084002100100000410800110424000110010110004182010400900522014114090120430196110916516db6 (by decide) (by decide) (by decide +kernel)
  have gap23 : ∀ z : Fin 29, z.val.Prime → 23 ≤ z.val → z.val = 23 := by decide +kernel
  have case8 := branch ({13,11,7,5} : Finset ℕ) 23 29 gap23 case5 case6
  have case9 := branch ({13,11,7,5} : Finset ℕ) 19 23 gap19 case4 case8
  have gap17 : ∀ z : Fin 19, z.val.Prime → 17 ≤ z.val → z.val = 17 := by decide +kernel
  have case11 := branch ({13,11,7,5} : Finset ℕ) 17 19 gap17 case3 case9
  have case12 := leaf ({19,17,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,17,19,20,22,25,28,32,34,35,38,40,44,49,50,55,56,64,68,70,76,77,80,85,88,95,98,100,110,112,119,121,125,128,133,136,140,152,154,160,170,175,176,187,190,196,200,209,220,224,238,242,245,250,256,266,272,275,280,289,304,308,320,323,340,343,350,352,361,374,380,385,392,400,418,425,440,448,475,476,484,490,500,512,532,539,544,550,560,578,595,605,608,616,625,640,646,665,680,686,700,704,722,748,760,770,784,800,833,836,847,850,875,880,896,931,935,950,952,968,980,1000,1024,1045,1064,1078,1088,1100,1120,1156,1190,1210,1216,1225,1232,1250,1280,1292,1309,1330,1331,1360,1372,1375,1400,1408,1444,1445,1463,1496,1520,1540,1568,1600,1615,1666,1672,1694,1700,1715,1750,1760,1792,1805,1862,1870,1900,1904,1925,1936,1960,2000,2023,2048,2057,2090,2125,2128,2156,2176,2200,2240,2261,2299,2312,2375,2380,2401,2420,2432,2450,2464,2500,2527,2560,2584,2618,2660,2662,2695] 23 1 0x80000000500000000004000000010000010000000080000010000000010004000100100002000010800000000000000100080000000020000100000000010000010000100000012000000004000000020100000080000100000000010000010020000110000000404000000000000020010000000100400000000800104000010400000000000080010000000100000010000100000100000000800030000000010100000090010000000c00002000100100000004000102010400004000000010000000010000100100400100002000010000010000100100014000880000000100010800000480120000000100010004010010000004000110004100020000410002010120080004000100410810000100100410180000010100020400010102104002014090000900110002010904010424400110020110480184010500112122814014812130510186114d125b4db6 (by decide) (by decide) (by decide +kernel)
  have case13 := leaf ({23,17,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,17,20,22,23,25,28,32,34,35,40,44,46,49,50,55,56,64,68,70,77,80,85,88,92,98,100,110,112,115,119,121,125,128,136,140,154,160,161,170,175,176,184,187,196,200,220,224,230,238,242,245,250,253,256,272,275,280,289,308,320,322,340,343,350,352,368,374,385,391,392,400,425,440,448,460,476,484,490,500,506,512,529,539,544,550,560,575,578,595,605,616,625,640,644,680,686,700,704,736,748,770,782,784,800,805,833,847,850,875,880,896,920,935,952,968,980,1000,1012,1024,1058,1078,1088,1100,1120,1127,1150,1156,1190,1210,1225,1232,1250,1265,1280,1288,1309,1331,1360,1372,1375,1400,1408,1445,1472,1496,1540,1564,1568,1600,1610,1666,1694,1700,1715,1750,1760,1771,1792,1840,1870,1904,1925,1936,1955,1960,2000,2023,2024,2048,2057,2116,2125,2156,2176,2200,2240,2254,2300,2312,2380,2401,2420,2450,2464,2500,2530,2560,2576,2618,2645,2662,2695] 29 1 0x80000000400020000004000000000100010000000400000010000000010004000000100002000010000000000000000100100000000000400100000000010000010000100000002010000000000000020100000180000100000000010800010020000100000000400000010000000000010000080100400000000800104000000400000000000004010000000110000010000000000100000100000020000000010100000090010000000800002000010100020004000102000400004000000010400000810000100100400004000000010010010000100100010000800100000100010800000480020000002100014004000010010000000110004100000000110002010020080004800100410802000104100410100010010100020000010182004100014090000500100002010900012424404110000110090184030400110122894014112120510186510d12d34db6 (by decide) (by decide) (by decide +kernel)
  have case14 := leaf ({29,17,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,17,20,22,25,28,29,32,34,35,40,44,49,50,55,56,58,64,68,70,77,80,85,88,98,100,110,112,116,119,121,125,128,136,140,145,154,160,170,175,176,187,196,200,203,220,224,232,238,242,245,250,256,272,275,280,289,290,308,319,320,340,343,350,352,374,385,392,400,406,425,440,448,464,476,484,490,493,500,512,539,544,550,560,578,580,595,605,616,625,638,640,680,686,700,704,725,748,770,784,800,812,833,841,847,850,875,880,896,928,935,952,968,980,986,1000,1015,1024] 31 1 0x10080010004100100010000810000000100010800000482020000100100010004000010000020000110004100000000014002010020080014000100410800000100102410100100010100020000410102004000014090000180100006010900010424410110000910080184010402110122914014012120510586110d32534db6 (by decide) (by decide) (by decide +kernel)
  have case15 := leaf ({31,17,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,17,20,22,25,28,31,32,34,35,40,44,49,50,55,56,62,64,68,70,77,80,85,88,98,100,110,112,119,121,124,125,128,136,140,154,155,160,170,175,176,187,196,200,217,220,224,238,242,245,248,250,256,272,275,280,289,308,310,320,340,341,343,350,352,374,385,392,400] 37 1 0x101020040000140b0000100500002010900010524400112000110080184010c00110132814014012120514186110d92534db6 (by decide) (by decide) (by decide +kernel)
  have case16 := leaf ({37,17,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,17,20,22,25,28,32,34,35,37,40,44,49,50,55,56,64,68,70,74,77,80,85,88,98,100,110,112,119,121,125,128,136,140,148,154,160,170,175,176,185,187,196,200,220,224,238,242,245,250,256,259,272,275,280,289,296,308,320,340,343,350,352,370,374,385,392,400,407,425,440,448,476,484,490,500,512,518,539,544,550,560,578,592,595,605,616,625,629,640,680,686,700,704,740,748,770,784,800,814,833,847,850,875,880,896,925,935,952,968,980,1000,1024,1036] 41 1 0x100100000100001001000100008020000001000108000004800200004001000100040000101000000001100041000000000100220100200900040001004108000041001004101000000101000200008101020044000140900001001001020109000904244001100001100a0184010410110122814014012124510186112d12534db6 (by decide) (by decide) (by decide +kernel)
  have case17 := leaf ({17,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,17,20,22,25,28,32,34,35,40,44,49,50,55,56,64,68,70,77,80,85,88,98,100,110,112,119,121,125,128,136,140,154,160,170,175,176,187,196,200,220,224,238,242,245,250,256,272,275,280,289,308,320,340,343,350,352,374,385,392,400,425,440,448,476,484,490,500,512,539,544,550,560,578,595,605,616,625,640,680,686,700,704,748,770,784,800,833,847,850,875,880,896,935,952,968,980,1000,1024,1078,1088,1100,1120,1156,1190,1210,1225,1232,1250,1280,1309,1331,1360,1372,1375,1400,1408,1445,1496,1540,1568,1600,1666,1694,1700,1715,1750,1760,1792,1870,1904,1925,1936,1960,2000,2023,2048,2057,2125,2156,2176,2200,2240,2312,2380,2401,2420,2450,2464,2500,2560,2618,2662,2695] 41 2 0x80000000400000000004000000000000010000000000000010000000010004000000100002000010000000000000000100000000000000000100000000010000010000100000002000000000000000020100000080000100000000010000010020000100000000400000000000000000010000000100400000000800104000000400000000000000010000000100000010000000000100000000000020000000010100000090010000000800002000000100000004000102000400004000000010000000010000100100400000000000010000010000100100010000800000000100010800000480020000000100010004000010000000000110004100000000010002010020080004000100410800000100100410100000010100020000010102004000014090000100100002010900010424400110000110080184010400110122814014012120510186110d12534db6 (by decide) (by decide) (by decide +kernel)
  have gap37 : ∀ z : Fin 41, z.val.Prime → 37 ≤ z.val → z.val = 37 := by decide +kernel
  have case19 := branch ({17,11,7,5} : Finset ℕ) 37 41 gap37 case16 case17
  have gap31 : ∀ z : Fin 37, z.val.Prime → 31 ≤ z.val → z.val = 31 := by decide +kernel
  have case21 := branch ({17,11,7,5} : Finset ℕ) 31 37 gap31 case15 case19
  have gap29 : ∀ z : Fin 31, z.val.Prime → 29 ≤ z.val → z.val = 29 := by decide +kernel
  have case23 := branch ({17,11,7,5} : Finset ℕ) 29 31 gap29 case14 case21
  have case24 := branch ({17,11,7,5} : Finset ℕ) 23 29 gap23 case13 case23
  have case25 := branch ({17,11,7,5} : Finset ℕ) 19 23 gap19 case12 case24
  have case26 := leaf ({23,19,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,19,20,22,23,25,28,32,35,38,40,44,46,49,50,55,56,64,70,76,77,80,88,92,95,98,100,110,112,115,121,125,128,133,140,152,154,160,161,175,176,184,190,196,200,209,220,224,230,242,245,250,253,256,266,275,280,304,308,320,322,343,350,352,361,368,380,385,392,400,418] 29 1 0x400010102100102014080000500110000010804012424004110020110410180030500102122094014910130410186514912d94db6 (by decide) (by decide) (by decide +kernel)
  have case27 := leaf ({19,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,19,20,22,25,28,32,35,38,40,44,49,50,55,56,64,70,76,77,80,88,95,98,100,110,112,121,125,128,133,140,152,154,160,175,176,190,196,200,209,220,224,242,245,250,256,266,275,280,304,308,320,343,350,352,361,380,385,392,400,418,440,448,475,484,490,500,512,532,539,550,560,605,608,616,625,640,665,686,700,704,722,760,770,784,800,836,847,875,880,896,931,950,968,980,1000,1024,1045,1064,1078,1100,1120,1210,1216,1225,1232,1250,1280,1330,1331,1372,1375,1400,1408,1444,1463,1520,1540,1568,1600,1672,1694,1715,1750,1760,1792,1805,1862,1900,1925,1936,1960,2000,2048,2090,2128,2156,2200,2240,2299,2375,2401,2420,2432,2450,2464,2500,2527,2560,2660,2662,2695] 29 2 0x80000000500000000000000000000000010000000080000010000000010004000100100002000000800000000000000000080000000000000100000000010000000000100000010000000004000000000100000000000100000000010000010020000010000000004000000000000020010000000100400000000800004000010000000000000000010000000100000010000100000000000000800010000000010100000090000000000c00000000000100000004000102010400000000000000000000010000100000400100002000010000010000100100004000080000000100010800000080100000000100010004010000000004000110004000020000010002010120000000000100400810000100100410080000010100000400010102100002014080000100110000010804010424000110020110400180010500102122014014810130410186114912594db6 (by decide) (by decide) (by decide +kernel)
  have case28 := branch ({19,11,7,5} : Finset ℕ) 23 29 gap23 case26 case27
  have case29 := leaf ({29,23,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,23,25,28,29,32,35,40,44,46,49,50,55,56,58,64,70,77,80,88,92,98,100,110,112,115,116,121,125,128,140,145,154,160,161,175,176,184,196,200,203,220,224,230,232,242,245,250,253,256,275,280,290,308,319,320,322,343,350,352,368,385,392,400,406,440,448,460,464,484,490,500,506,512,529,539,550,560,575,580,605,616,625,638,640,644,667,686,700,704,725,736,770,784,800,805,812,841,847,875,880,896,920,928,968,980,1000,1012,1015,1024] 31 1 0x10090010000100100000000010100000100010800000082000000102100010004000000010020000110004000080000114002010020000010800100400802000104100410000110010100000000410102000100014080000580100004010800012424014110000910010180030402100122194014110120410586510932d14db6 (by decide) (by decide) (by decide +kernel)
  have case30 := leaf ({31,23,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,23,25,28,31,32,35,40,44,46,49,50,55,56,62,64,70,77,80,88,92,98,100,110,112,115,121,124,125,128,140,154,155,160,161,175,176,184,196,200,217,220,224,230,242,245,248,250,253,256,275,280,308,310,320,322,341,343,350,352,368,385,392,400] 37 1 0x101020001000140a0000500500000010800012524004112000110010180030c00100132094014110120414186510992d14db6 (by decide) (by decide) (by decide +kernel)
  have case31 := leaf ({23,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,23,25,28,32,35,40,44,46,49,50,55,56,64,70,77,80,88,92,98,100,110,112,115,121,125,128,140,154,160,161,175,176,184,196,200,220,224,230,242,245,250,253,256,275,280,308,320,322,343,350,352,368,385,392,400,440,448,460,484,490,500,506,512,529,539,550,560,575,605,616,625,640,644,686,700,704,736,770,784,800,805,847,875,880,896,920,968,980,1000,1012,1024,1058,1078,1100,1120,1127,1150,1210,1225,1232,1250,1265,1280,1288,1331,1372,1375,1400,1408,1472,1540,1568,1600,1610,1694,1715,1750,1760,1771,1792,1840,1925,1936,1960,2000,2024,2048,2116,2156,2200,2240,2254,2300,2401,2420,2450,2464,2500,2530,2560,2576,2645,2662,2695] 37 2 0x80000000400020000000000000000100010000000400000010000000010004000000100002000000000000000000000000100000000000400100000000010000000000100000000010000000000000000100000100000100000000010000010020000000000000000000010000000000010000080100400000000800004000000000000000000004010000000100000010000000000000000100000000000000010100000090000000000800000000010100020004000102000400000000000000400000810000100000400004000000010010010000100100000000000100000100010800000080000000002100010004000000010000000110004000000000110002010020000000800100400802000104100410000010010100000000010102000100014080000500100000010800012424004110000110010180030400100122094014110120410186510912d14db6 (by decide) (by decide) (by decide +kernel)
  have case32 := branch ({23,11,7,5} : Finset ℕ) 31 37 gap31 case30 case31
  have case33 := branch ({23,11,7,5} : Finset ℕ) 29 31 gap29 case29 case32
  have case34 := leaf ({29,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,25,28,29,32,35,40,44,49,50,55,56,58,64,70,77,80,88,98,100,110,112,116,121,125,128,140,145,154,160,175,176,196,200,203,220,224,232,242,245,250,256,275,280,290,308,319,320,343,350,352,385,392,400,406,440,448,464,484,490,500,512,539,550,560,580,605,616,625,638,640,686,700,704,725,770,784,800,812,841,847,875,880,896,928,968,980,1000,1015,1024,1078,1100,1120,1160,1210,1225,1232,1250,1276,1280,1331,1372,1375,1400,1408,1421,1450,1540,1568,1595,1600,1624,1682,1694,1715,1750,1760,1792,1856,1925,1936,1960,2000,2030,2048,2156,2200,2233,2240,2320,2401,2420,2450,2464,2500,2552,2560,2662,2695] 31 2 0x80000000400000000000000000000000010100000000000010000000010004000000100002000000000000000000010000000000000000000102000000010000000000100000000000000000000000000100004000000100000000010000010020000000000000000100000000000000010000000100400000000800004004000000000000010000010800000100000010000000000000000000000400000020010100000090000000000800000000000110000004000102000400000000000100000000010000100000400000000000010080010000100100000000010000000100010800000082000000100100010004000000000020000110004000000000014002010020000010000100400800000100100410000100010100000000410102000000014080000180100004010800010424010110000910000180010402100122114014010120410586110932514db6 (by decide) (by decide) (by decide +kernel)
  have case35 := leaf ({31,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,25,28,31,32,35,40,44,49,50,55,56,62,64,70,77,80,88,98,100,110,112,121,124,125,128,140,154,155,160,175,176,196,200,217,220,224,242,245,248,250,256,275,280,308,310,320,341,343,350,352,385,392,400] 37 2 0x101020000000140a0000100500000010800010524000112000110000180010c00100132014014010120414186110992514db6 (by decide) (by decide) (by decide +kernel)
  have case36 := leaf ({37,11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,25,28,32,35,37,40,44,49,50,55,56,64,70,74,77,80,88,98,100,110,112,121,125,128,140,148,154,160,175,176,185,196,200,220,224,242,245,250,256,259,275,280,296,308,320,343,350,352,370,385,392,400,407,440,448,484,490,500,512,518,539,550,560,592,605,616,625,640,686,700,704,740,770,784,800,814,847,875,880,896,925,968,980,1000,1024,1036] 41 2 0x10010000010000100100000000002000000100010800000080000000400100010004000000100000000110004000000000010002010020010000000100400800004100100410000000010100000000810102000400014080000100100100010800090424000110000110020180010410100122014014010124410186112912514db6 (by decide) (by decide) (by decide +kernel)
  have case37 := leaf ({11,7,5} : Finset ℕ) [1,2,4,5,7,8,10,11,14,16,20,22,25,28,32,35,40,44,49,50,55,56,64,70,77,80,88,98,100,110,112,121,125,128,140,154,160,175,176,196,200,220,224,242,245,250,256,275,280,308,320,343,350,352,385,392,400,440,448,484,490,500,512,539,550,560,605,616,625,640,686,700,704,770,784,800,847,875,880,896,968,980,1000,1024,1078,1100,1120,1210,1225,1232,1250,1280,1331,1372,1375,1400,1408,1540,1568,1600,1694,1715,1750,1760,1792,1925,1936,1960,2000,2048,2156,2200,2240,2401,2420,2450,2464,2500,2560,2662,2695] 41 3 0x80000000400000000000000000000000010000000000000010000000010004000000100002000000000000000000000000000000000000000100000000010000000000100000000000000000000000000100000000000100000000010000010020000000000000000000000000000000010000000100400000000800004000000000000000000000010000000100000010000000000000000000000000000000010100000090000000000800000000000100000004000102000400000000000000000000010000100000400000000000010000010000100100000000000000000100010800000080000000000100010004000000000000000110004000000000010002010020000000000100400800000100100410000000010100000000010102000000014080000100100000010800010424000110000110000180010400100122014014010120410186110912514db6 (by decide) (by decide) (by decide +kernel)
  have case38 := branch ({11,7,5} : Finset ℕ) 37 41 gap37 case36 case37
  have case39 := branch ({11,7,5} : Finset ℕ) 31 37 gap31 case35 case38
  have case40 := branch ({11,7,5} : Finset ℕ) 29 31 gap29 case34 case39
  have case41 := branch ({11,7,5} : Finset ℕ) 23 29 gap23 case33 case40
  have case42 := branch ({11,7,5} : Finset ℕ) 19 23 gap19 case28 case41
  have case43 := branch ({11,7,5} : Finset ℕ) 17 19 gap17 case25 case42
  have gap13 : ∀ z : Fin 17, z.val.Prime → 13 ≤ z.val → z.val = 13 := by decide +kernel
  have case45 := branch ({11,7,5} : Finset ℕ) 13 17 gap13 case11 case43
  have case46 := leaf ({19,17,13,7,5} : Finset ℕ) [1,2,4,5,7,8,10,13,14,16,17,19,20,25,26,28,32,34,35,38,40,49,50,52,56,64,65,68,70,76,80,85,91,95,98,100,104,112,119,125,128,130,133,136,140,152,160] 23 1 0x10100112520810114882110530116014d161b65b6 (by decide) (by decide) (by decide +kernel)
  have case47 := leaf ({17,13,7,5} : Finset ℕ) [1,2,4,5,7,8,10,13,14,16,17,20,25,26,28,32,34,35,40,49,50,52,56,64,65,68,70,80,85,91,98,100,104,112,119,125,128,130,136,140,160,169,170,175,182,196,200,208,221,224,238,245,250,256,260,272,280,289,320,325,338,340,343,350,364,392,400,416,425,442,448,455,476,490,500,512,520,544,560,578,595,625,637,640,650,676,680,686,700,728,784,800,832,833,845,850,875,884,896,910,952,980,1000,1024,1040] 23 2 0x100010000010000100000010000000000400100100800000420030000000100010000000000000100000010004110000004012002000000080004000100010000010100100400100000810400020100010100000010004094002100000002010100110420400120010110004086010000110520810114082100530116010d161365b6 (by decide) (by decide) (by decide +kernel)
  have case48 := branch ({17,13,7,5} : Finset ℕ) 19 23 gap19 case46 case47
  have case49 := leaf ({19,13,7,5} : Finset ℕ) [1,2,4,5,7,8,10,13,14,16,19,20,25,26,28,32,35,38,40,49,50,52,56,64,65,70,76,80,91,95,98,100,104,112,125,128,130,133,140,152,160,169,175,182,190,196,200,208,224,245,247,250,256,260,266,280,304,320,325,338,343,350,361,364,380,392,400,416] 23 2 0x1000101001000120040840021000100000100041104a00001000101104040820101001025200101148801104301160149161965b6 (by decide) (by decide) (by decide +kernel)
  have case50 := leaf ({23,13,7,5} : Finset ℕ) [1,2,4,5,7,8,10,13,14,16,20,23,25,26,28,32,35,40,46,49,50,52,56,64,65,70,80,91,92,98,100,104,112,115,125,128,130,140,160,161,169,175,182,184,196,200,208,224,230,245,250,256,260,280,299,320,322,325,338,343,350,364,368,392,400,416] 29 2 0x1000101000001100040840025000008000100001104200041000101100140820300001005200901141801004301164109169165b6 (by decide) (by decide) (by decide +kernel)
  have case51 := leaf ({13,7,5} : Finset ℕ) [1,2,4,5,7,8,10,13,14,16,20,25,26,28,32,35,40,49,50,52,56,64,65,70,80,91,98,100,104,112,125,128,130,140,160,169,175,182,196,200,208,224,245,250,256,260,280,320,325,338,343,350,364,392,400,416] 29 3 0x1000101000000100040840021000000000100001104200001000101100040820100001005200101140801004301160109161165b6 (by decide) (by decide) (by decide +kernel)
  have case52 := branch ({13,7,5} : Finset ℕ) 23 29 gap23 case50 case51
  have case53 := branch ({13,7,5} : Finset ℕ) 19 23 gap19 case49 case52
  have case54 := branch ({13,7,5} : Finset ℕ) 17 19 gap17 case48 case53
  have case55 := leaf ({19,17,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,17,19,20,25,28,32,34,35,38,40,49,50,56,64,68,70,76,80,85,95,98,100,112,119,125,128,133,136,140,152,160,170,175,190,196,200,224,238,245,250,256,266,272,280,289,304,320,323,340,343,350,361,380,392,400,425,448,475,476,490,500,512,532,544,560,578,595,608,625,640,646,665,680,686,700,722,760,784,800,833,850,875,896,931,950,952,980,1000,1024,1064,1088,1120,1156,1190,1216,1225,1250,1280,1292,1330,1360,1372,1400,1444,1445,1520,1568,1600,1615,1666,1700,1715,1750,1792,1805,1862,1900,1904,1960,2000,2023,2048,2125,2128,2176,2240,2261,2312,2375,2380,2401,2432,2450,2500,2527,2560,2584,2660] 23 2 0x100000000000000000010000010000000080000010000000000004000100000002000010800000000000000100000000000020000100000000000000010000000000012000000000000000000100000080000100000000010000000000000110000000004000000000000020010000000000400000000800100000000400000000000080010000000100000000000100000000000000000030000000000100000010010000000400000000100100000004000002010000004000000010000000010000000100000100000000010000010000100000014000080000000100000800000400020000000100010000010000000004000010004100020000410002000100080004000100010010000100100400180000010000020000010100100002004090000900010002010104010420400100000110400084010100112120810014802110510106014d121b45b6 (by decide) (by decide) (by decide +kernel)
  have case56 := leaf ({23,17,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,17,20,23,25,28,32,34,35,40,46,49,50,56,64,68,70,80,85,92,98,100,112,115,119,125,128,136,140,160,161,170,175,184,196,200,224,230,238,245,250,256,272,280,289,320,322,340,343,350,368,391,392,400,425,448,460,476,490,500,512,529,544,560,575,578,595,625,640,644,680,686,700,736,782,784,800,805,833,850,875,896,920,952,980,1000,1024] 29 2 0x10000010000100000010000000100000100000800000400020000002100014000000000010000000010004100000000110002000000080004800100010002000100100400100010010000020000010180000100004090000500000002010100010420404100000110010084030000110120890014102100510106410d129345b6 (by decide) (by decide) (by decide +kernel)
  have case57 := leaf ({29,17,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,17,20,25,28,29,32,34,35,40,49,50,56,58,64,68,70,80,85,98,100,112,116,119,125,128,136,140,145,160,170,175,196,200,203,224,232,238,245,250,256,272,280,289,290,320,340,343,350,392,400,406] 31 2 0x410100000000004090000100000006010100010420410100000910000084010002110120910014002100510506010d321345b6 (by decide) (by decide) (by decide +kernel)
  have case58 := leaf ({31,17,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,17,20,25,28,31,32,34,35,40,49,50,56,62,64,68,70,80,85,98,100,112,119,124,125,128,136,140,155,160] 37 2 0x10800110130810014002100514106010d921345b6 (by decide) (by decide) (by decide +kernel)
  have case59 := leaf ({17,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,17,20,25,28,32,34,35,40,49,50,56,64,68,70,80,85,98,100,112,119,125,128,136,140,160,170,175,196,200,224,238,245,250,256,272,280,289,320,340,343,350,392,400,425,448,476,490,500,512,544,560,578,595,625,640,680,686,700,784,800,833,850,875,896,952,980,1000,1024] 37 3 0x10000010000100000010000000000000100000800000400020000000100010000000000000000000010004100000000010002000000080004000100010000000100100400100000010000020000010100000000004090000100000002010100010420400100000110000084010000110120810014002100510106010d121345b6 (by decide) (by decide) (by decide +kernel)
  have case60 := branch ({17,7,5} : Finset ℕ) 31 37 gap31 case58 case59
  have case61 := branch ({17,7,5} : Finset ℕ) 29 31 gap29 case57 case60
  have case62 := branch ({17,7,5} : Finset ℕ) 23 29 gap23 case56 case61
  have case63 := branch ({17,7,5} : Finset ℕ) 19 23 gap19 case55 case62
  have case64 := leaf ({23,19,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,19,20,23,25,28,32,35,38,40,46,49,50,56,64,70,76,80,92,95,98,100,112,115,125,128,133,140,152,160,161,175,184,190,196,200,224,230,245,250,256,266,280,304,320,322,343,350,361,368,380,392,400] 29 2 0x101001001020040800005000100000100040104200041000001104100800301001021200900149001104101064149129945b6 (by decide) (by decide) (by decide +kernel)
  have case65 := leaf ({19,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,19,20,25,28,32,35,38,40,49,50,56,64,70,76,80,95,98,100,112,125,128,133,140,152,160,175,190,196,200,224,245,250,256,266,280,304,320,343,350,361,380,392,400,448,475,490,500,512,532,560,608,625,640,665,686,700,722,760,784,800,875,896,931,950,980,1000,1024] 29 3 0x100000100001000000040000800000001000008000000000000000001000100000100000000040000100040000200000100020001000000000001000000100001001004000800000100000000000101001000020040800001000100000100040104200001000001104000800101001021200100148001104101060149121945b6 (by decide) (by decide) (by decide +kernel)
  have case66 := branch ({19,7,5} : Finset ℕ) 23 29 gap23 case64 case65
  have case67 := leaf ({29,23,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,20,23,25,28,29,32,35,40,46,49,50,56,58,64,70,80,92,98,100,112,115,116,125,128,140,145,160,161,175,184,196,200,203,224,230,232,245,250,256,280,290,320,322,343,350,368,392,400,406] 31 2 0x4101000001000040800005000000040100000104200141000009100100800300021001201900141001004105064109329145b6 (by decide) (by decide) (by decide +kernel)
  have case68 := leaf ({23,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,20,23,25,28,32,35,40,46,49,50,56,64,70,80,92,98,100,112,115,125,128,140,160,161,175,184,196,200,224,230,245,250,256,280,320,322,343,350,368,392,400,448,460,490,500,512,529,560,575,625,640,644,686,700,736,784,800,805,875,896,920,980,1000,1024,1058,1120,1127,1150,1225,1250,1280,1288,1372,1400,1472,1568,1600,1610,1715,1750,1792,1840,1960,2000,2048,2116,2240,2254,2300,2401,2450,2500,2560,2576,2645] 31 3 0x200000000000000001000100000000000000100000000000040000000000020000000000000000000000001000000000004001000000000000000000000000000000100000000000000001000000000001000000000100000000000000000000000000000100000000000100000000004000000008000000000000000000000000040100000001000000000000000000000001000000000000000001000000100000000000000000000101000000040000020000000000000000004000008100000000000000040000000100000100001000000000000001000001000008000000000000000021000100000000000100000000100040000000001100020000000000008001000000020001001004000000100100000000000101000001000040800005000000000100000104200041000001100100800300001001200900141001004101064109129145b6 (by decide) (by decide) (by decide +kernel)
  have case69 := branch ({23,7,5} : Finset ℕ) 29 31 gap29 case67 case68
  have case70 := leaf ({29,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,20,25,28,29,32,35,40,49,50,56,58,64,70,80,98,100,112,116,125,128,140,145,160,175,196,200,203,224,232,245,250,256,280,290,320,343,350,392,400,406,448,464,490,500,512,560,580,625,640,686,700,725,784,800,812,841,875,896,928,980,1000,1015,1024] 31 3 0x100800100001000000000000100000001000008000000020000001001000100000000000000200000100040000000000100020000000000100001000000000001001004000001000100000000004101000000000040800001000000040100000104200101000009100000800100021001201100140001004105060109321145b6 (by decide) (by decide) (by decide +kernel)
  have case71 := leaf ({31,7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,20,25,28,31,32,35,40,49,50,56,62,64,70,80,98,100,112,124,125,128,140,155,160] 37 3 0x108001001300100140001004141060109921145b6 (by decide) (by decide) (by decide +kernel)
  have case72 := leaf ({7,5} : Finset ℕ) [1,2,4,5,7,8,10,14,16,20,25,28,32,35,40,49,50,56,64,70,80,98,100,112,125,128,140,160,175,196,200,224,245,250,256,280,320,343,350,392,400,448,490,500,512,560,625,640,686,700,784,800,875,896,980,1000,1024] 37 4 0x100000100001000000000000000000001000008000000000000000001000100000000000000000000100040000000000100020000000000000001000000000001001004000000000100000000000101000000000040800001000000000100000104200001000001100000800100001001200100140001004101060109121145b6 (by decide) (by decide) (by decide +kernel)
  have case73 := branch ({7,5} : Finset ℕ) 31 37 gap31 case71 case72
  have case74 := branch ({7,5} : Finset ℕ) 29 31 gap29 case70 case73
  have case75 := branch ({7,5} : Finset ℕ) 23 29 gap23 case69 case74
  have case76 := branch ({7,5} : Finset ℕ) 19 23 gap19 case66 case75
  have case77 := branch ({7,5} : Finset ℕ) 17 19 gap17 case63 case76
  have case78 := branch ({7,5} : Finset ℕ) 13 17 gap13 case54 case77
  have gap11 : ∀ z : Fin 13, z.val.Prime → 11 ≤ z.val → z.val = 11 := by decide +kernel
  have case80 := branch ({7,5} : Finset ℕ) 11 13 gap11 case45 case78
  have case81 := leaf ({23,19,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,19,20,22,23,25,26,32,34,38,40,44,46,50,52,55,64,65,68,76,80,85,88,92,95,100,104,110,115,121,125,128,130,136,143,152,160,169,170,176,184,187,190,200,208,209,220,221,230,242,247,250,253,256,260,272,275,286,289,299,304,320,323,325,338,340,352,361,368,374,380,391,400,416,418,425,437,440,442,460,475,484,494,500,506,512,520,529,544,550,572,575,578,598,605,608,625,640,646,650,676,680,704,715,722,736,748,760,782,800,832,836,845,850,874,880,884,920,935,950,968,988,1000,1012,1024,1040,1045] 29 0 0x2100010010010010000100004000800100000000110400000420110000000100004000010010010004080100000110000004410002000120400004900000410002010104104010080010000520020500010080104102010014002900010802400900112484004030030100490106010100810522084110912110130094514506db2d36 (by decide) (by decide) (by decide +kernel)
  have case82 := leaf ({29,19,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,19,20,22,25,26,29,32,34,38,40,44,50,52,55,58,64,65,68,76,80,85,88,95,100,104,110,116,121,125,128,130,136,143,145,152,160,169,170,176,187,190,200,208,209,220,221,232,242,247,250,256,260,272,275,286,289,290,304,319,320,323,325,338,340,352,361,374,377,380,400,416,418,425,440,442,464,475,484,493,494,500,512,520,544,550,551,572,578,580,605,608,625,638,640,646,650,676,680,704,715,722,725,748,754,760,800,832,836,841,845,850,880,884,928,935,950,968,986,988,1000,1024,1040,1045] 31 0 0x2100010000010014000100004000810000000000110000000422110000000100000000010410000024080100000110000004414002000120000014100000c100000101001060100801000005000205000100001240020100140029800100064009001104840100300301004801060101028105221041108121101304941145265b2d36 (by decide) (by decide) (by decide +kernel)
  have case83 := leaf ({31,19,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,19,20,22,25,26,31,32,34,38,40,44,50,52,55,62,64,65,68,76,80,85,88,95,100,104,110,121,124,125,128,130,136,143,152,155,160,169,170,176,187,190,200,208,209,220,221,242,247,248,250,256,260,272,275,286,289,304,310,320,323,325,338,340,341,352,361,374,380,400,403,416,418] 37 0 0x5000900001040020100340029004100024009001105840000300301004801060109008105320041108121101340941145865b2d36 (by decide) (by decide) (by decide +kernel)
  have case84 := leaf ({19,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,19,20,22,25,26,32,34,38,40,44,50,52,55,64,65,68,76,80,85,88,95,100,104,110,121,125,128,130,136,143,152,160,169,170,176,187,190,200,208,209,220,221,242,247,250,256,260,272,275,286,289,304,320,323,325,338,340,352,361,374,380,400,416,418,425,440,442,475,484,494,500,512,520,544,550,572,578,605,608,625,640,646,650,676,680,704,715,722,748,760,800,832,836,845,850,880,884,935,950,968,988,1000,1024,1040,1045,1088,1100,1105,1144,1156,1210,1216,1235,1250,1280,1292,1300,1331,1352,1360,1375,1408,1430,1444,1445,1496,1520,1573,1600,1615,1625,1664,1672,1690,1700,1760,1768,1805,1859,1870,1900,1936,1976,2000,2048,2057,2080,2090,2125,2176,2197,2200,2210,2288,2299,2312,2375,2420,2431,2432,2470,2500,2560,2584,2600,2662] 37 1 0x4000000000000001000100000100000000000000100000004000000001801000000000008000000000000001000801000000000000000000040120000100000000000020000000040100000201000000000001000001000000000100000000100000004008000000000000200000000101000000000000001004000101000000000200800100000020000000000001000001000000000000300040000100000000800101000008000000101001000000040008000104000000000000100100000000021001000000000021000100000100100001000040008000000000001100000004201100000001000000000100100000040801000001100000044100020001200000041000004100000101001040100800000005000205000100001040020100140029000100024009001104840000300301004801060101008105220041108121101300941145065b2d36 (by decide) (by decide) (by decide +kernel)
  have case85 := branch ({19,17,13,11,5} : Finset ℕ) 31 37 gap31 case83 case84
  have case86 := branch ({19,17,13,11,5} : Finset ℕ) 29 31 gap29 case82 case85
  have case87 := branch ({19,17,13,11,5} : Finset ℕ) 23 29 gap23 case81 case86
  have case88 := leaf ({29,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,29,32,34,40,44,46,50,52,55,58,64,65,68,80,85,88,92,100,104,110,115,116,121,125,128,130,136,143,145,160,169,170,176,184,187,200,208,220,221,230,232,242,250,253,256,260,272,275,286,289,290,299,319,320,325,338,340,352,368,374,377,391,400,416,425,440,442,460,464,484,493,500,506,512,520,529,544,550,572,575,578,580,598,605,625,638,640,650,667,676,680,704,715,725,736,748,754,782,800,832,841,845,850,880,884,920,928,935,968,986,1000,1012,1024,1040,1058,1088,1100,1105,1144,1150,1156,1160,1196,1210,1250,1265,1276,1280,1300,1331,1334,1352,1360,1375,1408,1430,1445,1450,1472,1495,1496,1508,1564,1573,1595,1600,1625,1664,1682,1690,1700,1760,1768,1840,1856,1859,1870,1885,1936,1955,1972,2000,2024,2048,2057,2080,2116,2125,2176,2197,2200,2210,2288,2300,2312,2320,2392,2420,2431,2465,2500,2530,2552,2560,2600,2645,2662,2668] 31 0 0x10400020000000000100000000010100000400000010000000020000000080100000010000000000000000010100100100000000000000000004012000010000000000002010000000010000020100000100000100000010000800010000000000002000400900010000000000000000010100000000000000100404000100000000020000010800002010000000000000100180000100000420004000010000000080010100004800000010000110020004000000000400100000000110410000000002100100000004000100010010010004000100000000810100000000110000000422010000000100004000000410010020080100000110080004014002000020400014900000410002010104102010000110000500020100010080024100010014002180000806400900112404014030010100090106010002810522184110112100130494510526d32d36 (by decide) (by decide) (by decide +kernel)
  have case89 := leaf ({31,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,31,32,34,40,44,46,50,52,55,62,64,65,68,80,85,88,92,100,104,110,115,121,124,125,128,130,136,143,155,160,169,170,176,184,187,200,208,220,221,230,242,248,250,253,256,260,272,275,286,289,299,310,320,325,338,340,341,352,368,374,391,400,403,416,425,440,442,460,484,496,500,506,512,520,527,529,544,550,572,575,578,598,605,620,625,640,650,676,680,682,704,713,715,736,748,775,782,800,806,832,845,850,880,884,920,935,961,968,992,1000,1012,1024,1040] 37 0 0x1000100100101000001020000008001000000001100000004200100000041000040800000100100000a0100000510000004010002100020400004900000410002810104110010000010000500020100090080004100010034002100400802400900112504004030010100090106010800810532084110112100134094510586d32d36 (by decide) (by decide) (by decide +kernel)
  have case90 := leaf ({37,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,37,40,44,46,50,52,55,64,65,68,74,80,85,88,92,100,104,110,115,121,125,128,130,136,143,148,160,169,170,176,184,185,187,200,208,220,221,230,242,250,253,256,260,272,275,286,289,296,299,320,325,338,340,352,368,370,374,391,400,407,416,425,440,442,460,481,484,500,506,512,520,529,544,550,572,575,578,592,598,605,625,629,640,650,676,680,704,715,736,740,748,782,800,814,832,845,850,851,880,884,920,925,935,962,968,1000,1012,1024,1040,1058,1088,1100,1105,1144,1150,1156,1184,1196,1210,1250,1258,1265,1280,1300,1331,1352,1360,1369,1375,1408,1430,1445,1472,1480,1495,1496,1564,1573,1600,1625,1628,1664,1690,1700,1702,1760,1768,1840,1850,1859,1870,1924,1936,1955,2000,2024,2035,2048,2057,2080,2116,2125,2176,2197,2200,2210,2288,2300,2312,2368,2392,2405,2420,2431,2500,2516,2530,2560,2600,2645,2662,2704,2720,2738,2750,2783,2816,2860,2873,2875,2890,2944,2960,2990,2992,3025,3125,3128,3145,3146,3179,3200,3250,3256,3289,3328,3380,3400,3404,3520,3536,3575,3680,3700,3718,3740,3757,3848,3872,3887,3910,4000,4048,4070,4096,4114,4160,4225,4232,4250,4255,4301,4352,4394,4400,4420,4477,4576,4600,4624,4625,4675,4736,4784,4810,4840,4862,4913,5000,5032,5060,5083,5120,5200,5290,5291,5324,5408,5440,5476,5500,5525,5566,5632,5720,5746,5750,5780,5819,5888,5920,5980,5984,6050,6250,6253,6256,6290,6292,6325,6358,6400,6500,6512,6578,6647,6655,6656,6760,6800,6808,6845,6875,6877,6919] 41 0 0x80000000002800000020000000010100000000010000000000000000000000000180800000000000000004000000000000000100100000000000000000000000010000000000400000002000000014000000012400000000000000000000000000000000000000000000000004000000000000000110000000000000010000000100000000000000000800000000100000004400000100000000000000000000010000000000000000400000000020000010000010000000010000000100000000000000000000100000000c000000000000000000000100000000000000000001000000000800001000000100000001000000000000000000000200000000000040000100000004000001000000000001000000000000000800000000000300000100000100000000000000000000000020000000000000100001040000000001000000000000200000000000840001020000000000000001000000000004000100000040000100000000000100000000000000000000004000008001000001000000000000000000000020001000004000100001000000000000000000000000008000000001000100000000000000000000000000001100001000000000000100000000020000000104000000000001000008000000060001200000000000000000000000020000000140000001000100000000000004000a0010000000000100000000800000004004000100010000000000400020000000000100000000010000000400100010000000000000000080100020010000010000000000000100100100000000000000000004012000010000000000002010000000010000020100080100000100000000000800010010000000000000400804010000000000000000010100000000000000500400000100000000120000010000002010000000000000000180010100000020004000010000000082010100000800000010000100020404000000000400100100000010410000000002100100000004000100010010010000000104000000802100000000110000000c200100004001000040000000101100000801000001100000040100220000204100049000004100020101041000120000100005000201008100800045000100140021000009024009001124040040300101000b0106010010810522084110112104130094512506d32d36 (by decide) (by decide) (by decide +kernel)
  have case91 := leaf ({41,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,41,44,46,50,52,55,64,65,68,80,82,85,88,92,100,104,110,115,121,125,128,130,136,143,160,164,169,170,176,184,187,200,205,208,220,221,230,242,250,253,256,260,272,275,286,289,299,320,325,328,338,340,352,368,374,391,400,410,416,425,440,442,451,460,484,500,506,512,520,529,533,544,550,572,575,578,598,605,625,640,650,656,676,680,697,704,715,736,748,782,800,820,832,845,850,880,884,902,920,935,943,968,1000,1012,1024,1025,1040,1058,1066,1088,1100,1105,1144,1150,1156,1196,1210,1250,1265,1280,1300,1312,1331,1352,1360,1375,1394,1408,1430,1445,1472,1495,1496,1564,1573,1600,1625,1640,1664,1681,1690,1700,1760,1768,1804,1840,1859,1870,1886,1936,1955,2000,2024,2048,2050,2057,2080,2116,2125,2132,2176,2197,2200,2210,2255,2288,2300,2312,2392,2420,2431,2500,2530,2560,2600,2624,2645,2662,2665] 43 0 0x2400020000100000100000000010000000400000010000000000000000080100000010000000000000000000100100100000000800000000004012000010000000000102010000000010000020500000100000100000000000800010000000000004000400800010000000010000000010100000000000000100402000100000100020000010000002010000000000000000180000100000020004000010004000080010100000800010010000100020004000000000400100000000010410000000002100100000404000100030010010000000100000080800100004000110000000420010010000100004000000010010000080102000110000104010002000020400004900000410022010104100010000010080500020104010080004100010014012100000802400900112404004030012100090106110000810522084110112500130094530506d32d36 (by decide) (by decide) (by decide +kernel)
  have case92 := leaf ({43,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,43,44,46,50,52,55,64,65,68,80,85,86,88,92,100,104,110,115,121,125,128,130,136,143,160,169,170,172,176,184,187,200,208,215,220,221,230,242,250,253,256,260,272,275,286,289,299,320,325,338,340,344,352,368,374,391,400,416,425,430,440,442,460,473,484,500,506,512,520,529,544,550,559,572,575,578,598,605,625,640,650,676,680,688,704,715,731,736,748,782,800,832,845,850,860,880,884,920,935,946,968,989,1000,1012,1024,1040] 47 0 0x100010010010020000100000400800100000000110000100420010000000100004000000010010800080100010110000004010002000020400004900080410002010104100010020010000500420100010080004100010114002100000802400900112404004030810100090116010000810522084110116100130094590506d32d36 (by decide) (by decide) (by decide +kernel)
  have case93 := leaf ({47,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,47,50,52,55,64,65,68,80,85,88,92,94,100,104,110,115,121,125,128,130,136,143,160,169,170,176,184,187,188,200,208,220,221,230,235,242,250,253,256,260,272,275,286,289,299,320,325,338,340,352,368,374,376,391,400,416,425,440,442,460,470,484,500,506,512,517,520,529,544,550,572,575,578,598,605,611,625,640,650,676,680,704,715,736,748,752,782,799,800,832,845,850,880,884,920,935,940,968,1000,1012,1024,1034,1040,1058,1081,1088,1100,1105,1144,1150,1156,1175,1196,1210,1222,1250,1265,1280,1300,1331,1352,1360,1375,1408,1430,1445,1472,1495,1496,1504,1564,1573,1598,1600,1625,1664,1690,1700,1760,1768,1840,1859,1870,1880,1936,1955,2000,2024,2048,2057,2068,2080,2116,2125,2162,2176,2197,2200,2209,2210,2288,2300,2312,2350,2392,2420,2431,2444,2500,2530,2560,2585,2600,2645,2662] 53 0 0x400020000000000100020000010000000400000010000000000000100080100000010000000000400000000100100100000000000000000006012000010004000000002010000000010010020100000100000100000000000800010000000000000100400800010000000000000000010100000000000000100400000100000000020000014000002010000000000000010180000100000020004000010000000080010100000800000010000100020004000000400400100000800010410000000002100102000004000104010010010000000100000010800100000000110000000420010000000180004000000110010000080100000110000004010002000820400004900000410002012104100010004010000500020100010080014100010014002100000802400900112404084030010100190106010000810522084110512100130094d10506d32d36 (by decide) (by decide) (by decide +kernel)
  have case94 := leaf ({53,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,53,55,64,65,68,80,85,88,92,100,104,106,110,115,121,125,128,130,136,143,160,169,170,176,184,187,200,208,212,220,221,230,242,250,253,256,260,265,272,275,286,289,299,320,325,338,340,352,368,374,391,400,416,424,425,440,442,460,484,500,506,512,520,529,530,544,550,572,575,578,583,598,605,625,640,650,676,680,689,704,715,736,748,782,800,832,845,848,850,880,884,901,920,935,968,1000,1012,1024,1040,1058,1060,1088,1100,1105,1144,1150,1156,1166,1196,1210,1219,1250,1265,1280,1300,1325,1331,1352,1360,1375,1378,1408,1430,1445,1472,1495,1496,1564,1573,1600,1625,1664,1690,1696,1700,1760,1768,1802,1840,1859,1870,1936,1955,2000,2024,2048,2057,2080,2116,2120,2125,2176,2197,2200,2210,2288,2300,2312,2332,2392,2420,2431,2438,2500,2530,2560,2600,2645,2650,2662] 59 0 0x4004200000000001000000000100000004000000100000000000000040801000000100000000000000100001001001000000000000000000040120000100000000000021100000000100000201000001000001000000000008000100000000000000004008000100000000040000000101000000000000001104000001000000000200000100000020100000000000000001800001000000200040000100000004800101000008200000100001000200040000000804001000000040104100000000021001000000140001000100100100000001000000008001000020001100000005200100000001000040000000100100000801000201100000040100020000204000849000004100060101041000100000100005000301000100800041000100140021000008024009021124040040301101000901060100008105220845101121001300b4510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case95 := leaf ({59,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,59,64,65,68,80,85,88,92,100,104,110,115,118,121,125,128,130,136,143,160,169,170,176,184,187,200,208,220,221,230,236,242,250,253,256,260,272,275,286,289,295,299,320,325,338,340,352,368,374,391,400,416,425,440,442,460,472,484,500,506,512,520,529,544,550,572,575,578,590,598,605,625,640,649,650,676,680,704,715,736,748,767,782,800,832,845,850,880,884,920,935,944,968,1000,1003,1012,1024,1040,1058,1088,1100,1105,1144,1150,1156,1180,1196,1210,1250,1265,1280,1298,1300,1331,1352,1357,1360,1375,1408,1430,1445,1472,1475,1495,1496,1534,1564,1573,1600,1625,1664,1690,1700,1760,1768,1840,1859,1870,1888,1936,1955,2000,2006,2024,2048,2057,2080,2116,2125,2176,2197,2200,2210,2288,2300,2312,2360,2392,2420,2431,2500,2530,2560,2596,2600,2645,2662] 61 0 0x400020000000000110000000010000000400000010000000000000000080100000010000000100000000000100100100000000000000000004012000010000000000002010000000010000020100000100004100000000000800010000000000010000400800010000000000000000010100000000000000100400000100000000020000010000002010000000400000000180000900000020004000010000000080012100000800000014000100020004000000000400100010000010410000000002100100000004000100010010090000000100000100800100000000110000000420010000000100004000800010010000080100000110000006010002000020404004900000410002010104100010010010000500020100010080004100010014002100000882400900112404104030010100090106010000810522484110112100130894510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case96 := leaf ({61,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,61,64,65,68,80,85,88,92,100,104,110,115,121,122,125,128,130,136,143,160,169,170,176,184,187,200,208,220,221,230,242,244,250,253,256,260,272,275,286,289,299,305,320,325,338,340,352,368,374,391,400,416,425,440,442,460,484,488,500,506,512,520,529,544,550,572,575,578,598,605,610,625,640,650,671,676,680,704,715,736,748,782,793,800,832,845,850,880,884,920,935,968,976,1000,1012,1024,1037,1040,1058,1088,1100,1105,1144,1150,1156,1196,1210,1220,1250,1265,1280,1300,1331,1342,1352,1360,1375,1403,1408,1430,1445,1472,1495,1496,1525,1564,1573,1586,1600,1625,1664,1690,1700,1760,1768,1840,1859,1870,1936,1952,1955,2000,2024,2048,2057,2074,2080,2116,2125,2176,2197,2200,2210,2288,2300,2312,2392,2420,2431,2440,2500,2530,2560,2600,2645,2662,2684] 67 0 0x100000400020000000000100000000010000000400000010000000000000010080100000010000000000000000000100100100000000000000000004012000010000000000002010000000010400020100000100000100000000000900010000000000000000400800010000000000000000010100000000000000100400000100000000020000010004002010000000002000000180000100000020004000010800000080010100400800000010000100020004000000100400100000000010410000000002100100000004000120010010010000010100000000800100000000110000000420010000000102004000000010010000080100000110800004010002000420400004900000410002010104100110000010000500020100010080004100010014002100020802400900112414004030010100090106010000810526084110112100132094510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case97 := leaf ({67,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,64,65,67,68,80,85,88,92,100,104,110,115,121,125,128,130,134,136,143,160,169,170,176,184,187,200,208,220,221,230,242,250,253,256,260,268,272,275,286,289,299,320,325,335,338,340,352,368,374,391,400,416,425,440,442,460,484,500,506,512,520,529,536,544,550,572,575,578,598,605,625,640,650,670,676,680,704,715,736,737,748,782,800,832,845,850,871,880,884,920,935,968,1000,1012,1024,1040] 71 0 0x1000100100100000001000000008001000000001100800004200100000001000040000000100300000801000001104000040100020000204000049000004101020101041000100000100005000201000100800041000100148021000008024009101124040040300101000901060100008145220841101121001b0094510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case98 := leaf ({71,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,64,65,68,71,80,85,88,92,100,104,110,115,121,125,128,130,136,142,143,160,169,170,176,184,187,200,208,220,221,230,242,250,253,256,260,272,275,284,286,289,299,320,325,338,340,352,355,368,374,391,400,416,425,440,442,460,484,500,506,512,520,529,544,550,568,572,575,578,598,605,625,640,650,676,680,704,710,715,736,748,781,782,800,832,845,850,880,884,920,923,935,968,1000,1012,1024,1040,1058,1088,1100,1105,1136,1144,1150,1156,1196,1207,1210,1250,1265,1280,1300,1331,1352,1360,1375,1408,1420,1430,1445,1472,1495,1496,1562,1564,1573,1600,1625,1633,1664,1690,1700,1760,1768,1775,1840,1846,1859,1870,1936,1955,2000,2024,2048,2057,2080,2116,2125,2176,2197,2200,2210,2272,2288,2300,2312,2392,2414,2420,2431,2500,2530,2560,2600,2645,2662] 73 0 0x400020000000000100000000010000000400000010000000000000000080104000010000000000000000000100100100010000000000000004012000010000000000002010000000010000020100000100000100000000000800010000000000000000400800410000000000000000810100000000000000100400000100000002020000010000002014000000000000000180000100000020004010010000000080010100000800000010000100020004000000000480100000000010410100000002100100000004000100010010010000000100000000800900000000110000000420010000000100006000000010010000084100000110000004010002000020400004910000410002010104100010000010000500020100010080004100090014002100000802500900112404004030010100090106010000c10522084110112100930094510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case99 := leaf ({73,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,64,65,68,73,80,85,88,92,100,104,110,115,121,125,128,130,136,143,146,160,169,170,176,184,187,200,208,220,221,230,242,250,253,256,260,272,275,286,289,292,299,320,325,338,340,352,365,368,374,391,400,416,425,440,442,460,484,500,506,512,520,529,544,550,572,575,578,584,598,605,625,640,650,676,680,704,715,730,736,748,782,800,803,832,845,850,880,884,920,935,949,968,1000,1012,1024,1040,1058,1088,1100,1105,1144,1150,1156,1168,1196,1210,1241,1250,1265,1280,1300,1331,1352,1360,1375,1408,1430,1445,1460,1472,1495,1496,1564,1573,1600,1606,1625,1664,1679,1690,1700,1760,1768,1825,1840,1859,1870,1898,1936,1955,2000,2024,2048,2057,2080,2116,2125,2176,2197,2200,2210,2288,2300,2312,2336,2392,2420,2431,2482,2500,2530,2560,2600,2645,2662] 79 0 0x400020000000000100000000010000000400000010000400000000000080100000010000000000000100000100100100000000000000000004012000010000000000002010000000010000020100000100000100000000000800010000000004000000400800010002000000000000010100000000000000100400800100000000020000410000002010000000000000000180000100100020004000010000000080010100000800000010000100020004020000000400100000010010410000000002100100000004000100010010010000000100002000800100000000110000000420010000000900004000000010010400080100000110000004010002000020400104900000410002010104100010000010000500020100010080004120010014002100000812400900112404004030010100090106010004810522084110112102130094510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case100 := leaf ({79,23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,64,65,68,79,80,85,88,92,100,104,110,115,121,125,128,130,136,143,158,160,169,170,176,184,187,200,208,220,221,230,242,250,253,256,260,272,275,286,289,299,316,320,325,338,340,352,368,374,391,395,400,416,425,440,442,460,484,500,506,512,520,529,544,550,572,575,578,598,605,625,632,640,650,676,680,704,715,736,748,782,790,800,832,845,850,869,880,884,920,935,968,1000,1012,1024,1027,1040] 83 0 0x100090010010000000100000000800100000000110020000420010000000100404000000010010000080100000110000004010102000020400004900000410002010104100010000010000500020100010880004100010014002110000802400900112404004030010100090106014000810522084110112180130094510506d32d36 (by decide) (by decide) (by decide +kernel)
  have case101 := leaf ({23,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,23,25,26,32,34,40,44,46,50,52,55,64,65,68,80,85,88,92,100,104,110,115,121,125,128,130,136,143,160,169,170,176,184,187,200,208,220,221,230,242,250,253,256,260,272,275,286,289,299,320,325,338,340,352,368,374,391,400,416,425,440,442,460,484,500,506,512,520,529,544,550,572,575,578,598,605,625,640,650,676,680,704,715,736,748,782,800,832,845,850,880,884,920,935,968,1000,1012,1024,1040,1058,1088,1100,1105,1144,1150,1156,1196,1210,1250,1265,1280,1300,1331,1352,1360,1375,1408,1430,1445,1472,1495,1496,1564,1573,1600,1625,1664,1690,1700,1760,1768,1840,1859,1870,1936,1955,2000,2024,2048,2057,2080,2116,2125,2176,2197,2200,2210,2288,2300,2312,2392,2420,2431,2500,2530,2560,2600,2645,2662] 83 1 0x400020000000000100000000010000000400000010000000000000000080100000010000000000000000000100100100000000000000000004012000010000000000002010000000010000020100000100000100000000000800010000000000000000400800010000000000000000010100000000000000100400000100000000020000010000002010000000000000000180000100000020004000010000000080010100000800000010000100020004000000000400100000000010410000000002100100000004000100010010010000000100000000800100000000110000000420010000000100004000000010010000080100000110000004010002000020400004900000410002010104100010000010000500020100010080004100010014002100000802400900112404004030010100090106010000810522084110112100130094510506d32d36 (by decide) (by decide) (by decide +kernel)
  have gap79 : ∀ z : Fin 83, z.val.Prime → 79 ≤ z.val → z.val = 79 := by decide +kernel
  have case103 := branch ({23,17,13,11,5} : Finset ℕ) 79 83 gap79 case100 case101
  have gap73 : ∀ z : Fin 79, z.val.Prime → 73 ≤ z.val → z.val = 73 := by decide +kernel
  have case105 := branch ({23,17,13,11,5} : Finset ℕ) 73 79 gap73 case99 case103
  have gap71 : ∀ z : Fin 73, z.val.Prime → 71 ≤ z.val → z.val = 71 := by decide +kernel
  have case107 := branch ({23,17,13,11,5} : Finset ℕ) 71 73 gap71 case98 case105
  have gap67 : ∀ z : Fin 71, z.val.Prime → 67 ≤ z.val → z.val = 67 := by decide +kernel
  have case109 := branch ({23,17,13,11,5} : Finset ℕ) 67 71 gap67 case97 case107
  have gap61 : ∀ z : Fin 67, z.val.Prime → 61 ≤ z.val → z.val = 61 := by decide +kernel
  have case111 := branch ({23,17,13,11,5} : Finset ℕ) 61 67 gap61 case96 case109
  have gap59 : ∀ z : Fin 61, z.val.Prime → 59 ≤ z.val → z.val = 59 := by decide +kernel
  have case113 := branch ({23,17,13,11,5} : Finset ℕ) 59 61 gap59 case95 case111
  have gap53 : ∀ z : Fin 59, z.val.Prime → 53 ≤ z.val → z.val = 53 := by decide +kernel
  have case115 := branch ({23,17,13,11,5} : Finset ℕ) 53 59 gap53 case94 case113
  have gap47 : ∀ z : Fin 53, z.val.Prime → 47 ≤ z.val → z.val = 47 := by decide +kernel
  have case117 := branch ({23,17,13,11,5} : Finset ℕ) 47 53 gap47 case93 case115
  have gap43 : ∀ z : Fin 47, z.val.Prime → 43 ≤ z.val → z.val = 43 := by decide +kernel
  have case119 := branch ({23,17,13,11,5} : Finset ℕ) 43 47 gap43 case92 case117
  have gap41 : ∀ z : Fin 43, z.val.Prime → 41 ≤ z.val → z.val = 41 := by decide +kernel
  have case121 := branch ({23,17,13,11,5} : Finset ℕ) 41 43 gap41 case91 case119
  have case122 := branch ({23,17,13,11,5} : Finset ℕ) 37 41 gap37 case90 case121
  have case123 := branch ({23,17,13,11,5} : Finset ℕ) 31 37 gap31 case89 case122
  have case124 := branch ({23,17,13,11,5} : Finset ℕ) 29 31 gap29 case88 case123
  have case125 := leaf ({31,29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,31,32,34,40,44,50,52,55,58,62,64,65,68,80,85,88,100,104,110,116,121,124,125,128,130,136,143,145,155,160,169,170,176,187,200,208,220,221,232,242,248,250,256,260,272,275,286,289,290,310,319,320,325,338,340,341,352,374,377,400,403,416] 37 0 0x1000900000240000100340021804000064009001105040100300101000801060108028105321041100121001344941105a6532d36 (by decide) (by decide) (by decide +kernel)
  have case126 := leaf ({37,29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,32,34,37,40,44,50,52,55,58,64,65,68,74,80,85,88,100,104,110,116,121,125,128,130,136,143,145,148,160,169,170,176,185,187,200,208,220,221,232,242,250,256,260,272,275,286,289,290,296,319,320,325,338,340,352,370,374,377,400,407,416,425,440,442,464,481,484,493,500,512,520,544,550,572,578,580,592,605,625,629,638,640,650,676,680,704,715,725,740,748,754,800,814,832,841,845,850,880,884,925,928,935,962,968,986,1000,1024,1040,1073,1088,1100,1105,1144,1156,1160,1184,1210,1250,1258,1276,1280,1300,1331,1352,1360,1369,1375,1408,1430,1445,1450,1480,1496,1508,1573,1595,1600,1625,1628,1664,1682,1690,1700,1760,1768,1850,1856,1859,1870,1885,1924,1936,1972,2000,2035,2048,2057,2080,2125,2146,2176,2197,2200,2210,2288,2312,2320,2368,2405,2420,2431,2465,2500,2516,2552,2560,2600,2662] 41 0 0x4000000000000001000000000101000000001000100000000200000000801000200000000100000000000101000001000000000000000000040120000100000004000020000000000100000201000800000001000000100000000100100000000020004009040000000000000000000101000000000000001004040001000000001200000108000020000000000000001001000100000004200040000100000000820101000008000000100001100004040000000004000001000001100100000000021001000200000001000100000100040001040000008120000000001100000004220100004001000000000004101000200801000001100000040140220000200100141000004100000101001020120001000005000201008100000244000100140021800001064009001104040100300101000a0106010012810522104110012104130494112526532d36 (by decide) (by decide) (by decide +kernel)
  have case127 := leaf ({41,29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,32,34,40,41,44,50,52,55,58,64,65,68,80,82,85,88,100,104,110,116,121,125,128,130,136,143,145,160,164,169,170,176,187,200,205,208,220,221,232,242,250,256,260,272,275,286,289,290,319,320,325,328,338,340,352,374,377,400,410,416,425,440,442,451,464,484,493,500,512,520,533,544,550,572,578,580,605,625,638,640,650,656,676,680,697,704,715,725,748,754,800,820,832,841,845,850,880,884,902,928,935,968,986,1000,1024,1025,1040,1066,1088,1100,1105,1144,1156,1160,1189,1210,1250,1276,1280,1300,1312,1331,1352,1360,1375,1394,1408,1430,1445,1450,1496,1508,1573,1595,1600,1625,1640,1664,1681,1682,1690,1700,1760,1768,1804,1856,1859,1870,1885,1936,1972,2000,2048,2050,2057,2080,2125,2132,2176,2197,2200,2210,2255,2288,2312,2320,2378,2420,2431,2465,2500,2552,2560,2600,2624,2662,2665] 43 0 0x2400000000100000100000000010100000000000010000000020000000080100000000004000000000000010100000100000000800000000004012000010000000000102000000000010000020500000000000100000010000000010000000000002000400900000000000010000000010100000000000000100406000100000100020000010800002000000000000000100100000000000420004000010004000080010100000800010010000110000004000000000400002000000110010000000002100100000400000100030000010004000100000000810000004000110000000422010010000100000000000410000020080102000110000104014002000020000014100000410020010100102010000100080500020104010000024000010014012180000006400900110404010030012100080106110002810522104110012500130494130526532d36 (by decide) (by decide) (by decide +kernel)
  have case128 := leaf ({43,29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,32,34,40,43,44,50,52,55,58,64,65,68,80,85,86,88,100,104,110,116,121,125,128,130,136,143,145,160,169,170,172,176,187,200,208,215,220,221,232,242,250,256,260,272,275,286,289,290,319,320,325,338,340,344,352,374,377,400,416] 47 0 0x100010000024000010114002180000006400900110404010030810100080116010002810522104110016100130494190526532d36 (by decide) (by decide) (by decide +kernel)
  have case129 := leaf ({47,29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,32,34,40,44,47,50,52,55,58,64,65,68,80,85,88,94,100,104,110,116,121,125,128,130,136,143,145,160,169,170,176,187,188,200,208,220,221,232,235,242,250,256,260,272,275,286,289,290,319,320,325,338,340,352,374,376,377,400,416,425,440,442,464,470,484,493,500,512,517,520,544,550,572,578,580,605,611,625,638,640,650,676,680,704,715,725,748,752,754,799,800,832,841,845,850,880,884,928,935,940,968,986,1000,1024,1034,1040] 53 0 0x104010000010004000100000010810000000000110000000422010000000180000000000510000020080100000110000004014002000820000014100000410000012100102010004100000500020100010000034000010014002180000006400900110404090030010100180106010002810522104110412100130494910526532d36 (by decide) (by decide) (by decide +kernel)
  have case130 := leaf ({53,29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,32,34,40,44,50,52,53,55,58,64,65,68,80,85,88,100,104,106,110,116,121,125,128,130,136,143,145,160,169,170,176,187,200,208,212,220,221,232,242,250,256,260,265,272,275,286,289,290,319,320,325,338,340,352,374,377,400,416,424,425,440,442,464,484,493,500,512,520,530,544,550,572,578,580,583,605,625,638,640,650,676,680,689,704,715,725,748,754,800,832,841,845,848,850,880,884,901,928,935,968,986,1000,1024,1040] 59 0 0x1000100000100040001000000008100000020001100000005220100000001000000000004100000200801000201100000040140020000200000941000004100040101001020100001000005000301000100000240000100140021800000064009021104040100301101000801060100028105221045100121001304b4110526532d36 (by decide) (by decide) (by decide +kernel)
  have case131 := leaf ({29,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,29,32,34,40,44,50,52,55,58,64,65,68,80,85,88,100,104,110,116,121,125,128,130,136,143,145,160,169,170,176,187,200,208,220,221,232,242,250,256,260,272,275,286,289,290,319,320,325,338,340,352,374,377,400,416,425,440,442,464,484,493,500,512,520,544,550,572,578,580,605,625,638,640,650,676,680,704,715,725,748,754,800,832,841,845,850,880,884,928,935,968,986,1000,1024,1040,1088,1100,1105,1144,1156,1160,1210,1250,1276,1280,1300,1331,1352,1360,1375,1408,1430,1445,1450,1496,1508,1573,1595,1600,1625,1664,1682,1690,1700,1760,1768,1856,1859,1870,1885,1936,1972,2000,2048,2057,2080,2125,2176,2197,2200,2210,2288,2312,2320,2420,2431,2465,2500,2552,2560,2600,2662] 59 1 0x400000000000000100000000010100000000000010000000020000000080100000000000000000000000010100000100000000000000000004012000010000000000002000000000010000020100000000000100000010000000010000000000002000400900000000000000000000010100000000000000100404000100000000020000010800002000000000000000100100000000000420004000010000000080010100000800000010000110000004000000000400000000000110010000000002100100000000000100010000010004000100000000810000000000110000000422010000000100000000000410000020080100000110000004014002000020000014100000410000010100102010000100000500020100010000024000010014002180000006400900110404010030010100080106010002810522104110012100130494110526532d36 (by decide) (by decide) (by decide +kernel)
  have case132 := branch ({29,17,13,11,5} : Finset ℕ) 53 59 gap53 case130 case131
  have case133 := branch ({29,17,13,11,5} : Finset ℕ) 47 53 gap47 case129 case132
  have case134 := branch ({29,17,13,11,5} : Finset ℕ) 43 47 gap43 case128 case133
  have case135 := branch ({29,17,13,11,5} : Finset ℕ) 41 43 gap41 case127 case134
  have case136 := branch ({29,17,13,11,5} : Finset ℕ) 37 41 gap37 case126 case135
  have case137 := branch ({29,17,13,11,5} : Finset ℕ) 31 37 gap31 case125 case136
  have case138 := leaf ({31,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,31,32,34,40,44,50,52,55,62,64,65,68,80,85,88,100,104,110,121,124,125,128,130,136,143,155,160,169,170,176,187,200,208,220,221,242,248,250,256,260,272,275,286,289,310,320,325,338,340,341,352,374,400,403,416,425,440,442,484,496,500,512,520,527,544,550,572,578,605,620,625,640,650,676,680,682,704,715,748,775,800,806,832,845,850,880,884,935,961,968,992,1000,1024,1040,1054,1088,1100,1105,1144,1156,1210,1240,1250,1280,1300,1331,1352,1360,1364,1375,1408,1430,1445,1496,1550,1573,1600,1612,1625,1664,1690,1700,1705,1760,1768,1859,1870,1922,1936,1984,2000,2015,2048,2057,2080,2108,2125,2176,2197,2200,2210,2288,2312,2420,2431,2480,2500,2560,2600,2635,2662] 37 1 0x400000080000000100000000010000000000000010000100000000000080100000000000000000000000000100000100000000000000000004012000010000000000002000100000010000020100000000800100010000000000010004000000000000400800000000000000000000010100000000000002100400000100000000020010010000002000004000000000000100000000000020004000010000000080110100000800000010000100000004010000000400000000000010010000000002100100000000400100010000010100000102000000800000000000110000000420010000004100000080000010000000080100000510000004010002100020000004100000410000810100110010000000000500020100090000004000010034002100400002400900110504000030010100080106010800810532004110012100134094110586532d36 (by decide) (by decide) (by decide +kernel)
  have case139 := leaf ({41,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,41,44,50,52,55,64,65,68,74,80,82,85,88,100,104,110,121,125,128,130,136,143,148,160,164,169,170,176,185,187,200,205,208,220,221,242,250,256,260,272,275,286,289,296,320,325,328,338,340,352,370,374,400,407,410,416,425,440,442,451,481,484,500,512,520,533,544,550,572,578,592,605,625,629,640,650,656,676,680,697,704,715,740,748,800,814,820,832,845,850,880,884,902,925,935,962,968,1000,1024,1025,1040,1066,1088,1100,1105,1144,1156,1184,1210,1250,1258,1280,1300,1312,1331,1352,1360,1369,1375,1394,1408,1430,1445,1480,1496,1517,1573,1600,1625,1628,1640,1664,1681,1690,1700,1760,1768,1804,1850,1859,1870,1924,1936,2000,2035,2048,2050,2057,2080,2125,2132,2176,2197,2200,2210,2255,2288,2312,2368,2405,2420,2431,2500,2516,2560,2600,2624,2662,2665] 43 0 0x24000000001000001000000000100000000001000100000000000000000801000200000000100000000000001000001000000008000000000040120000100000000001020000000000100000205000800000001000000000000000100100000000000004008040000000000100000000101000000000000001004020001000001001200000100000020000000000000200001000100000000200040000100040000820101000008000100100001000004040000000004000001000000100100000000021001000004000001000300000100000001040000008020000040001100000004200100104001000000000000101000000801020001100001040100220000200100041000004100200101001000120000000805000201048100000044000100140121000001024009001104040000300121000a0106110010810522004110012504130094132506532d36 (by decide) (by decide) (by decide +kernel)
  have case140 := leaf ({43,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,43,44,50,52,55,64,65,68,74,80,85,86,88,100,104,110,121,125,128,130,136,143,148,160,169,170,172,176,185,187,200,208,215,220,221,242,250,256,260,272,275,286,289,296,320,325,338,340,344,352,370,374,400,407,416,425,430,440,442,473,481,484,500,512,520,544,550,559,572,578,592,605,625,629,640,650,676,680,688,704,715,731,740,748,800,814,832,845,850,860,880,884,925,935,946,962,968,1000,1024,1040] 47 0 0x1000100000100000001040004008020000000001100001004200100004001000000000000101008000801000101100000040100220000200100041000804100000101001000120200000005004201008100000044000101140021000001024009001104040000308101000a0116010010810522004110016104130094192506532d36 (by decide) (by decide) (by decide +kernel)
  have case141 := leaf ({47,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,47,50,52,55,64,65,68,74,80,85,88,94,100,104,110,121,125,128,130,136,143,148,160,169,170,176,185,187,188,200,208,220,221,235,242,250,256,260,272,275,286,289,296,320,325,338,340,352,370,374,376,400,407,416,425,440,442,470,481,484,500,512,517,520,544,550,572,578,592,605,611,625,629,640,650,676,680,704,715,740,748,752,799,800,814,832,845,850,880,884,925,935,940,962,968,1000,1024,1034,1040,1088,1100,1105,1144,1156,1175,1184,1210,1222,1250,1258,1280,1300,1331,1352,1360,1369,1375,1408,1430,1445,1480,1496,1504,1573,1598,1600,1625,1628,1664,1690,1700,1739,1760,1768,1850,1859,1870,1880,1924,1936,2000,2035,2048,2057,2068,2080,2125,2176,2197,2200,2209,2210,2288,2312,2350,2368,2405,2420,2431,2444,2500,2516,2560,2585,2600,2662] 53 0 0x4000000000000001000200000100000000001000100000000000001000801000200000000100004000000001000001000000000000000000060120000100000000000020000000000100100201000800000001000000000000000100100000000001004008040000000000000000000101000008000000001004000001000000001200000140000020000000000000000101000100000000200040000100000000820101000008000000100001000004040000004004000001008000100100000000021001000000000001040100000100000001040000108020000000001100000004200100004001800000000001101000000801000001100000040100220008200100041000004100000121001000120040000005000201008100000144000100140021000001024009001104040800300101001a0106010010810522004110412104130094912506532d36 (by decide) (by decide) (by decide +kernel)
  have case142 := leaf ({53,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,53,55,64,65,68,74,80,85,88,100,104,106,110,121,125,128,130,136,143,148,160,169,170,176,185,187,200,208,212,220,221,242,250,256,260,265,272,275,286,289,296,320,325,338,340,352,370,374,400,407,416,424,425,440,442,481,484,500,512,520,530,544,550,572,578,583,592,605,625,629,640,650,676,680,689,704,715,740,748,800,814,832,845,848,850,880,884,901,925,935,962,968,1000,1024,1040,1060,1088,1100,1105,1144,1156,1166,1184,1210,1250,1258,1280,1300,1325,1331,1352,1360,1369,1375,1378,1408,1430,1445,1480,1496,1573,1600,1625,1628,1664,1690,1696,1700,1760,1768,1802,1850,1859,1870,1924,1936,1961,2000,2035,2048,2057,2080,2120,2125,2176,2197,2200,2210,2288,2312,2332,2368,2405,2420,2431,2500,2516,2560,2600,2650,2662] 59 0 0x4004000000000001000000000100000000001000100000000000000000801000200000000100000000100001000001000000000000000000040120000100000000000021000000000100000201000800000001000000000200000100100000000000004008040000000000040000000101000000000000001104000001000000001200000100000020000000000000000001000100000000200040000100000004820101000008200000100001000004040000000004000001000040100100000000021001000000100001000100000100000001040000008020000020001100000005200100004001000000000000101000000801000201100000040100220000200100841000004100040101001000120000000005000301008100000044000100140021000001024009021104040000301101000a01060100108105220045100121041300b4112506532d36 (by decide) (by decide) (by decide +kernel)
  have case143 := leaf ({59,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,55,59,64,65,68,74,80,85,88,100,104,110,118,121,125,128,130,136,143,148,160,169,170,176,185,187,200,208,220,221,236,242,250,256,260,272,275,286,289,295,296,320,325,338,340,352,370,374,400,407,416,425,440,442,472,481,484,500,512,520,544,550,572,578,590,592,605,625,629,640,649,650,676,680,704,715,740,748,767,800,814,832,845,850,880,884,925,935,944,962,968,1000,1003,1024,1040] 61 0 0x1000100000900000001040001008020000000001100000004200100004001000000008000101000000801000001100000060100220000200140041000004100000101001000120100000005000201008100000044000100140021000001824009001104041000300101000a0106010010810522404110012104130894112506532d36 (by decide) (by decide) (by decide +kernel)
  have case144 := leaf ({61,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,55,61,64,65,68,74,80,85,88,100,104,110,121,122,125,128,130,136,143,148,160,169,170,176,185,187,200,208,220,221,242,244,250,256,260,272,275,286,289,296,305,320,325,338,340,352,370,374,400,407,416,425,440,442,481,484,488,500,512,520,544,550,572,578,592,605,610,625,629,640,650,671,676,680,704,715,740,748,793,800,814,832,845,850,880,884,925,935,962,968,976,1000,1024,1037,1040,1088,1100,1105,1144,1156,1184,1210,1220,1250,1258,1280,1300,1331,1342,1352,1360,1369,1375,1408,1430,1445,1480,1496,1525,1573,1586,1600,1625,1628,1664,1690,1700,1760,1768,1850,1859,1870,1924,1936,1952,2000,2035,2048,2057,2074,2080,2125,2176,2197,2200,2210,2257,2288,2312,2368,2405,2420,2431,2440,2500,2516,2560,2600,2662,2684] 67 0 0x1000004000000000000001000000000100000000001000100000000000000100801000200000000100000000000001000001000000020000000000040120000100000000000020000000000104000201000800000001000000000001000100100000000000004008040000000000000000000101000000000000001004000001000000001200000100040020000000000020000001000100000000200040000100000000820101004008000000100001000004040000001004000001000000100100000000021001000000000001200100000100000101040000008020000000001100000004200100004001020000000000101000000801000001108000040100220004200100041000004100000101001001120000000005000201008100000044000100140021000201024009001104140000300101000a0106010010810526004110012104132094112506532d36 (by decide) (by decide) (by decide +kernel)
  have case145 := leaf ({67,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,55,64,65,67,68,74,80,85,88,100,104,110,121,125,128,130,134,136,143,148,160,169,170,176,185,187,200,208,220,221,242,250,256,260,268,272,275,286,289,296,320,325,335,338,340,352,370,374,400,407,416,425,440,442,481,484,500,512,520,536,544,550,572,578,592,605,625,629,640,650,670,676,680,704,715,737,740,748,800,814,832,845,850,871,880,884,925,935,962,968,1000,1024,1040] 71 0 0x1000100000100000001040000008020000000001100800004200100004001000000000000101200000801000001104000040100220000200100041000004101000101001000120000000005000201008100000044000100148021000001024009101104040000300101000a01060100108145220041100121041b0094112506532d36 (by decide) (by decide) (by decide +kernel)
  have case146 := leaf ({71,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,55,64,65,68,71,74,80,85,88,100,104,110,121,125,128,130,136,142,143,148,160,169,170,176,185,187,200,208,220,221,242,250,256,260,272,275,284,286,289,296,320,325,338,340,352,355,370,374,400,407,416,425,440,442,481,484,500,512,520,544,550,568,572,578,592,605,625,629,640,650,676,680,704,710,715,740,748,781,800,814,832,845,850,880,884,923,925,935,962,968,1000,1024,1040,1088,1100,1105,1136,1144,1156,1184,1207,1210,1250,1258,1280,1300,1331,1352,1360,1369,1375,1408,1420,1430,1445,1480,1496,1562,1573,1600,1625,1628,1664,1690,1700,1760,1768,1775,1846,1850,1859,1870,1924,1936,2000,2035,2048,2057,2080,2125,2176,2197,2200,2210,2272,2288,2312,2368,2405,2414,2420,2431,2500,2516,2560,2600,2627,2662] 73 0 0x4000000008000001000000000100000000001000100000000000000000801040200000000100000000000001000001000100000000000000040120000100000000000020000000000100000201000800000001000000000000000100100000000000004008044000000000000000008101000000000000001004000001000000001200000100000020040000000000000001000100000000200040100100000000820101000008000000100001000004040000000004800001000000100101000000021001000000000001000100000100000001040000008028000000001100000004200100004001000020000000101000000841000001100000040100220000200100041100004100000101001000120000000005000201008100000044000900140021000001025009001104040000300101000a0106010010c10522004110012104930094112506532d36 (by decide) (by decide) (by decide +kernel)
  have case147 := leaf ({73,37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,55,64,65,68,73,74,80,85,88,100,104,110,121,125,128,130,136,143,146,148,160,169,170,176,185,187,200,208,220,221,242,250,256,260,272,275,286,289,292,296,320,325,338,340,352,365,370,374,400,407,416,425,440,442,481,484,500,512,520,544,550,572,578,584,592,605,625,629,640,650,676,680,704,715,730,740,748,800,803,814,832,845,850,880,884,925,935,949,962,968,1000,1024,1040] 79 0 0x1000100000100000001040020008020000000001100000004200100004009000000000000101004000801000001100000040100220000200101041000004100000101001000120000000005000201008100000044200100140021000001124009001104040000300101000a0106010014810522004110012106130094112506532d36 (by decide) (by decide) (by decide +kernel)
  have case148 := leaf ({37,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,37,40,44,50,52,55,64,65,68,74,80,85,88,100,104,110,121,125,128,130,136,143,148,160,169,170,176,185,187,200,208,220,221,242,250,256,260,272,275,286,289,296,320,325,338,340,352,370,374,400,407,416,425,440,442,481,484,500,512,520,544,550,572,578,592,605,625,629,640,650,676,680,704,715,740,748,800,814,832,845,850,880,884,925,935,962,968,1000,1024,1040,1088,1100,1105,1144,1156,1184,1210,1250,1258,1280,1300,1331,1352,1360,1369,1375,1408,1430,1445,1480,1496,1573,1600,1625,1628,1664,1690,1700,1760,1768,1850,1859,1870,1924,1936,2000,2035,2048,2057,2080,2125,2176,2197,2200,2210,2288,2312,2368,2405,2420,2431,2500,2516,2560,2600,2662] 79 1 0x4000000000000001000000000100000000001000100000000000000000801000200000000100000000000001000001000000000000000000040120000100000000000020000000000100000201000800000001000000000000000100100000000000004008040000000000000000000101000000000000001004000001000000001200000100000020000000000000000001000100000000200040000100000000820101000008000000100001000004040000000004000001000000100100000000021001000000000001000100000100000001040000008020000000001100000004200100004001000000000000101000000801000001100000040100220000200100041000004100000101001000120000000005000201008100000044000100140021000001024009001104040000300101000a0106010010810522004110012104130094112506532d36 (by decide) (by decide) (by decide +kernel)
  have case149 := branch ({37,17,13,11,5} : Finset ℕ) 73 79 gap73 case147 case148
  have case150 := branch ({37,17,13,11,5} : Finset ℕ) 71 73 gap71 case146 case149
  have case151 := branch ({37,17,13,11,5} : Finset ℕ) 67 71 gap67 case145 case150
  have case152 := branch ({37,17,13,11,5} : Finset ℕ) 61 67 gap61 case144 case151
  have case153 := branch ({37,17,13,11,5} : Finset ℕ) 59 61 gap59 case143 case152
  have case154 := branch ({37,17,13,11,5} : Finset ℕ) 53 59 gap53 case142 case153
  have case155 := branch ({37,17,13,11,5} : Finset ℕ) 47 53 gap47 case141 case154
  have case156 := branch ({37,17,13,11,5} : Finset ℕ) 43 47 gap43 case140 case155
  have case157 := branch ({37,17,13,11,5} : Finset ℕ) 41 43 gap41 case139 case156
  have case158 := leaf ({43,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,43,44,50,52,55,64,65,68,80,82,85,86,88,100,104,110,121,125,128,130,136,143,160,164,169,170,172,176,187,200,205,208,215,220,221,242,250,256,260,272,275,286,289,320,325,328,338,340,344,352,374,400,410,416,425,430,440,442,451,473,484,500,512,520,533,544,550,559,572,578,605,625,640,650,656,676,680,688,697,704,715,731,748,800,820,832,845,850,860,880,884,902,935,946,968,1000,1024,1025,1040] 47 0 0x1000300000100000001000004008000000040001100001004200100100001000000000000100008000801020101100001040100020000200000041000804100200101001000100200000805004201040100000040000101140121000000024009001104040000308121000801161100008105220041100165001300941b0506532d36 (by decide) (by decide) (by decide +kernel)
  have case159 := leaf ({47,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,47,50,52,55,64,65,68,80,82,85,88,94,100,104,110,121,125,128,130,136,143,160,164,169,170,176,187,188,200,205,208,220,221,235,242,250,256,260,272,275,286,289,320,325,328,338,340,352,374,376,400,410,416,425,440,442,451,470,484,500,512,517,520,533,544,550,572,578,605,611,625,640,650,656,676,680,697,704,715,748,752,799,800,820,832,845,850,880,884,902,935,940,968,1000,1024,1025,1034,1040,1066,1088,1100,1105,1144,1156,1175,1210,1222,1250,1280,1300,1312,1331,1352,1360,1375,1394,1408,1430,1445,1496,1504,1573,1598,1600,1625,1640,1664,1681,1690,1700,1760,1768,1804,1859,1870,1880,1927,1936,2000,2048,2050,2057,2068,2080,2125,2132,2176,2197,2200,2209,2210,2255,2288,2312,2350,2420,2431,2444,2500,2560,2585,2600,2624,2662,2665] 53 0 0x2400000000100000100020000010000000000000010000000000000100080100000000000000000400000000100000100000000800000000006012000010000000000102000000000010010020500000000000100000000000000010080000000000100400800000000000010000000010100000000000000100402000100000100020000014000002000000000000000010100000000000020004000010004000080010100000800010010000100000004000000400400000000800010010000000002100100000400000104030000010000000100000010800000004000110000000420010010000180000000000110000000080102000110000104010002000820000004100000410020012100100010004000080500020104010000014000010014012100000002400900110404080030012100180106110000810522004110412500130094930506532d36 (by decide) (by decide) (by decide +kernel)
  have case160 := leaf ({53,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,50,52,53,55,64,65,68,80,82,85,88,100,104,106,110,121,125,128,130,136,143,160,164,169,170,176,187,200,205,208,212,220,221,242,250,256,260,265,272,275,286,289,320,325,328,338,340,352,374,400,410,416,424,425,440,442,451,484,500,512,520,530,533,544,550,572,578,583,605,625,640,650,656,676,680,689,697,704,715,748,800,820,832,845,848,850,880,884,901,902,935,968,1000,1024,1025,1040,1060,1066,1088,1100,1105,1144,1156,1166,1210,1250,1280,1300,1312,1325,1331,1352,1360,1375,1378,1394,1408,1430,1445,1496,1573,1600,1625,1640,1664,1681,1690,1696,1700,1760,1768,1802,1804,1859,1870,1936,2000,2048,2050,2057,2080,2120,2125,2132,2173,2176,2197,2200,2210,2255,2288,2312,2332,2420,2431,2500,2560,2600,2624,2650,2662,2665] 59 0 0x24004000001000001000000000100000000000000100000000000000000801000000000000000000000100001000001000000008000000000040120000120000000001021000000000100000205000000000001000000000000000100000000000000004008000000000000140000000101000000000000001104020001000001000200000100000020000000000000000001000000000000200040000100040004800101000008200100100001000000040000000004000000000040100100000000021001000004100001000300000100000001000000008000000060001100000005200100100001000000000000100000000801020201100001040100020000200000841000004100240101001000100000000805000301040100000040000100140121000000024009021104040000301121000801061100008105220045100125001300b4130506532d36 (by decide) (by decide) (by decide +kernel)
  have case161 := leaf ({59,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,50,52,55,59,64,65,68,80,82,85,88,100,104,110,118,121,125,128,130,136,143,160,164,169,170,176,187,200,205,208,220,221,236,242,250,256,260,272,275,286,289,295,320,325,328,338,340,352,374,400,410,416,425,440,442,451,472,484,500,512,520,533,544,550,572,578,590,605,625,640,649,650,656,676,680,697,704,715,748,767,800,820,832,845,850,880,884,902,935,944,968,1000,1003,1024,1025,1040] 61 0 0x100030000090000000100000100800000004000110000000420010010000100000000800010000000080102000110000106010002000020004004100000410020010100100010010000080500020104010000004000010014012100000082400900110404100030012100080106110000810522404110012500130894130506532d36 (by decide) (by decide) (by decide +kernel)
  have case162 := leaf ({61,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,50,52,55,61,64,65,68,80,82,85,88,100,104,110,121,122,125,128,130,136,143,160,164,169,170,176,187,200,205,208,220,221,242,244,250,256,260,272,275,286,289,305,320,325,328,338,340,352,374,400,410,416,425,440,442,451,484,488,500,512,520,533,544,550,572,578,605,610,625,640,650,656,671,676,680,697,704,715,748,793,800,820,832,845,850,880,884,902,935,968,976,1000,1024,1025,1037,1040] 67 0 0x120030000010000010100000000800000004000110000000420010010000102000000000010000000080102000110800104010002000420000004100000410020010100100110000000080500020104010000004000010014012100020002400900110414000030012100080106110000810526004110012500132094130506532d36 (by decide) (by decide) (by decide +kernel)
  have case163 := leaf ({67,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,50,52,55,64,65,67,68,80,82,85,88,100,104,110,121,125,128,130,134,136,143,160,164,169,170,176,187,200,205,208,220,221,242,250,256,260,268,272,275,286,289,320,325,328,335,338,340,352,374,400,410,416,425,440,442,451,484,500,512,520,533,536,544,550,572,578,605,625,640,650,656,670,676,680,697,704,715,737,748,800,820,832,845,850,871,880,884,902,935,968,1000,1024,1025,1040] 71 0 0x1000300000100000001000000008000000040001100800004200100100001000000000000100200000801020001104001040100020000200000041000004101200101001000100000000805000201040100000040000100148121000000024009101104040000300121000801061100008145220041100125001b0094130506532d36 (by decide) (by decide) (by decide +kernel)
  have case164 := leaf ({71,41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,50,52,55,64,65,68,71,80,82,85,88,100,104,110,121,125,128,130,136,142,143,160,164,169,170,176,187,200,205,208,220,221,242,250,256,260,272,275,284,286,289,320,325,328,338,340,352,355,374,400,410,416,425,440,442,451,484,500,512,520,533,544,550,568,572,578,605,625,640,650,656,676,680,697,704,710,715,748,781,800,820,832,845,850,880,884,902,923,935,968,1000,1024,1025,1040,1066,1088,1100,1105,1136,1144,1156,1207,1210,1250,1280,1300,1312,1331,1352,1360,1375,1394,1408,1420,1430,1445,1496,1562,1573,1600,1625,1640,1664,1681,1690,1700,1760,1768,1775,1804,1846,1859,1870,1936,2000,2048,2050,2057,2080,2125,2132,2176,2197,2200,2210,2255,2272,2288,2312,2414,2420,2431,2500,2560,2600,2624,2662,2665] 73 0 0x2400000000100000100000000010000000000000010000000000000000080104000000000000000000000000100000100010000800000000004012000010000000000102000000000010000020500000000000100000000000000010000000000000000400800400000000010000000810100000000000000100402000100000100020000010000002004000000000000000100000000000020004010010004000080010100000800010010000100000004000000000480000000000010010100000002100100000400000100030000010000000100000000800800004000110000000420010010000100002000000010000000084102000110000104010002000020000004110000410020010100100010000000080500020104010000004000090014012100000002500900110404000030012100080106110000c10522004110012500930094130506532d36 (by decide) (by decide) (by decide +kernel)
  have case165 := leaf ({41,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,41,44,50,52,55,64,65,68,80,82,85,88,100,104,110,121,125,128,130,136,143,160,164,169,170,176,187,200,205,208,220,221,242,250,256,260,272,275,286,289,320,325,328,338,340,352,374,400,410,416,425,440,442,451,484,500,512,520,533,544,550,572,578,605,625,640,650,656,676,680,697,704,715,748,800,820,832,845,850,880,884,902,935,968,1000,1024,1025,1040,1066,1088,1100,1105,1144,1156,1210,1250,1280,1300,1312,1331,1352,1360,1375,1394,1408,1430,1445,1496,1573,1600,1625,1640,1664,1681,1690,1700,1760,1768,1804,1859,1870,1936,2000,2048,2050,2057,2080,2125,2132,2176,2197,2200,2210,2255,2288,2312,2420,2431,2500,2560,2600,2624,2662,2665] 73 1 0x2400000000100000100000000010000000000000010000000000000000080100000000000000000000000000100000100000000800000000004012000010000000000102000000000010000020500000000000100000000000000010000000000000000400800000000000010000000010100000000000000100402000100000100020000010000002000000000000000000100000000000020004000010004000080010100000800010010000100000004000000000400000000000010010000000002100100000400000100030000010000000100000000800000004000110000000420010010000100000000000010000000080102000110000104010002000020000004100000410020010100100010000000080500020104010000004000010014012100000002400900110404000030012100080106110000810522004110012500130094130506532d36 (by decide) (by decide) (by decide +kernel)
  have case166 := branch ({41,17,13,11,5} : Finset ℕ) 71 73 gap71 case164 case165
  have case167 := branch ({41,17,13,11,5} : Finset ℕ) 67 71 gap67 case163 case166
  have case168 := branch ({41,17,13,11,5} : Finset ℕ) 61 67 gap61 case162 case167
  have case169 := branch ({41,17,13,11,5} : Finset ℕ) 59 61 gap59 case161 case168
  have case170 := branch ({41,17,13,11,5} : Finset ℕ) 53 59 gap53 case160 case169
  have case171 := branch ({41,17,13,11,5} : Finset ℕ) 47 53 gap47 case159 case170
  have case172 := branch ({41,17,13,11,5} : Finset ℕ) 43 47 gap43 case158 case171
  have case173 := leaf ({43,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,43,44,50,52,55,64,65,68,80,85,86,88,100,104,110,121,125,128,130,136,143,160,169,170,172,176,187,200,208,215,220,221,242,250,256,260,272,275,286,289,320,325,338,340,344,352,374,400,416,425,430,440,442,473,484,500,512,520,544,550,559,572,578,605,625,640,650,676,680,688,704,715,731,748,800,832,845,850,860,880,884,935,946,968,1000,1024,1040] 47 1 0x100010000010000000100000400800000000000110000100420010000000100000000000010000800080100010110000004010002000020000004100080410000010100100010020000000500420100010000004000010114002100000002400900110404000030810100080116010000810522004110016100130094190506532d36 (by decide) (by decide) (by decide +kernel)
  have case174 := leaf ({47,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,47,50,52,55,64,65,68,80,85,88,94,100,104,110,121,125,128,130,136,143,160,169,170,176,187,188,200,208,220,221,235,242,250,256,260,272,275,286,289,320,325,338,340,352,374,376,400,416,425,440,442,470,484,500,512,517,520,544,550,572,578,605,611,625,640,650,676,680,704,715,748,752,799,800,832,845,850,880,884,935,940,968,1000,1024,1034,1040,1088,1100,1105,1144,1156,1175,1210,1222,1250,1280,1300,1331,1352,1360,1375,1408,1430,1445,1496,1504,1573,1598,1600,1625,1664,1690,1700,1760,1768,1859,1870,1880,1936,2000,2048,2057,2068,2080,2125,2176,2197,2200,2209,2210,2288,2312,2350,2420,2431,2444,2500,2560,2585,2600,2662] 53 1 0x400000000000000100020000010000000000000010000000000000100080100000000000000000400000000100000100000000000000000006012000010000000000002000000000010010020100000000000100000000000000010000000000000100400800000000000000000000010100000000000000100400000100000000020000014000002000000000000000010100000000000020004000010000000080010100000800000010000100000004000000400400000000800010010000000002100100000000000104010000010000000100000010800000000000110000000420010000000180000000000110000000080100000110000004010002000820000004100000410000012100100010004000000500020100010000014000010014002100000002400900110404080030010100180106010000810522004110412100130094910506532d36 (by decide) (by decide) (by decide +kernel)
  have case175 := leaf ({53,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,53,55,64,65,68,80,85,88,100,104,106,110,121,125,128,130,136,143,160,169,170,176,187,200,208,212,220,221,242,250,256,260,265,272,275,286,289,320,325,338,340,352,374,400,416,424,425,440,442,484,500,512,520,530,544,550,572,578,583,605,625,640,650,676,680,689,704,715,748,800,832,845,848,850,880,884,901,935,968,1000,1024,1040,1060,1088,1100,1105,1144,1156,1166,1210,1250,1280,1300,1325,1331,1352,1360,1375,1378,1408,1430,1445,1496,1573,1600,1625,1664,1690,1696,1700,1760,1768,1802,1859,1870,1936,2000,2048,2057,2080,2120,2125,2176,2197,2200,2210,2288,2312,2332,2420,2431,2500,2560,2600,2650,2662] 59 1 0x4004000000000001000000000100000000000000100000000000000000801000000000000000000000100001000001000000000000000000040120000100000000000021000000000100000201000000000001000000000000000100000000000000004008000000000000040000000101000000000000001104000001000000000200000100000020000000000000000001000000000000200040000100000004800101000008200000100001000000040000000004000000000040100100000000021001000000100001000100000100000001000000008000000020001100000005200100000001000000000000100000000801000201100000040100020000200000841000004100040101001000100000000005000301000100000040000100140021000000024009021104040000301101000801060100008105220045100121001300b4110506532d36 (by decide) (by decide) (by decide +kernel)
  have case176 := leaf ({59,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,55,59,64,65,68,80,85,88,100,104,110,118,121,125,128,130,136,143,160,169,170,176,187,200,208,220,221,236,242,250,256,260,272,275,286,289,295,320,325,338,340,352,374,400,416,425,440,442,472,484,500,512,520,544,550,572,578,590,605,625,640,649,650,676,680,704,715,748,767,800,832,845,850,880,884,935,944,968,1000,1003,1024,1040,1088,1100,1105,1144,1156,1180,1210,1250,1280,1298,1300,1331,1352,1360,1375,1408,1430,1445,1475,1496,1534,1573,1600,1625,1664,1690,1700,1760,1768,1859,1870,1888,1936,2000,2006,2048,2057,2080,2125,2176,2197,2200,2210,2288,2312,2360,2420,2431,2500,2560,2596,2600,2662] 61 1 0x400000000000000110000000010000000000000010000000000000000080100000000000000100000000000100000100000000000000000004012000010000000000002000000000010000020100000000004100000000000000010000000000010000400800000000000000000000010100000000000000100400000100000000020000010000002000000000400000000100000800000020004000010000000080010100000800000014000100000004000000000400000010000010010000000002100100000000000100010000090000000100000100800000000000110000000420010000000100000000800010000000080100000110000006010002000020004004100000410000010100100010010000000500020100010000004000010014002100000082400900110404100030010100080106010000810522404110012100130894110506532d36 (by decide) (by decide) (by decide +kernel)
  have case177 := leaf ({61,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,55,61,64,65,68,80,85,88,100,104,110,121,122,125,128,130,136,143,160,169,170,176,187,200,208,220,221,242,244,250,256,260,272,275,286,289,305,320,325,338,340,352,374,400,416,425,440,442,484,488,500,512,520,544,550,572,578,605,610,625,640,650,671,676,680,704,715,748,793,800,832,845,850,880,884,935,968,976,1000,1024,1037,1040,1088,1100,1105,1144,1156,1210,1220,1250,1280,1300,1331,1342,1352,1360,1375,1408,1430,1445,1496,1525,1573,1586,1600,1625,1664,1690,1700,1760,1768,1859,1870,1936,1952,2000,2048,2057,2074,2080,2125,2176,2197,2200,2210,2288,2312,2420,2431,2440,2500,2560,2600,2662,2684] 67 1 0x100000400000000000000100000000010000000000000010000000000000010080100000000000000000000000000100000100000000000000000004012000010000000000002000000000010400020100000000000100000000000100010000000000000000400800000000000000000000010100000000000000100400000100000000020000010004002000000000002000000100000000000020004000010000000080010100400800000010000100000004000000100400000000000010010000000002100100000000000120010000010000010100000000800000000000110000000420010000000102000000000010000000080100000110800004010002000420000004100000410000010100100110000000000500020100010000004000010014002100020002400900110414000030010100080106010000810526004110012100132094110506532d36 (by decide) (by decide) (by decide +kernel)
  have case178 := leaf ({67,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,55,64,65,67,68,80,85,88,100,104,110,121,125,128,130,134,136,143,160,169,170,176,187,200,208,220,221,242,250,256,260,268,272,275,286,289,320,325,335,338,340,352,374,400,416] 71 1 0x1000100000040000100148021000000024009101104040000300101000801060100008145220041100121001b0094110506532d36 (by decide) (by decide) (by decide +kernel)
  have case179 := leaf ({71,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,55,64,65,68,71,80,85,88,100,104,110,121,125,128,130,136,142,143,160,169,170,176,187,200,208,220,221,242,250,256,260,272,275,284,286,289,320,325,338,340,352,355,374,400,416,425,440,442,484,500,512,520,544,550,568,572,578,605,625,640,650,676,680,704,710,715,748,781,800,832,845,850,880,884,923,935,968,1000,1024,1040,1088,1100,1105,1136,1144,1156,1207,1210,1250,1280,1300,1331,1352,1360,1375,1408,1420,1430,1445,1496,1562,1573,1600,1625,1664,1690,1700,1760,1768,1775,1846,1859,1870,1936,2000,2048,2057,2080,2125,2176,2197,2200,2210,2272,2288,2312,2414,2420,2431,2500,2560,2600,2662] 73 1 0x400000000000000100000000010000000000000010000000000000000080104000000000000000000000000100000100010000000000000004012000010000000000002000000000010000020100000000000100000000000000010000000000000000400800400000000000000000810100000000000000100400000100000000020000010000002004000000000000000100000000000020004010010000000080010100000800000010000100000004000000000480000000000010010100000002100100000000000100010000010000000100000000800800000000110000000420010000000100002000000010000000084100000110000004010002000020000004110000410000010100100010000000000500020100010000004000090014002100000002500900110404000030010100080106010000c10522004110012100930094110506532d36 (by decide) (by decide) (by decide +kernel)
  have case180 := leaf ({73,17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,55,64,65,68,73,80,85,88,100,104,110,121,125,128,130,136,143,146,160,169,170,176,187,200,208,220,221,242,250,256,260,272,275,286,289,292,320,325,338,340,352,365,374,400,416,425,440,442,484,500,512,520,544,550,572,578,584,605,625,640,650,676,680,704,715,730,748,800,803,832,845,850,880,884,935,949,968,1000,1024,1040] 79 1 0x100010000010000000100002000800000000000110000000420010000000900000000000010000400080100000110000004010002000020000104100000410000010100100010000000000500020100010000004020010014002100000012400900110404000030010100080106010004810522004110012102130094110506532d36 (by decide) (by decide) (by decide +kernel)
  have case181 := leaf ({17,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,17,20,22,25,26,32,34,40,44,50,52,55,64,65,68,80,85,88,100,104,110,121,125,128,130,136,143,160,169,170,176,187,200,208,220,221,242,250,256,260,272,275,286,289,320,325,338,340,352,374,400,416,425,440,442,484,500,512,520,544,550,572,578,605,625,640,650,676,680,704,715,748,800,832,845,850,880,884,935,968,1000,1024,1040,1088,1100,1105,1144,1156,1210,1250,1280,1300,1331,1352,1360,1375,1408,1430,1445,1496,1573,1600,1625,1664,1690,1700,1760,1768,1859,1870,1936,2000,2048,2057,2080,2125,2176,2197,2200,2210,2288,2312,2420,2431,2500,2560,2600,2662] 79 2 0x400000000000000100000000010000000000000010000000000000000080100000000000000000000000000100000100000000000000000004012000010000000000002000000000010000020100000000000100000000000000010000000000000000400800000000000000000000010100000000000000100400000100000000020000010000002000000000000000000100000000000020004000010000000080010100000800000010000100000004000000000400000000000010010000000002100100000000000100010000010000000100000000800000000000110000000420010000000100000000000010000000080100000110000004010002000020000004100000410000010100100010000000000500020100010000004000010014002100000002400900110404000030010100080106010000810522004110012100130094110506532d36 (by decide) (by decide) (by decide +kernel)
  have case182 := branch ({17,13,11,5} : Finset ℕ) 73 79 gap73 case180 case181
  have case183 := branch ({17,13,11,5} : Finset ℕ) 71 73 gap71 case179 case182
  have case184 := branch ({17,13,11,5} : Finset ℕ) 67 71 gap67 case178 case183
  have case185 := branch ({17,13,11,5} : Finset ℕ) 61 67 gap61 case177 case184
  have case186 := branch ({17,13,11,5} : Finset ℕ) 59 61 gap59 case176 case185
  have case187 := branch ({17,13,11,5} : Finset ℕ) 53 59 gap53 case175 case186
  have case188 := branch ({17,13,11,5} : Finset ℕ) 47 53 gap47 case174 case187
  have case189 := branch ({17,13,11,5} : Finset ℕ) 43 47 gap43 case173 case188
  have case190 := branch ({17,13,11,5} : Finset ℕ) 41 43 gap41 case172 case189
  have case191 := branch ({17,13,11,5} : Finset ℕ) 37 41 gap37 case157 case190
  have case192 := branch ({17,13,11,5} : Finset ℕ) 31 37 gap31 case138 case191
  have case193 := branch ({17,13,11,5} : Finset ℕ) 29 31 gap29 case137 case192
  have case194 := branch ({17,13,11,5} : Finset ℕ) 23 29 gap23 case124 case193
  have case195 := branch ({17,13,11,5} : Finset ℕ) 19 23 gap19 case87 case194
  have case196 := leaf ({23,19,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,19,20,22,23,25,26,32,38,40,44,46,50,52,55,64,65,76,80,88,92,95,100,104,110,115,121,125,128,130,143,152,160,169,176,184,190,200,208,209,220,230,242,247,250,253,256,260,275,286,299,304,320,325,338,352,361,368,380,400,416,418,437,440,460,475,484,494,500,506,512,520,529,550,572,575,598,605,608,625,640,650,676,704,715,722,736,760,800,832,836,845,874,880,920,950,968,988,1000,1012,1024,1040,1045,1058,1100,1144,1150,1196,1210,1216,1235,1250,1265,1280,1300,1331,1352,1375,1408,1430,1444,1472,1495,1520,1573,1600,1625,1664,1672,1690,1748,1760,1805,1840,1859,1900,1936,1976,2000,2024,2048,2080,2090,2116,2185,2197,2200,2288,2299,2300,2375,2392,2420,2432,2470,2500,2530,2560,2600,2645,2662] 29 1 0x400020000000000100000000010000000400000010000000400000000100100000010000800000000000000000180100000000000000000000012002000000000000000010000004010000000100000100000100000100000000010000000010000000000800010000000020000000000100100000000000000400010100000000020000010000002000000000000100000080000100000010004000010000000080000100000800000010000100020004000800010400100000000000410000000000100000000004002100010010010010000100004000000100000000010400000020110000000100000000010000010004080100000010000004010002000120400000900000400002010104104010080010000120000500010000100102010004002100010800400800112484004010030100410102010100800522084110910110030094514106d92d36 (by decide) (by decide) (by decide +kernel)
  have case197 := leaf ({29,19,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,19,20,22,25,26,29,32,38,40,44,50,52,55,58,64,65,76,80,88,95,100,104,110,116,121,125,128,130,143,145,152,160,169,176,190,200,208,209,220,232,242,247,250,256,260,275,286,290,304,319,320,325,338,352,361,377,380,400,416,418,440,464,475,484,494,500,512,520,550,551,572,580,605,608,625,638,640,650,676,704,715,722,725,754,760,800,832,836,841,845,880,928,950,968,988,1000,1024,1040,1045] 31 1 0x2100010000010010000100004000010000000000010000000022110000000100000000010400000024080100000010000004014002000120000010100000c00000010100104010080100000100000500010000120002010004002180010004400800110484010010030100400102010102800522104110810110030494114126592d36 (by decide) (by decide) (by decide +kernel)
  have case198 := leaf ({31,19,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,19,20,22,25,26,31,32,38,40,44,50,52,55,62,64,65,76,80,88,95,100,104,110,121,124,125,128,130,143,152,155,160,169,176,190,200,208,209,220,242,247,248,250,256,260,275,286,304,310,320,325,338,341,352,361,380,400,403,416,418] 37 1 0x500090000100002010024002100410000400800110584000010030100400102010900800532004110810110034094114186592d36 (by decide) (by decide) (by decide +kernel)
  have case199 := leaf ({37,19,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,19,20,22,25,26,32,37,38,40,44,50,52,55,64,65,74,76,80,88,95,100,104,110,121,125,128,130,143,148,152,160,169,176,185,190,200,208,209,220,242,247,250,256,260,275,286,296,304,320,325,338,352,361,370,380,400,407,416,418] 41 1 0x500810000100402010004002100010100400800110484000010030100420102010110800522004110810114030094116106592d36 (by decide) (by decide) (by decide +kernel)
  have case200 := leaf ({19,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,19,20,22,25,26,32,38,40,44,50,52,55,64,65,76,80,88,95,100,104,110,121,125,128,130,143,152,160,169,176,190,200,208,209,220,242,247,250,256,260,275,286,304,320,325,338,352,361,380,400,416,418,440,475,484,494,500,512,520,550,572,605,608,625,640,650,676,704,715,722,760,800,832,836,845,880,950,968,988,1000,1024,1040,1045,1100,1144,1210,1216,1235,1250,1280,1300,1331,1352,1375,1408,1430,1444,1520,1573,1600,1625,1664,1672,1690,1760,1805,1859,1900,1936,1976,2000,2048,2080,2090,2197,2200,2288,2299,2375,2420,2432,2470,2500,2560,2600,2662] 41 2 0x400000000000000100000000010000000000000010000000400000000100100000000000800000000000000000080100000000000000000000012000000000000000000000000004010000000100000000000100000100000000010000000010000000000800000000000020000000000100000000000000000400010100000000020000010000002000000000000100000000000000000010004000010000000080000100000800000010000100000004000800010400000000000000010000000000100000000000002100010000010010000100004000000000000000010000000020110000000100000000010000000004080100000010000004010002000120000000100000400000010100104010080000000100000500010000100002010004002100010000400800110484000010030100400102010100800522004110810110030094114106592d36 (by decide) (by decide) (by decide +kernel)
  have case201 := branch ({19,13,11,5} : Finset ℕ) 37 41 gap37 case199 case200
  have case202 := branch ({19,13,11,5} : Finset ℕ) 31 37 gap31 case198 case201
  have case203 := branch ({19,13,11,5} : Finset ℕ) 29 31 gap29 case197 case202
  have case204 := branch ({19,13,11,5} : Finset ℕ) 23 29 gap23 case196 case203
  have case205 := leaf ({31,29,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,29,31,32,40,44,46,50,52,55,58,62,64,65,80,88,92,100,104,110,115,116,121,124,125,128,130,143,145,155,160,169,176,184,200,208,220,230,232,242,248,250,253,256,260,275,286,290,299,310,319,320,325,338,341,352,368,377,400,403,416] 37 0 0x1000900000201000100240021804008044008001125040140100101000101020108028005321841101101000344945101a6d12d36 (by decide) (by decide) (by decide +kernel)
  have case206 := leaf ({29,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,29,32,40,44,46,50,52,55,58,64,65,80,88,92,100,104,110,115,116,121,125,128,130,143,145,160,169,176,184,200,208,220,230,232,242,250,253,256,260,275,286,290,299,319,320,325,338,352,368,377,400,416,440,460,464,484,500,506,512,520,529,550,572,575,580,598,605,625,638,640,650,667,676,704,715,725,736,754,800,832,841,845,880,920,928,968,1000,1012,1024,1040,1058,1100,1144,1150,1160,1196,1210,1250,1265,1276,1280,1300,1331,1334,1352,1375,1408,1430,1450,1472,1495,1508,1573,1595,1600,1625,1664,1682,1690,1760,1840,1856,1859,1885,1936,2000,2024,2048,2080,2116,2197,2200,2288,2300,2320,2392,2420,2500,2530,2552,2560,2600,2645,2662,2668] 37 1 0x10400020000000000100000000010100000400000010000000000000000000100000010000000000000000010000100100000000000000000000012000000000000000000010000000010000000100000100000100000000000000010000000000002000000900010000000000000000000100000000000000000404000100000000020000010800002000000000000000100080000100000400004000010000000080000100004800000010000110020004000000000400100000000100410000000000100000000004000100010010010000000100000000010100000000010000000022010000000100000000000400010020080100000010080004014002000020400010900000400002010104100010000110000100000100010000020100010004002180000804400800112404014010010100010102010002800522184110110100030494510126d12d36 (by decide) (by decide) (by decide +kernel)
  have case207 := branch ({29,23,13,11,5} : Finset ℕ) 31 37 gap31 case205 case206
  have case208 := leaf ({31,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,31,32,40,44,46,50,52,55,62,64,65,80,88,92,100,104,110,115,121,124,125,128,130,143,155,160,169,176,184,200,208,220,230,242,248,250,253,256,260,275,286,299,310,320,325,338,341,352,368,400,403,416,440,460,484,496,500,506,512,520,529,550,572,575,598,605,620,625,640,650,676,682,704,713,715,736,775,800,806,832,845,880,920,961,968,992,1000,1012,1024,1040] 37 1 0x1000100100101000001020000000001000000000100000000200100000041000000800000000100000a0100000410000004010002100020400000900000400002010104110010000010000100000100090000000100010024002100400800400800112504004010010100010102010800800532084110110100034094510186d12d36 (by decide) (by decide) (by decide +kernel)
  have case209 := leaf ({41,37,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,37,40,41,44,46,50,52,55,64,65,74,80,82,88,92,100,104,110,115,121,125,128,130,143,148,160,164,169,176,184,185,200,205,208,220,230,242,250,253,256,260,275,286,296,299,320,325,328,338,352,368,370,400,407,410,416,440,451,460,481,484,500,506,512,520,529,533,550,572,575,592,598,605,625,640,650,656,676,704,715,736,740,800,814,820,832,845,851,880,902,920,925,943,962,968,1000,1012,1024,1025,1040] 43 0 0x100030010010000000104000080002100004000010000000820010010400100000000000000110000080100000010000104010002000020410000900000400022010104100012000010080100000104810000000500010004012100000900400800112404004010012100030102110010800522084110110504030094532106d12d36 (by decide) (by decide) (by decide +kernel)
  have case210 := leaf ({37,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,37,40,44,46,50,52,55,64,65,74,80,88,92,100,104,110,115,121,125,128,130,143,148,160,169,176,184,185,200,208,220,230,242,250,253,256,260,275,286,296,299,320,325,338,352,368,370,400,407,416,440,460,481,484,500,506,512,520,529,550,572,575,592,598,605,625,640,650,676,704,715,736,740,800,814,832,845,851,880,920,925,962,968,1000,1012,1024,1040,1058,1100,1144,1150,1184,1196,1210,1250,1265,1280,1300,1331,1352,1369,1375,1408,1430,1472,1480,1495,1573,1600,1625,1628,1664,1690,1702,1760,1840,1850,1859,1924,1936,2000,2024,2035,2048,2080,2116,2197,2200,2288,2300,2368,2392,2405,2420,2500,2530,2560,2600,2645,2662] 43 1 0x400020000000000100000000010000000400000010000000000000000000100020010000010000000000000000100100000000000000000000012000000000000000000010000000010000000100080100000100000000000000010010000000000000000804010000000000000000000100000000000000400400000100000000120000010000002000000000000000000080010100000000004000010000000082000100000800000010000100020004000000000400100100000000410000000000100000000004000100010010010000000104000000002100000000010000000820010000400100000000000000110000080100000010000004010002000020410000900000400002010104100012000010000100000100810000000500010004002100000900400800112404004010010100030102010010800522084110110104030094512106d12d36 (by decide) (by decide) (by decide +kernel)
  have case211 := branch ({37,23,13,11,5} : Finset ℕ) 41 43 gap41 case209 case210
  have case212 := leaf ({41,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,40,41,44,46,50,52,55,64,65,80,82,88,92,100,104,110,115,121,125,128,130,143,160,164,169,176,184,200,205,208,220,230,242,250,253,256,260,275,286,299,320,325,328,338,352,368,400,410,416,440,451,460,484,500,506,512,520,529,533,550,572,575,598,605,625,640,650,656,676,704,715,736,800,820,832,845,880,902,920,943,968,1000,1012,1024,1025,1040,1058,1066,1100,1144,1150,1196,1210,1250,1265,1280,1300,1312,1331,1352,1375,1408,1430,1472,1495,1573,1600,1625,1640,1664,1681,1690,1760,1804,1840,1859,1886,1936,2000,2024,2048,2050,2080,2116,2132,2197,2200,2255,2288,2300,2392,2420,2500,2530,2560,2600,2624,2645,2662,2665] 43 1 0x2400020000100000100000000010000000400000010000000000000000000100000010000000000000000000000100100000000800000000000012000000000000000100010000000010000000500000100000100000000000000010000000000004000000800010000000010000000000100000000000000000402000100000100020000010000002000000000000000000080000100000000004000010000000080000100000800010010000100020004000000000400100000000000410000000000100000000404000100030010010000000100000080000100004000010000000020010010000100000000000000010000080100000010000104010002000020400000900000400022010104100010000010080100000104010000000100010004012100000800400800112404004010012100010102110000800522084110110500030094530106d12d36 (by decide) (by decide) (by decide +kernel)
  have case213 := leaf ({43,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,40,43,44,46,50,52,55,64,65,80,86,88,92,100,104,110,115,121,125,128,130,143,160,169,172,176,184,200,208,215,220,230,242,250,253,256,260,275,286,299,320,325,338,344,352,368,400,416] 47 1 0x100010000000100010104002100000800400800112404004010810100010112010000800522084110114100030094590106d12d36 (by decide) (by decide) (by decide +kernel)
  have case214 := leaf ({47,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,40,44,46,47,50,52,55,64,65,80,88,92,94,100,104,110,115,121,125,128,130,143,160,169,176,184,188,200,208,220,230,235,242,250,253,256,260,275,286,299,320,325,338,352,368,376,400,416,440,460,470,484,500,506,512,517,520,529,550,572,575,598,605,611,625,640,650,676,704,715,736,752,800,832,845,880,920,940,968,1000,1012,1024,1034,1040] 53 1 0x104010010010000000100000010000100000000010000000020010000000100000000000100010000080100000010000004010002000820400000900000400002012104100010004010000100000100010000010100010004002100000800400800112404084010010100110102010000800522084110510100030094d10106d12d36 (by decide) (by decide) (by decide +kernel)
  have case215 := leaf ({53,23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,40,44,46,50,52,53,55,64,65,80,88,92,100,104,106,110,115,121,125,128,130,143,160,169,176,184,200,208,212,220,230,242,250,253,256,260,265,275,286,299,320,325,338,352,368,400,416,424,440,460,484,500,506,512,520,529,530,550,572,575,583,598,605,625,640,650,676,689,704,715,736,800,832,845,848,880,920,968,1000,1012,1024,1040] 59 1 0x1000100100100000001000000000001000000000100000001200100000001000000000000000100000801000200100000040100020000204000809000004000060101041000100000100001000101000100000001000100040021000008004008021124040040101101000101020100008005220845101101000300b4510106d12d36 (by decide) (by decide) (by decide +kernel)
  have case216 := leaf ({23,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,23,25,26,32,40,44,46,50,52,55,64,65,80,88,92,100,104,110,115,121,125,128,130,143,160,169,176,184,200,208,220,230,242,250,253,256,260,275,286,299,320,325,338,352,368,400,416,440,460,484,500,506,512,520,529,550,572,575,598,605,625,640,650,676,704,715,736,800,832,845,880,920,968,1000,1012,1024,1040,1058,1100,1144,1150,1196,1210,1250,1265,1280,1300,1331,1352,1375,1408,1430,1472,1495,1573,1600,1625,1664,1690,1760,1840,1859,1936,2000,2024,2048,2080,2116,2197,2200,2288,2300,2392,2420,2500,2530,2560,2600,2645,2662] 59 2 0x400020000000000100000000010000000400000010000000000000000000100000010000000000000000000000100100000000000000000000012000000000000000000010000000010000000100000100000100000000000000010000000000000000000800010000000000000000000100000000000000000400000100000000020000010000002000000000000000000080000100000000004000010000000080000100000800000010000100020004000000000400100000000000410000000000100000000004000100010010010000000100000000000100000000010000000020010000000100000000000000010000080100000010000004010002000020400000900000400002010104100010000010000100000100010000000100010004002100000800400800112404004010010100010102010000800522084110110100030094510106d12d36 (by decide) (by decide) (by decide +kernel)
  have case217 := branch ({23,13,11,5} : Finset ℕ) 53 59 gap53 case215 case216
  have case218 := branch ({23,13,11,5} : Finset ℕ) 47 53 gap47 case214 case217
  have case219 := branch ({23,13,11,5} : Finset ℕ) 43 47 gap43 case213 case218
  have case220 := branch ({23,13,11,5} : Finset ℕ) 41 43 gap41 case212 case219
  have case221 := branch ({23,13,11,5} : Finset ℕ) 37 41 gap37 case211 case220
  have case222 := branch ({23,13,11,5} : Finset ℕ) 31 37 gap31 case208 case221
  have case223 := branch ({23,13,11,5} : Finset ℕ) 29 31 gap29 case207 case222
  have case224 := leaf ({31,29,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,29,31,32,40,44,50,52,55,58,62,64,65,80,88,100,104,110,116,121,124,125,128,130,143,145,155,160,169,176,200,208,220,232,242,248,250,256,260,275,286,290,310,319,320,325,338,341,352,377,400,403,416] 37 1 0x1000900000200000100240021804000044008001105040100100101000001020108028005321041100101000344941101a6512d36 (by decide) (by decide) (by decide +kernel)
  have case225 := leaf ({37,29,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,29,32,37,40,44,50,52,55,58,64,65,74,80,88,100,104,110,116,121,125,128,130,143,145,148,160,169,176,185,200,208,220,232,242,250,256,260,275,286,290,296,319,320,325,338,352,370,377,400,407,416,440,464,481,484,500,512,520,550,572,580,592,605,625,638,640,650,676,704,715,725,740,754,800,814,832,841,845,880,925,928,962,968,1000,1024,1040,1073,1100,1144,1160,1184,1210,1250,1276,1280,1300,1331,1352,1369,1375,1408,1430,1450,1480,1508,1573,1595,1600,1625,1628,1664,1682,1690,1760,1850,1856,1859,1885,1924,1936,2000,2035,2048,2080,2146,2197,2200,2288,2320,2368,2405,2420,2500,2552,2560,2600,2662] 41 1 0x400000000000000100000000010100000000000010000000000000000000100020000000010000000000010000000100000000000000000000012000000000000400000000000000010000000100080000000100000000000000010010000000002000000904000000000000000000000100000000000000000404000100000000120000010800002000000000000000100000010000000400004000010000000082000100000800000010000110000004000000000400000100000100010000000000100000020000000100010000010000000104000000012000000000010000000022010000400100000000000400100020080100000010000004014002000020010010100000400000010100100012000100000100000100810000020400010004002180000104400800110404010010010100020102010012800522104110010104030494112126512d36 (by decide) (by decide) (by decide +kernel)
  have case226 := leaf ({41,29,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,29,32,40,41,44,50,52,55,58,64,65,80,82,88,100,104,110,116,121,125,128,130,143,145,160,164,169,176,200,205,208,220,232,242,250,256,260,275,286,290,319,320,325,328,338,352,377,400,410,416,440,451,464,484,500,512,520,533,550,572,580,605,625,638,640,650,656,676,704,715,725,754,800,820,832,841,845,880,902,928,968,1000,1024,1025,1040] 43 1 0x100030000010000000100000000010000004000010000000022010010000100000000000400000020080100000010000104014002000020000010100000400020010100100010000100080100000104010000020000010004012180000004400800110404010010012100000102110002800522104110010500030494130126512d36 (by decide) (by decide) (by decide +kernel)
  have case227 := leaf ({43,29,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,29,32,40,43,44,50,52,55,58,64,65,80,86,88,100,104,110,116,121,125,128,130,143,145,160,169,172,176,200,208,215,220,232,242,250,256,260,275,286,290,319,320,325,338,344,352,377,400,416] 47 1 0x100010000020000010104002180000004400800110404010010810100000112010002800522104110014100030494190126512d36 (by decide) (by decide) (by decide +kernel)
  have case228 := leaf ({29,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,29,32,40,44,50,52,55,58,64,65,80,88,100,104,110,116,121,125,128,130,143,145,160,169,176,200,208,220,232,242,250,256,260,275,286,290,319,320,325,338,352,377,400,416,440,464,484,500,512,520,550,572,580,605,625,638,640,650,676,704,715,725,754,800,832,841,845,880,928,968,1000,1024,1040,1100,1144,1160,1210,1250,1276,1280,1300,1331,1352,1375,1408,1430,1450,1508,1573,1595,1600,1625,1664,1682,1690,1760,1856,1859,1885,1936,2000,2048,2080,2197,2200,2288,2320,2420,2500,2552,2560,2600,2662] 47 2 0x400000000000000100000000010100000000000010000000000000000000100000000000000000000000010000000100000000000000000000012000000000000000000000000000010000000100000000000100000000000000010000000000002000000900000000000000000000000100000000000000000404000100000000020000010800002000000000000000100000000000000400004000010000000080000100000800000010000110000004000000000400000000000100010000000000100000000000000100010000010000000100000000010000000000010000000022010000000100000000000400000020080100000010000004014002000020000010100000400000010100100010000100000100000100010000020000010004002180000004400800110404010010010100000102010002800522104110010100030494110126512d36 (by decide) (by decide) (by decide +kernel)
  have case229 := branch ({29,13,11,5} : Finset ℕ) 43 47 gap43 case227 case228
  have case230 := branch ({29,13,11,5} : Finset ℕ) 41 43 gap41 case226 case229
  have case231 := branch ({29,13,11,5} : Finset ℕ) 37 41 gap37 case225 case230
  have case232 := branch ({29,13,11,5} : Finset ℕ) 31 37 gap31 case224 case231
  have case233 := leaf ({31,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,31,32,40,44,50,52,55,62,64,65,80,88,100,104,110,121,124,125,128,130,143,155,160,169,176,200,208,220,242,248,250,256,260,275,286,310,320,325,338,341,352,400,403,416,440,484,496,500,512,520,550,572,605,620,625,640,650,676,682,704,715,775,800,806,832,845,880,961,968,992,1000,1024,1040,1100,1144,1210,1240,1250,1280,1300,1331,1352,1364,1375,1408,1430,1550,1573,1600,1612,1625,1664,1690,1705,1760,1859,1922,1936,1984,2000,2015,2048,2080,2197,2200,2288,2420,2480,2500,2560,2600,2662] 37 2 0x400000000000000100000000010000000000000010000100000000000000100000000000000000000000000000000100000000000000000000012000000000000000000000000000010000000100000000800100010000000000010004000000000000000800000000000000000000000100000000000002000400000100000000020010010000002000004000000000000000000000000000004000010000000080100100000800000010000100000004010000000400000000000000010000000000100000000000000100010000010100000102000000000000000000010000000020010000004100000080000000000000080100000410000004010002100020000000100000400000010100110010000000000100000100090000000000010024002100400000400800110504000010010100000102010800800532004110010100034094110186512d36 (by decide) (by decide) (by decide +kernel)
  have case234 := leaf ({41,37,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,37,40,41,44,50,52,55,64,65,74,80,82,88,100,104,110,121,125,128,130,143,148,160,164,169,176,185,200,205,208,220,242,250,256,260,275,286,296,320,325,328,338,352,370,400,407,410,416,440,451,481,484,500,512,520,533,550,572,592,605,625,640,650,656,676,704,715,740,800,814,820,832,845,880,902,925,962,968,1000,1024,1025,1040,1066,1100,1144,1184,1210,1250,1280,1300,1312,1331,1352,1369,1375,1408,1430,1480,1517,1573,1600,1625,1628,1640,1664,1681,1690,1760,1804,1850,1859,1924,1936,2000,2035,2048,2050,2080,2132,2197,2200,2255,2288,2368,2405,2420,2500,2560,2600,2624,2662,2665] 43 1 0x2400000000100000100000000010000000000000010000000000000000000100020000000010000000000000000000100000000800000000000012000000000000000100000000000010000000500080000000100000000000000010010000000000000000804000000000010000000000100000000000000000402000100000100120000010000002000000000000020000000010000000000004000010000000082000100000800010010000100000004000000000400000100000000010000000000100000000400000100030000010000000104000000002000004000010000000020010010400100000000000000100000080100000010000104010002000020010000100000400020010100100012000000080100000104810000000400010004012100000100400800110404000010012100020102110010800522004110010504030094132106512d36 (by decide) (by decide) (by decide +kernel)
  have case235 := leaf ({43,37,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,37,40,43,44,50,52,55,64,65,74,80,86,88,100,104,110,121,125,128,130,143,148,160,169,172,176,185,200,208,215,220,242,250,256,260,275,286,296,320,325,338,344,352,370,400,407,416] 47 1 0x100810000000400010104002100000100400800110404000010810100020112010010800522004110014104030094192106512d36 (by decide) (by decide) (by decide +kernel)
  have case236 := leaf ({47,37,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,37,40,44,47,50,52,55,64,65,74,80,88,94,100,104,110,121,125,128,130,143,148,160,169,176,185,188,200,208,220,235,242,250,256,260,275,286,296,320,325,338,352,370,376,400,407,416,440,470,481,484,500,512,517,520,550,572,592,605,611,625,640,650,676,704,715,740,752,800,814,832,845,880,925,940,962,968,1000,1024,1034,1040] 53 1 0x104010000010000000104000010002000000000010000000020010000400100000000000100100000080100000010000004010002000820010000100000400000012100100012004000000100000100810000010400010004002100000100400800110404080010010100120102010010800522004110410104030094912106512d36 (by decide) (by decide) (by decide +kernel)
  have case237 := leaf ({37,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,37,40,44,50,52,55,64,65,74,80,88,100,104,110,121,125,128,130,143,148,160,169,176,185,200,208,220,242,250,256,260,275,286,296,320,325,338,352,370,400,407,416,440,481,484,500,512,520,550,572,592,605,625,640,650,676,704,715,740,800,814,832,845,880,925,962,968,1000,1024,1040,1100,1144,1184,1210,1250,1280,1300,1331,1352,1369,1375,1408,1430,1480,1573,1600,1625,1628,1664,1690,1760,1850,1859,1924,1936,2000,2035,2048,2080,2197,2200,2288,2368,2405,2420,2500,2560,2600,2662] 53 2 0x400000000000000100000000010000000000000010000000000000000000100020000000010000000000000000000100000000000000000000012000000000000000000000000000010000000100080000000100000000000000010010000000000000000804000000000000000000000100000000000000000400000100000000120000010000002000000000000000000000010000000000004000010000000082000100000800000010000100000004000000000400000100000000010000000000100000000000000100010000010000000104000000002000000000010000000020010000400100000000000000100000080100000010000004010002000020010000100000400000010100100012000000000100000100810000000400010004002100000100400800110404000010010100020102010010800522004110010104030094112106512d36 (by decide) (by decide) (by decide +kernel)
  have case238 := branch ({37,13,11,5} : Finset ℕ) 47 53 gap47 case236 case237
  have case239 := branch ({37,13,11,5} : Finset ℕ) 43 47 gap43 case235 case238
  have case240 := branch ({37,13,11,5} : Finset ℕ) 41 43 gap41 case234 case239
  have case241 := leaf ({43,41,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,41,43,44,50,52,55,64,65,80,82,86,88,100,104,110,121,125,128,130,143,160,164,169,172,176,200,205,208,215,220,242,250,256,260,275,286,320,325,328,338,344,352,400,410,416] 47 1 0x1040100000000000101040121000000004008001104040000108121000001121100008005220041100145000300941b0106512d36 (by decide) (by decide) (by decide +kernel)
  have case242 := leaf ({47,41,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,41,44,47,50,52,55,64,65,80,82,88,94,100,104,110,121,125,128,130,143,160,164,169,176,188,200,205,208,220,235,242,250,256,260,275,286,320,325,328,338,352,376,400,410,416,440,451,470,484,500,512,517,520,533,550,572,605,611,625,640,650,656,676,704,715,752,800,820,832,845,880,902,940,968,1000,1024,1025,1034,1040] 53 1 0x104030000010000000100000010000000004000010000000020010010000100000000000100000000080100000010000104010002000820000000100000400020012100100010004000080100000104010000010000010004012100000000400800110404080010012100100102110000800522004110410500030094930106512d36 (by decide) (by decide) (by decide +kernel)
  have case243 := leaf ({41,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,41,44,50,52,55,64,65,80,82,88,100,104,110,121,125,128,130,143,160,164,169,176,200,205,208,220,242,250,256,260,275,286,320,325,328,338,352,400,410,416,440,451,484,500,512,520,533,550,572,605,625,640,650,656,676,704,715,800,820,832,845,880,902,968,1000,1024,1025,1040,1066,1100,1144,1210,1250,1280,1300,1312,1331,1352,1375,1408,1430,1573,1600,1625,1640,1664,1681,1690,1760,1804,1859,1936,2000,2048,2050,2080,2132,2197,2200,2255,2288,2420,2500,2560,2600,2624,2662,2665] 53 2 0x2400000000100000100000000010000000000000010000000000000000000100000000000000000000000000000000100000000800000000000012000000000000000100000000000010000000500000000000100000000000000010000000000000000000800000000000010000000000100000000000000000402000100000100020000010000002000000000000000000000000000000000004000010000000080000100000800010010000100000004000000000400000000000000010000000000100000000400000100030000010000000100000000000000004000010000000020010010000100000000000000000000080100000010000104010002000020000000100000400020010100100010000000080100000104010000000000010004012100000000400800110404000010012100000102110000800522004110010500030094130106512d36 (by decide) (by decide) (by decide +kernel)
  have case244 := branch ({41,13,11,5} : Finset ℕ) 47 53 gap47 case242 case243
  have case245 := branch ({41,13,11,5} : Finset ℕ) 43 47 gap43 case241 case244
  have case246 := leaf ({43,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,43,44,50,52,55,64,65,80,86,88,100,104,110,121,125,128,130,143,160,169,172,176,200,208,215,220,242,250,256,260,275,286,320,325,338,344,352,400,416] 47 2 0x100010000000000010104002100000000400800110404000010810100000112010000800522004110014100030094190106512d36 (by decide) (by decide) (by decide +kernel)
  have case247 := leaf ({47,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,44,47,50,52,55,64,65,80,88,94,100,104,110,121,125,128,130,143,160,169,176,188,200,208,220,235,242,250,256,260,275,286,320,325,338,352,376,400,416,440,470,484,500,512,517,520,550,572,605,611,625,640,650,676,704,715,752,800,832,845,880,940,968,1000,1024,1034,1040] 53 2 0x104010000010000000100000010000000000000010000000020010000000100000000000100000000080100000010000004010002000820000000100000400000012100100010004000000100000100010000010000010004002100000000400800110404080010010100100102010000800522004110410100030094910106512d36 (by decide) (by decide) (by decide +kernel)
  have case248 := leaf ({53,13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,44,50,52,53,55,64,65,80,88,100,104,106,110,121,125,128,130,143,160,169,176,200,208,212,220,242,250,256,260,265,275,286,320,325,338,352,400,416,424,440,484,500,512,520,530,550,572,583,605,625,640,650,676,689,704,715,800,832,845,848,880,968,1000,1024,1040] 59 2 0x1000100000100000001000000000000000000000100000001200100000001000000000000000000000801000200100000040100020000200000801000004000040101001000100000000001000101000100000000000100040021000000004008021104040000101101000001020100008005220045100101000300b4110106512d36 (by decide) (by decide) (by decide +kernel)
  have case249 := leaf ({13,11,5} : Finset ℕ) [1,2,4,5,8,10,11,13,16,20,22,25,26,32,40,44,50,52,55,64,65,80,88,100,104,110,121,125,128,130,143,160,169,176,200,208,220,242,250,256,260,275,286,320,325,338,352,400,416,440,484,500,512,520,550,572,605,625,640,650,676,704,715,800,832,845,880,968,1000,1024,1040,1100,1144,1210,1250,1280,1300,1331,1352,1375,1408,1430,1573,1600,1625,1664,1690,1760,1859,1936,2000,2048,2080,2197,2200,2288,2420,2500,2560,2600,2662] 59 3 0x400000000000000100000000010000000000000010000000000000000000100000000000000000000000000000000100000000000000000000012000000000000000000000000000010000000100000000000100000000000000010000000000000000000800000000000000000000000100000000000000000400000100000000020000010000002000000000000000000000000000000000004000010000000080000100000800000010000100000004000000000400000000000000010000000000100000000000000100010000010000000100000000000000000000010000000020010000000100000000000000000000080100000010000004010002000020000000100000400000010100100010000000000100000100010000000000010004002100000000400800110404000010010100000102010000800522004110010100030094110106512d36 (by decide) (by decide) (by decide +kernel)
  have case250 := branch ({13,11,5} : Finset ℕ) 53 59 gap53 case248 case249
  have case251 := branch ({13,11,5} : Finset ℕ) 47 53 gap47 case247 case250
  have case252 := branch ({13,11,5} : Finset ℕ) 43 47 gap43 case246 case251
  have case253 := branch ({13,11,5} : Finset ℕ) 41 43 gap41 case245 case252
  have case254 := branch ({13,11,5} : Finset ℕ) 37 41 gap37 case240 case253
  have case255 := branch ({13,11,5} : Finset ℕ) 31 37 gap31 case233 case254
  have case256 := branch ({13,11,5} : Finset ℕ) 29 31 gap29 case232 case255
  have case257 := branch ({13,11,5} : Finset ℕ) 23 29 gap23 case223 case256
  have case258 := branch ({13,11,5} : Finset ℕ) 19 23 gap19 case204 case257
  have case259 := branch ({13,11,5} : Finset ℕ) 17 19 gap17 case195 case258
  have case260 := leaf ({23,19,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,19,20,22,23,25,32,34,38,40,44,46,50,55,64,68,76,80,85,88,92,95,100,110,115,121,125,128,136,152,160,170,176,184,187,190,200,209,220,230,242,250,253,256,272,275,289,304,320,323,340,352,361,368,374,380,391,400,418,425,437,440,460,475,484,500,506,512,529,544,550,575,578,605,608,625,640,646,680,704,722,736,748,760,782,800,836,850,874,880,920,935,950,968,1000,1012,1024,1045,1058,1088,1100,1150,1156,1210,1216,1250,1265,1280,1292,1331,1360,1375,1408,1444,1445,1472,1496,1520,1564,1600,1615,1672,1700,1748,1760,1805,1840,1870,1900,1936,1955,2000,2024,2048,2057,2090,2116,2125,2176,2185,2200,2299,2300,2312,2375,2420,2432,2500,2530,2560,2584,2645,2662] 29 1 0x400020000000000000010000010000000400000010000000000000000100100000000000800000000000000100180000000000000000000000010002010000000000002010000004000000020100000100000100000000000800010000000010000000400000010000000020000000000100100000000000100000010000000000000080010000000010000000000100000100000100000030000000010000000080010000000800000000100100020004000000010400000000000010400000000000100100000004002000010010010000000100004000800100000000010400000400100000000100004000010010010004000100000100000000410002000120000004800000410002000104100010080010000120020400010080104102010010000900010002000900012404004010020100490104010100010122084010912110110084514502db0d36 (by decide) (by decide) (by decide +kernel)
  have case261 := leaf ({29,19,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,19,20,22,25,29,32,34,38,40,44,50,55,58,64,68,76,80,85,88,95,100,110,116,121,125,128,136,145,152,160,170,176,187,190,200,209,220,232,242,250,256,272,275,289,290,304,319,320,323,340,352,361,374,380,400,418,425,440,464,475,484,493,500,512,544,550,551,578,580,605,608,625,638,640,646,680,704,722,725,748,760,800,836,841,850,880,928,935,950,968,986,1000,1024,1045] 31 1 0x2000010000010004000100004000810000000000010000000402100000000100000000010010000024000100000100000000414002000120000014000000c100000001001020100801000001000204000100001040020100100009800100060009000104040100100201004801040101020101221040108121101104841145225b0d36 (by decide) (by decide) (by decide +kernel)
  have case262 := leaf ({31,19,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,19,20,22,25,31,32,34,38,40,44,50,55,62,64,68,76,80,85,88,95,100,110,121,124,125,128,136,152,155,160,170,176,187,190,200,209,220,242,248,250,256,272,275,289,304,310,320,323,340,341,352,361,374,380,400,418] 37 1 0x4000100001040020100300009004100020009000105040000100201004801040109000101320040108121101140841145825b0d36 (by decide) (by decide) (by decide +kernel)
  have case263 := leaf ({37,19,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,19,20,22,25,32,34,37,38,40,44,50,55,64,68,74,76,80,85,88,95,100,110,121,125,128,136,148,152,160,170,176,185,187,190,200,209,220,242,250,256,272,275,289,296,304,320,323,340,352,361,370,374,380,400,407,418] 41 1 0x4008100001044020100100009000101020009000104040000100201004a01040101100101220040108121141100841165025b0d36 (by decide) (by decide) (by decide +kernel)
  have case264 := leaf ({19,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,19,20,22,25,32,34,38,40,44,50,55,64,68,76,80,85,88,95,100,110,121,125,128,136,152,160,170,176,187,190,200,209,220,242,250,256,272,275,289,304,320,323,340,352,361,374,380,400,418,425,440,475,484,500,512,544,550,578,605,608,625,640,646,680,704,722,748,760,800,836,850,880,935,950,968,1000,1024,1045,1088,1100,1156,1210,1216,1250,1280,1292,1331,1360,1375,1408,1444,1445,1496,1520,1600,1615,1672,1700,1760,1805,1870,1900,1936,2000,2048,2057,2090,2125,2176,2200,2299,2312,2375,2420,2432,2500,2560,2584,2662] 41 2 0x4000000000000000000100000100000000000000100000000000000001001000000000008000000000000001000800000000000000000000000100000100000000000020000000040000000201000000000001000000000000000100000000100000004000000000000000200000000001000000000000001000000100000000000000800100000000000000000001000001000000000000300000000100000000800100000008000000001001000000040000000104000000000000100000000000001001000000000020000100000100000001000040008000000000000100000004001000000001000000000100100000040001000001000000004100020001200000040000004100000001001000100800000001000204000100001040020100100009000100020009000104040000100201004801040101000101220040108121101100841145025b0d36 (by decide) (by decide) (by decide +kernel)
  have case265 := branch ({19,17,11,5} : Finset ℕ) 37 41 gap37 case263 case264
  have case266 := branch ({19,17,11,5} : Finset ℕ) 31 37 gap31 case262 case265
  have case267 := branch ({19,17,11,5} : Finset ℕ) 29 31 gap29 case261 case266
  have case268 := branch ({19,17,11,5} : Finset ℕ) 23 29 gap23 case260 case267
  have case269 := leaf ({31,29,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,29,31,32,34,40,44,46,50,55,58,62,64,68,80,85,88,92,100,110,115,116,121,124,125,128,136,145,155,160,170,176,184,187,200,220,230,232,242,248,250,253,256,272,275,289,290,310,319,320,340,341,352,368,374,391,400] 37 0 0x100800041000100300001804000060009000125040140100001000901040108020101321840101121001144845105a2d30d36 (by decide) (by decide) (by decide +kernel)
  have case270 := leaf ({37,29,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,29,32,34,37,40,44,46,50,55,58,64,68,74,80,85,88,92,100,110,115,116,121,125,128,136,145,148,160,170,176,184,185,187,200,220,230,232,242,250,253,256,272,275,289,290,296,319,320,340,352,368,370,374,391,400,407,425,440,460,464,484,493,500,506,512,529,544,550,575,578,580,592,605,625,629,638,640,667,680,704,725,736,740,748,782,800,814,841,850,851,880,920,925,928,935,968,986,1000,1012,1024] 41 0 0x10010010004000100000000812100000000010000000c020000004001000040000000101100200001000001000800000140220000200100148000004100020001041020100001100001000200008100800045000100100001800001060009000124040140100001000b0104010012010122184010112104110484512522d30d36 (by decide) (by decide) (by decide +kernel)
  have case271 := leaf ({29,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,29,32,34,40,44,46,50,55,58,64,68,80,85,88,92,100,110,115,116,121,125,128,136,145,160,170,176,184,187,200,220,230,232,242,250,253,256,272,275,289,290,319,320,340,352,368,374,391,400,425,440,460,464,484,493,500,506,512,529,544,550,575,578,580,605,625,638,640,667,680,704,725,736,748,782,800,841,850,880,920,928,935,968,986,1000,1012,1024,1058,1088,1100,1150,1156,1160,1210,1250,1265,1276,1280,1331,1334,1360,1375,1408,1445,1450,1472,1496,1564,1595,1600,1682,1700,1760,1840,1856,1870,1936,1955,1972,2000,2024,2048,2057,2116,2125,2176,2200,2300,2312,2320,2420,2465,2500,2530,2552,2560,2645,2662,2668] 41 1 0x10400020000000000000000000010100000400000010000000020000000000100000000000000000000000010100100000000000000000000000010000010000000000002010000000000000020100000100000100000010000800010000000000000000400100010000000000000000000100000000000000100004000000000000000000010800000010000000000000000100000100000420000000010000000080010000004800000000000110020004000000000400000000000110400000000000100100000004000000010010010004000100000000810100000000010000000402000000000100004000000010010020000100000100080000014002000020000014800000410002000104102010000110000100020000010080004100010010000180000006000900012404014010000100090104010002010122184010112100110484510522d30d36 (by decide) (by decide) (by decide +kernel)
  have case272 := branch ({29,23,17,11,5} : Finset ℕ) 37 41 gap37 case270 case271
  have case273 := branch ({29,23,17,11,5} : Finset ℕ) 31 37 gap31 case269 case272
  have case274 := leaf ({31,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,31,32,34,40,44,46,50,55,62,64,68,80,85,88,92,100,110,115,121,124,125,128,136,155,160,170,176,184,187,200,220,230,242,248,250,253,256,272,275,289,310,320,340,341,352,368,374,391,400,425,440,460,484,496,500,506,512,527,529,544,550,575,578,605,620,625,640,680,682,704,713,736,748,775,782,800,850,880,920,935,961,968,992,1000,1012,1024] 37 1 0x10010010100000102000000800100000000010000000400000000000100004080000010010000020100000500000000010002100020000004800000410002800104110010000010000100020000010080004100010030000100400002000900012504004010000100090104010800010132084010112100114084510582d30d36 (by decide) (by decide) (by decide +kernel)
  have case275 := leaf ({41,37,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,37,40,41,44,46,50,55,64,68,74,80,82,85,88,92,100,110,115,121,125,128,136,148,160,164,170,176,184,185,187,200,205,220,230,242,250,253,256,272,275,289,296,320,328,340,352,368,370,374,391,400,407,410,425,440,451,460,484,500,506,512,529,544,550,575,578,592,605,625,629,640,656,680,697,704,736,740,748,782,800,814,820,850,851,880,902,920,925,935,943,968,1000,1012,1024,1025] 43 0 0x30010010000000100000080802100004000010000000c000000104001000040000000101100000001020001000001000100220000200100048000004100020001041000100000100801000200048100800045000100100101000001020009000124040040100021000b0104110010010122084010112504110084532502d30d36 (by decide) (by decide) (by decide +kernel)
  have case276 := leaf ({43,37,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,37,40,43,44,46,50,55,64,68,74,80,85,86,88,92,100,110,115,121,125,128,136,148,160,170,172,176,184,185,187,200,215,220,230,242,250,253,256,272,275,289,296,320,340,344,352,368,370,374,391,400,407] 47 0 0x8100800045000101100001000001020009000124040040108001000b0114010010010122084010116104110084592502d30d36 (by decide) (by decide) (by decide +kernel)
  have case277 := leaf ({37,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,37,40,44,46,50,55,64,68,74,80,85,88,92,100,110,115,121,125,128,136,148,160,170,176,184,185,187,200,220,230,242,250,253,256,272,275,289,296,320,340,352,368,370,374,391,400,407,425,440,460,484,500,506,512,529,544,550,575,578,592,605,625,629,640,680,704,736,740,748,782,800,814,850,851,880,920,925,935,968,1000,1012,1024,1058,1088,1100,1150,1156,1184,1210,1250,1258,1265,1280,1331,1360,1369,1375,1408,1445,1472,1480,1496,1564,1600,1628,1700,1702,1760,1840,1850,1870,1936,1955,2000,2024,2035,2048,2057,2116,2125,2176,2200,2300,2312,2368,2420,2500,2516,2530,2560,2645,2662] 47 1 0x400020000000000000000000010000000400100010000000000000000000100000000000010000000000000100100000000000000000000000010000010000000000002010000000000000020100080100000100000000000800010000000000000000400004010000000000000000000100000000000000500000000000000000100000010000000010000000000000000100010100000020000000010000000082010000000800000000000100020404000000000400000100000010400000000000100100000004000000010010010000000100000000802100000000010000000c000000004001000040000000101100000001000001000000000100220000200100048000004100020001041000100000100001000200008100800045000100100001000001020009000124040040100001000b0104010010010122084010112104110084512502d30d36 (by decide) (by decide) (by decide +kernel)
  have case278 := branch ({37,23,17,11,5} : Finset ℕ) 43 47 gap43 case276 case277
  have case279 := branch ({37,23,17,11,5} : Finset ℕ) 41 43 gap41 case275 case278
  have case280 := leaf ({43,41,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,40,41,43,44,46,50,55,64,68,80,82,85,86,88,92,100,110,115,121,125,128,136,160,164,170,172,176,184,187,200,205,215,220,230,242,250,253,256,272,275,289,320,328,340,344,352,368,374,391,400,410] 47 0 0x40100800041000101100101000000020009000124040040108021000901141100000101220840101165001100845b0502d30d36 (by decide) (by decide) (by decide +kernel)
  have case281 := leaf ({41,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,40,41,44,46,50,55,64,68,80,82,85,88,92,100,110,115,121,125,128,136,160,164,170,176,184,187,200,205,220,230,242,250,253,256,272,275,289,320,328,340,352,368,374,391,400,410,425,440,451,460,484,500,506,512,529,544,550,575,578,605,625,640,656,680,697,704,736,748,782,800,820,850,880,902,920,935,943,968,1000,1012,1024,1025,1058,1088,1100,1150,1156,1210,1250,1265,1280,1312,1331,1360,1375,1394,1408,1445,1472,1496,1564,1600,1640,1681,1700,1760,1804,1840,1870,1886,1936,1955,2000,2024,2048,2050,2057,2116,2125,2176,2200,2255,2300,2312,2420,2500,2530,2560,2624,2645,2662] 47 1 0x400020000100000000000000010000000400000010000000000000000000100000000000000000000000000100100000000000800000000000010000010000000000002010000000000000020500000100000100000000000800010000000000004000400000010000000010000000000100000000000000100002000000000100000000010000000010000000000000000100000100000020000000010004000080010000000800010000000100020004000000000400000000000010400000000000100100000004000000030010010000000100000080800100004000010000000400000010000100004000000010010000000102000100000100010002000020000004800000410002000104100010000010080100020004010080004100010010010100000002000900012404004010002100090104110000010122084010112500110084530502d30d36 (by decide) (by decide) (by decide +kernel)
  have case282 := branch ({41,23,17,11,5} : Finset ℕ) 43 47 gap43 case280 case281
  have case283 := leaf ({43,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,40,43,44,46,50,55,64,68,80,85,86,88,92,100,110,115,121,125,128,136,160,170,172,176,184,187,200,215,220,230,242,250,253,256,272,275,289,320,340,344,352,368,374,391,400] 47 1 0x10080004100010110000100000002000900012404004010800100090114010000010122084010116100110084590502d30d36 (by decide) (by decide) (by decide +kernel)
  have case284 := leaf ({47,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,40,44,46,47,50,55,64,68,80,85,88,92,94,100,110,115,121,125,128,136,160,170,176,184,187,188,200,220,230,235,242,250,253,256,272,275,289,320,340,352,368,374,376,391,400,425,440,460,470,484,500,506,512,517,529,544,550,575,578,605,625,640,680,704,736,748,752,782,799,800,850,880,920,935,940,968,1000,1012,1024,1034] 53 1 0x4010010010000000100000010800100000000010000000400000000000180004000000110010000000100000100000000010002000020000004800000410002002104100010004010000100020000010080014100010010000100000002000900012404084010000100190104010000010122084010512100110084d10502d30d36 (by decide) (by decide) (by decide +kernel)
  have case285 := leaf ({53,23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,40,44,46,50,53,55,64,68,80,85,88,92,100,106,110,115,121,125,128,136,160,170,176,184,187,200,212,220,230,242,250,253,256,265,272,275,289,320,340,352,368,374,391,400,424,425,440,460,484,500,506,512,529,530,544,550,575,578,583,605,625,640,680,704,736,748,782,800,848,850,880,901,920,935,968,1000,1012,1024] 59 1 0x100100100000001000000008001000020000100000005000000000001000040000000100100000001000001000000000100020000200000848000004100060001041000100000100001000300000100800041000100100001000000020009020124040040101001000901040100000101220844101121001100a4510502d30d36 (by decide) (by decide) (by decide +kernel)
  have case286 := leaf ({23,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,23,25,32,34,40,44,46,50,55,64,68,80,85,88,92,100,110,115,121,125,128,136,160,170,176,184,187,200,220,230,242,250,253,256,272,275,289,320,340,352,368,374,391,400,425,440,460,484,500,506,512,529,544,550,575,578,605,625,640,680,704,736,748,782,800,850,880,920,935,968,1000,1012,1024,1058,1088,1100,1150,1156,1210,1250,1265,1280,1331,1360,1375,1408,1445,1472,1496,1564,1600,1700,1760,1840,1870,1936,1955,2000,2024,2048,2057,2116,2125,2176,2200,2300,2312,2420,2500,2530,2560,2645,2662] 59 2 0x400020000000000000000000010000000400000010000000000000000000100000000000000000000000000100100000000000000000000000010000010000000000002010000000000000020100000100000100000000000800010000000000000000400000010000000000000000000100000000000000100000000000000000000000010000000010000000000000000100000100000020000000010000000080010000000800000000000100020004000000000400000000000010400000000000100100000004000000010010010000000100000000800100000000010000000400000000000100004000000010010000000100000100000000010002000020000004800000410002000104100010000010000100020000010080004100010010000100000002000900012404004010000100090104010000010122084010112100110084510502d30d36 (by decide) (by decide) (by decide +kernel)
  have case287 := branch ({23,17,11,5} : Finset ℕ) 53 59 gap53 case285 case286
  have case288 := branch ({23,17,11,5} : Finset ℕ) 47 53 gap47 case284 case287
  have case289 := branch ({23,17,11,5} : Finset ℕ) 43 47 gap43 case283 case288
  have case290 := branch ({23,17,11,5} : Finset ℕ) 41 43 gap41 case282 case289
  have case291 := branch ({23,17,11,5} : Finset ℕ) 37 41 gap37 case279 case290
  have case292 := branch ({23,17,11,5} : Finset ℕ) 31 37 gap31 case274 case291
  have case293 := branch ({23,17,11,5} : Finset ℕ) 29 31 gap29 case273 case292
  have case294 := leaf ({31,29,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,29,31,32,34,40,44,50,55,58,62,64,68,80,85,88,100,110,116,121,124,125,128,136,145,155,160,170,176,187,200,220,232,242,248,250,256,272,275,289,290,310,319,320,340,341,352,374,400] 37 1 0x100000040000100300001804000060009000105040100100001000801040108020101321040100121001144841105a2530d36 (by decide) (by decide) (by decide +kernel)
  have case295 := leaf ({37,29,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,29,32,34,37,40,44,50,55,58,64,68,74,80,85,88,100,110,116,121,125,128,136,145,148,160,170,176,185,187,200,220,232,242,250,256,272,275,289,290,296,319,320,340,352,370,374,400,407,425,440,464,484,493,500,512,544,550,578,580,592,605,625,629,638,640,680,704,725,740,748,800,814,841,850,880,925,928,935,968,986,1000,1024,1073,1088,1100,1156,1160,1184,1210,1250,1258,1276,1280,1331,1360,1369,1375,1408,1445,1450,1480,1496,1595,1600,1628,1682,1700,1760,1850,1856,1870,1936,1972,2000,2035,2048,2057,2125,2146,2176,2200,2312,2320,2368,2420,2465,2500,2516,2552,2560,2662] 41 1 0x4000000000000000000000000101000000001000100000000200000000001000000000000100000000000101000000000000000000000000000100000100000004000020000000000000000201000800000001000000100000000100000000000000004001040000000000000000000001000000000000001000040000000000001000000108000000000000000000000001000100000004200000000100000000820100000008000000000001100004040000000004000001000001100000000000001001000200000000000100000100040001000000008120000000000100000004020000004001000000000000101000200001000001000000000140220000200100140000004100000001001020100001000001000200008100000044000100100001800001060009000104040100100001000a0104010012010122104010012104110484112522530d36 (by decide) (by decide) (by decide +kernel)
  have case296 := leaf ({41,29,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,29,32,34,40,41,44,50,55,58,64,68,80,82,85,88,100,110,116,121,125,128,136,145,160,164,170,176,187,200,205,220,232,242,250,256,272,275,289,290,319,320,328,340,352,374,400,410,425,440,451,464,484,493,500,512,544,550,578,580,605,625,638,640,656,680,697,704,725,748,800,820,841,850,880,902,928,935,968,986,1000,1024,1025] 43 1 0x30000010004000100000000810000004000010000000402000010000100000000000010000020000102000100000100014002000020000014000000410000000100102010000100080100020004010000004000010010010180000006000900010404010010002100080104110002010122104010012500110484130522530d36 (by decide) (by decide) (by decide +kernel)
  have case297 := leaf ({43,29,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,29,32,34,40,43,44,50,55,58,64,68,80,85,86,88,100,110,116,121,125,128,136,145,160,170,172,176,187,200,215,220,232,242,250,256,272,275,289,290,319,320,340,344,352,374,400] 47 1 0x10000004000010110000180000006000900010404010010800100080114010002010122104010016100110484190522530d36 (by decide) (by decide) (by decide +kernel)
  have case298 := leaf ({47,29,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,29,32,34,40,44,47,50,55,58,64,68,80,85,88,94,100,110,116,121,125,128,136,145,160,170,176,187,188,200,220,232,235,242,250,256,272,275,289,290,319,320,340,352,374,376,400,425,440,464,470,484,493,500,512,517,544,550,578,580,605,625,638,640,680,704,725,748,752,799,800,841,850,880,928,935,940,968,986,1000,1024,1034] 53 1 0x4010000010004000100000010810000000000010000000402000000000180000000000110000020000100000100000000014002000020000014000000410000002100102010004100000100020000010000014000010010000180000006000900010404090010000100180104010002010122104010412100110484910522530d36 (by decide) (by decide) (by decide +kernel)
  have case299 := leaf ({29,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,29,32,34,40,44,50,55,58,64,68,80,85,88,100,110,116,121,125,128,136,145,160,170,176,187,200,220,232,242,250,256,272,275,289,290,319,320,340,352,374,400,425,440,464,484,493,500,512,544,550,578,580,605,625,638,640,680,704,725,748,800,841,850,880,928,935,968,986,1000,1024,1088,1100,1156,1160,1210,1250,1276,1280,1331,1360,1375,1408,1445,1450,1496,1595,1600,1682,1700,1760,1856,1870,1936,1972,2000,2048,2057,2125,2176,2200,2312,2320,2420,2465,2500,2552,2560,2662] 53 2 0x400000000000000000000000010100000000000010000000020000000000100000000000000000000000010100000000000000000000000000010000010000000000002000000000000000020100000000000100000010000000010000000000000000400100000000000000000000000100000000000000100004000000000000000000010800000000000000000000000100000000000420000000010000000080010000000800000000000110000004000000000400000000000110000000000000100100000000000000010000010004000100000000810000000000010000000402000000000100000000000010000020000100000100000000014002000020000014000000410000000100102010000100000100020000010000004000010010000180000006000900010404010010000100080104010002010122104010012100110484110522530d36 (by decide) (by decide) (by decide +kernel)
  have case300 := branch ({29,17,11,5} : Finset ℕ) 47 53 gap47 case298 case299
  have case301 := branch ({29,17,11,5} : Finset ℕ) 43 47 gap43 case297 case300
  have case302 := branch ({29,17,11,5} : Finset ℕ) 41 43 gap41 case296 case301
  have case303 := branch ({29,17,11,5} : Finset ℕ) 37 41 gap37 case295 case302
  have case304 := branch ({29,17,11,5} : Finset ℕ) 31 37 gap31 case294 case303
  have case305 := leaf ({37,31,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,31,32,34,37,40,44,50,55,62,64,68,74,80,85,88,100,110,121,124,125,128,136,148,155,160,170,176,185,187,200,220,242,248,250,256,272,275,289,296,310,320,340,341,352,370,374,400,407,425,440,484,496,500,512,527,544,550,578,592,605,620,625,629,640,680,682,704,740,748,775,800,814,850,880,925,935,961,968,992,1000,1024] 41 1 0x100000101000001020000008020000000000100000004000000004001000000800000101000000001000005000000000100221000200100040000004100008001001100100000000001000200008100000044000100300001004001020009000105040000100001000a0104010810010132004010012104114084112582530d36 (by decide) (by decide) (by decide +kernel)
  have case306 := leaf ({31,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,31,32,34,40,44,50,55,62,64,68,80,85,88,100,110,121,124,125,128,136,155,160,170,176,187,200,220,242,248,250,256,272,275,289,310,320,340,341,352,374,400,425,440,484,496,500,512,527,544,550,578,605,620,625,640,680,682,704,748,775,800,850,880,935,961,968,992,1000,1024,1054,1088,1100,1156,1210,1240,1250,1280,1331,1360,1364,1375,1408,1445,1496,1550,1600,1700,1705,1760,1870,1922,1936,1984,2000,2048,2057,2108,2125,2176,2200,2312,2420,2480,2500,2560,2635,2662] 41 2 0x400000080000000000000000010000000000000010000100000000000000100000000000000000000000000100000000000000000000000000010000010000000000002000100000000000020100000000000100010000000000010004000000000000400000000000000000000000000100000000000002100000000000000000000000010000000000004000000000000100000000000020000000010000000080110000000800000000000100000004010000000400000000000010000000000000100100000000400000010000010100000102000000800000000000010000000400000000000100000080000010000000000100000500000000010002100020000004000000410000800100110010000000000100020000010000004000010030000100400002000900010504000010000100080104010800010132004010012100114084110582530d36 (by decide) (by decide) (by decide +kernel)
  have case307 := branch ({31,17,11,5} : Finset ℕ) 37 41 gap37 case305 case306
  have case308 := leaf ({41,37,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,37,40,41,44,50,55,64,68,74,80,82,85,88,100,110,121,125,128,136,148,160,164,170,176,185,187,200,205,220,242,250,256,272,275,289,296,320,328,340,352,370,374,400,407,410,425,440,451,484,500,512,544,550,578,592,605,625,629,640,656,680,697,704,740,748,800,814,820,850,880,902,925,935,968,1000,1024,1025,1088,1100,1156,1184,1210,1250,1258,1280,1312,1331,1360,1369,1375,1394,1408,1445,1480,1496,1517,1600,1628,1640,1681,1700,1760,1804,1850,1870,1936,2000,2035,2048,2050,2057,2125,2176,2200,2255,2312,2368,2420,2500,2516,2560,2624,2662] 43 1 0x4000000001000000000000000100000000001000100000000000000000001000000000000100000000000001000000000000008000000000000100000100000000000020000000000000000205000800000001000000000000000100000000000000004000040000000000100000000001000000000000001000020000000001001000000100000000000000000000200001000100000000200000000100040000820100000008000100000001000004040000000004000001000000100000000000001001000000000000000300000100000001000000008020000040000100000004000000104001000000000000101000000001020001000001000100220000200100040000004100000001001000100000000801000200048100000044000100100101000001020009000104040000100021000a0104110010010122004010012504110084132502530d36 (by decide) (by decide) (by decide +kernel)
  have case309 := leaf ({43,37,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,37,40,43,44,50,55,64,68,74,80,85,86,88,100,110,121,125,128,136,148,160,170,172,176,185,187,200,215,220,242,250,256,272,275,289,296,320,340,344,352,370,374,400,407] 47 1 0x8100000044000101100001000001020009000104040000108001000a0114010010010122004010016104110084192502530d36 (by decide) (by decide) (by decide +kernel)
  have case310 := leaf ({47,37,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,37,40,44,47,50,55,64,68,74,80,85,88,94,100,110,121,125,128,136,148,160,170,176,185,187,188,200,220,235,242,250,256,272,275,289,296,320,340,352,370,374,376,400,407,425,440,470,484,500,512,517,544,550,578,592,605,625,629,640,680,704,740,748,752,799,800,814,850,880,925,935,940,968,1000,1024,1034] 53 1 0x40100000100000001000000108020000000000100000004000000004001800000000001101000000001000001000000000100220000200100040000004100000021001000100040000001000200008100000144000100100001000001020009000104040800100001001a0104010010010122004010412104110084912502530d36 (by decide) (by decide) (by decide +kernel)
  have case311 := leaf ({53,37,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,37,40,44,50,53,55,64,68,74,80,85,88,100,106,110,121,125,128,136,148,160,170,176,185,187,200,212,220,242,250,256,265,272,275,289,296,320,340,352,370,374,400,407,424,425,440,484,500,512,530,544,550,578,583,592,605,625,629,640,680,704,740,748,800,814,848,850,880,901,925,935,968,1000,1024] 59 1 0x100000100000001000000008020000020000100000005000000004001000000000000101000000001000001000000000100220000200100840000004100040001001000100000000001000300008100000044000100100001000001020009020104040000101001000a01040100100101220044100121041100a4112502530d36 (by decide) (by decide) (by decide +kernel)
  have case312 := leaf ({37,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,37,40,44,50,55,64,68,74,80,85,88,100,110,121,125,128,136,148,160,170,176,185,187,200,220,242,250,256,272,275,289,296,320,340,352,370,374,400,407,425,440,484,500,512,544,550,578,592,605,625,629,640,680,704,740,748,800,814,850,880,925,935,968,1000,1024,1088,1100,1156,1184,1210,1250,1258,1280,1331,1360,1369,1375,1408,1445,1480,1496,1600,1628,1700,1760,1850,1870,1936,2000,2035,2048,2057,2125,2176,2200,2312,2368,2420,2500,2516,2560,2662] 59 2 0x4000000000000000000000000100000000001000100000000000000000001000000000000100000000000001000000000000000000000000000100000100000000000020000000000000000201000800000001000000000000000100000000000000004000040000000000000000000001000000000000001000000000000000001000000100000000000000000000000001000100000000200000000100000000820100000008000000000001000004040000000004000001000000100000000000001001000000000000000100000100000001000000008020000000000100000004000000004001000000000000101000000001000001000000000100220000200100040000004100000001001000100000000001000200008100000044000100100001000001020009000104040000100001000a0104010010010122004010012104110084112502530d36 (by decide) (by decide) (by decide +kernel)
  have case313 := branch ({37,17,11,5} : Finset ℕ) 53 59 gap53 case311 case312
  have case314 := branch ({37,17,11,5} : Finset ℕ) 47 53 gap47 case310 case313
  have case315 := branch ({37,17,11,5} : Finset ℕ) 43 47 gap43 case309 case314
  have case316 := branch ({37,17,11,5} : Finset ℕ) 41 43 gap41 case308 case315
  have case317 := leaf ({43,41,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,41,43,44,50,55,64,68,80,82,85,86,88,100,110,121,125,128,136,160,164,170,172,176,187,200,205,215,220,242,250,256,272,275,289,320,328,340,344,352,374,400,410] 47 1 0x40100000040000101100101000000020009000104040000108021000801141100000101220040100165001100841b0502530d36 (by decide) (by decide) (by decide +kernel)
  have case318 := leaf ({47,41,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,41,44,47,50,55,64,68,80,82,85,88,94,100,110,121,125,128,136,160,164,170,176,187,188,200,205,220,235,242,250,256,272,275,289,320,328,340,352,374,376,400,410,425,440,451,470,484,500,512,517,544,550,578,605,625,640,656,680,697,704,748,752,799,800,820,850,880,902,935,940,968,1000,1024,1025,1034] 53 1 0x4030000010000000100000010800000004000010000000400000010000180000000000110000000000102000100000100010002000020000004000000410000002100100010004000080100020004010000014000010010010100000002000900010404080010002100180104110000010122004010412500110084930502530d36 (by decide) (by decide) (by decide +kernel)
  have case319 := leaf ({53,41,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,41,44,50,53,55,64,68,80,82,85,88,100,106,110,121,125,128,136,160,164,170,176,187,200,205,212,220,242,250,256,265,272,275,289,320,328,340,352,374,400,410,424,425,440,451,484,500,512,530,544,550,578,583,605,625,640,656,680,697,704,748,800,820,848,850,880,901,902,935,968,1000,1024,1025] 59 1 0x300000100000001000000008000000060000100000005000000100001000000000000100000000001020001000001000100020000200000840000004100040001001000100000000801000300040100000040000100100101000000020009020104040000101021000801041100000101220044100125001100a4130502530d36 (by decide) (by decide) (by decide +kernel)
  have case320 := leaf ({41,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,41,44,50,55,64,68,80,82,85,88,100,110,121,125,128,136,160,164,170,176,187,200,205,220,242,250,256,272,275,289,320,328,340,352,374,400,410,425,440,451,484,500,512,544,550,578,605,625,640,656,680,697,704,748,800,820,850,880,902,935,968,1000,1024,1025,1088,1100,1156,1210,1250,1280,1312,1331,1360,1375,1394,1408,1445,1496,1600,1640,1681,1700,1760,1804,1870,1936,2000,2048,2050,2057,2125,2176,2200,2255,2312,2420,2500,2560,2624,2662] 59 2 0x400000000100000000000000010000000000000010000000000000000000100000000000000000000000000100000000000000800000000000010000010000000000002000000000000000020500000000000100000000000000010000000000000000400000000000000010000000000100000000000000100002000000000100000000010000000000000000000000000100000000000020000000010004000080010000000800010000000100000004000000000400000000000010000000000000100100000000000000030000010000000100000000800000004000010000000400000010000100000000000010000000000102000100000100010002000020000004000000410000000100100010000000080100020004010000004000010010010100000002000900010404000010002100080104110000010122004010012500110084130502530d36 (by decide) (by decide) (by decide +kernel)
  have case321 := branch ({41,17,11,5} : Finset ℕ) 53 59 gap53 case319 case320
  have case322 := branch ({41,17,11,5} : Finset ℕ) 47 53 gap47 case318 case321
  have case323 := branch ({41,17,11,5} : Finset ℕ) 43 47 gap43 case317 case322
  have case324 := leaf ({43,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,43,44,50,55,64,68,80,85,86,88,100,110,121,125,128,136,160,170,172,176,187,200,215,220,242,250,256,272,275,289,320,340,344,352,374,400,425,430,440,473,484,500,512,544,550,578,605,625,640,680,688,704,731,748,800,850,860,880,935,946,968,1000,1024] 47 2 0x10000010000000100000400800000000000010000100400000000000100000000000010000800000100010100000000010002000020000004000000410000000100100010020000000100420000010000004000010110000100000002000900010404000010800100080114010000010122004010016100110084190502530d36 (by decide) (by decide) (by decide +kernel)
  have case325 := leaf ({47,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,44,47,50,55,64,68,80,85,88,94,100,110,121,125,128,136,160,170,176,187,188,200,220,235,242,250,256,272,275,289,320,340,352,374,376,400,425,440,470,484,500,512,517,544,550,578,605,625,640,680,704,748,752,799,800,850,880,935,940,968,1000,1024,1034,1088,1100,1156,1175,1210,1250,1280,1331,1360,1375,1408,1445,1496,1504,1598,1600,1700,1760,1870,1880,1936,2000,2048,2057,2068,2125,2176,2200,2209,2312,2350,2420,2500,2560,2585,2662] 53 2 0x400000000000000000020000010000000000000010000000000000000000100000000000000000400000000100000000000000000000000002010000010000000000002000000000000010020100000000000100000000000000010000000000000100400000000000000000000000000100000000000000100000000000000000000000014000000000000000000000010100000000000020000000010000000080010000000800000000000100000004000000000400000000800010000000000000100100000000000004010000010000000100000010800000000000010000000400000000000180000000000110000000000100000100000000010002000020000004000000410000002100100010004000000100020000010000014000010010000100000002000900010404080010000100180104010000010122004010412100110084910502530d36 (by decide) (by decide) (by decide +kernel)
  have case326 := leaf ({53,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,44,50,53,55,64,68,80,85,88,100,106,110,121,125,128,136,160,170,176,187,200,212,220,242,250,256,265,272,275,289,320,340,352,374,400,424,425,440,484,500,512,530,544,550,578,583,605,625,640,680,704,748,800,848,850,880,901,935,968,1000,1024] 59 2 0x100000100000001000000008000000020000100000005000000000001000000000000100000000001000001000000000100020000200000840000004100040001001000100000000001000300000100000040000100100001000000020009020104040000101001000801040100000101220044100121001100a4110502530d36 (by decide) (by decide) (by decide +kernel)
  have case327 := leaf ({59,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,44,50,55,59,64,68,80,85,88,100,110,118,121,125,128,136,160,170,176,187,200,220,236,242,250,256,272,275,289,295,320,340,352,374,400,425,440,472,484,500,512,544,550,578,590,605,625,640,649,680,704,748,800,850,880,935,944,968,1000,1003,1024] 61 2 0x10000090000000100000100800000000000010000000400000000000100000000000010000000000100000100000002010002000020004004000000410000000100100010010000000100020000010000004000010010000100000082000900010404100010000100080104010000010122404010012100110884110502530d36 (by decide) (by decide) (by decide +kernel)
  have case328 := leaf ({61,17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,44,50,55,61,64,68,80,85,88,100,110,121,122,125,128,136,160,170,176,187,200,220,242,244,250,256,272,275,289,305,320,340,352,374,400] 67 2 0x10000004000010010000100020002000900010414000010000100080104010000010126004010012100112084110502530d36 (by decide) (by decide) (by decide +kernel)
  have case329 := leaf ({17,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,17,20,22,25,32,34,40,44,50,55,64,68,80,85,88,100,110,121,125,128,136,160,170,176,187,200,220,242,250,256,272,275,289,320,340,352,374,400,425,440,484,500,512,544,550,578,605,625,640,680,704,748,800,850,880,935,968,1000,1024,1088,1100,1156,1210,1250,1280,1331,1360,1375,1408,1445,1496,1600,1700,1760,1870,1936,2000,2048,2057,2125,2176,2200,2312,2420,2500,2560,2662] 67 3 0x400000000000000000000000010000000000000010000000000000000000100000000000000000000000000100000000000000000000000000010000010000000000002000000000000000020100000000000100000000000000010000000000000000400000000000000000000000000100000000000000100000000000000000000000010000000000000000000000000100000000000020000000010000000080010000000800000000000100000004000000000400000000000010000000000000100100000000000000010000010000000100000000800000000000010000000400000000000100000000000010000000000100000100000000010002000020000004000000410000000100100010000000000100020000010000004000010010000100000002000900010404000010000100080104010000010122004010012100110084110502530d36 (by decide) (by decide) (by decide +kernel)
  have case330 := branch ({17,11,5} : Finset ℕ) 61 67 gap61 case328 case329
  have case331 := branch ({17,11,5} : Finset ℕ) 59 61 gap59 case327 case330
  have case332 := branch ({17,11,5} : Finset ℕ) 53 59 gap53 case326 case331
  have case333 := branch ({17,11,5} : Finset ℕ) 47 53 gap47 case325 case332
  have case334 := branch ({17,11,5} : Finset ℕ) 43 47 gap43 case324 case333
  have case335 := branch ({17,11,5} : Finset ℕ) 41 43 gap41 case323 case334
  have case336 := branch ({17,11,5} : Finset ℕ) 37 41 gap37 case316 case335
  have case337 := branch ({17,11,5} : Finset ℕ) 31 37 gap31 case307 case336
  have case338 := branch ({17,11,5} : Finset ℕ) 29 31 gap29 case304 case337
  have case339 := branch ({17,11,5} : Finset ℕ) 23 29 gap23 case293 case338
  have case340 := branch ({17,11,5} : Finset ℕ) 19 23 gap19 case268 case339
  have case341 := leaf ({29,23,19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,23,25,29,32,38,40,44,46,50,55,58,64,76,80,88,92,95,100,110,115,116,121,125,128,145,152,160,176,184,190,200,209,220,230,232,242,250,253,256,275,290,304,319,320,352,361,368,380,400,418] 31 1 0x400010000100102010000000180010004000800012404014010020100410100010102000122184010910110010484514122d90d36 (by decide) (by decide) (by decide +kernel)
  have case342 := leaf ({31,23,19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,23,25,31,32,38,40,44,46,50,55,62,64,76,80,88,92,95,100,110,115,121,124,125,128,152,155,160] 37 1 0x10900000132084010910110014084514182d90d36 (by decide) (by decide) (by decide +kernel)
  have case343 := leaf ({23,19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,23,25,32,38,40,44,46,50,55,64,76,80,88,92,95,100,110,115,121,125,128,152,160,176,184,190,200,209,220,230,242,250,253,256,275,304,320,352,361,368,380,400,418,437,440,460,475,484,500,506,512,529,550,575,605,608,625,640,704,722,736,760,800,836,874,880,920,950,968,1000,1012,1024,1045] 37 2 0x2000010010010000000100004000000100000000010400000000100000000100000000010000010004000100000000000000010002000120000000800000400002000104100010080010000120000400010000100102010000000100010000000800012404004010020100410100010100000122084010910110010084514102d90d36 (by decide) (by decide) (by decide +kernel)
  have case344 := branch ({23,19,11,5} : Finset ℕ) 31 37 gap31 case342 case343
  have case345 := branch ({23,19,11,5} : Finset ℕ) 29 31 gap29 case341 case344
  have case346 := leaf ({29,19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,25,29,32,38,40,44,50,55,58,64,76,80,88,95,100,110,116,121,125,128,145,152,160,176,190,200,209,220,232,242,250,256,275,290,304,319,320,352,361,380,400,418,440,464,475,484,500,512,550,551,580,605,608,625,638,640,704,722,725,760,800,836,841,880,928,950,968,1000,1024,1045,1100,1102,1160,1210,1216,1250,1276,1280,1331,1375,1408,1444,1450,1520,1595,1600,1672,1682,1760,1805,1856,1900,1936,2000,2048,2090,2200,2204,2299,2320,2375,2420,2432,2500,2552,2560,2662] 31 2 0x400000000000000000000000010100000000000010000000000000000100100000000000800000000000010000080000000000000000000000110000000000000000000000000004000000000100000000000100000000000000010000000010000000000100000000000020000000000100000000000000000004010000000000000000010800000000000000000100000000000000000410000000010000000080000000000800000000000110000004000000010400000000000100000000000000500000000000002000010000010000000100004000010000000000010000000002100000000100000000010000000024000100000000000000014002000120000010000000c00000000100100010080100000100000400010000100002010000000180010004000800010404010010020100400100010102000122104010810110010484114122590d36 (by decide) (by decide) (by decide +kernel)
  have case347 := leaf ({31,19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,25,31,32,38,40,44,50,55,62,64,76,80,88,95,100,110,121,124,125,128,152,155,160,176,190,200,209,220,242,248,250,256,275,304,310,320,341,352,361,380,400,418] 37 2 0x400010000100002010020000100410000000800010504000010020100400100010900000132004010810110014084114182590d36 (by decide) (by decide) (by decide +kernel)
  have case348 := leaf ({37,19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,25,32,37,38,40,44,50,55,64,74,76,80,88,95,100,110,121,125,128,148,152,160] 41 2 0x10110000122004010810114010084116102590d36 (by decide) (by decide) (by decide +kernel)
  have case349 := leaf ({19,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,19,20,22,25,32,38,40,44,50,55,64,76,80,88,95,100,110,121,125,128,152,160,176,190,200,209,220,242,250,256,275,304,320,352,361,380,400,418,440,475,484,500,512,550,605,608,625,640,704,722,760,800,836,880,950,968,1000,1024,1045,1100,1210,1216,1250,1280,1331,1375,1408,1444,1520,1600,1672,1760,1805,1900,1936,2000,2048,2090,2200,2299,2375,2420,2432,2500,2560,2662] 41 3 0x400000000000000000000000010000000000000010000000000000000100100000000000800000000000000000080000000000000000000000010000000000000000000000000004000000000100000000000100000000000000010000000010000000000000000000000020000000000100000000000000000000010000000000000000010000000000000000000100000000000000000010000000010000000080000000000800000000000100000004000000010400000000000000000000000000100000000000002000010000010000000100004000000000000000010000000000100000000100000000010000000004000100000000000000010002000120000000000000400000000100100010080000000100000400010000100002010000000100010000000800010404000010020100400100010100000122004010810110010084114102590d36 (by decide) (by decide) (by decide +kernel)
  have case350 := branch ({19,11,5} : Finset ℕ) 37 41 gap37 case348 case349
  have case351 := branch ({19,11,5} : Finset ℕ) 31 37 gap31 case347 case350
  have case352 := branch ({19,11,5} : Finset ℕ) 29 31 gap29 case346 case351
  have case353 := branch ({19,11,5} : Finset ℕ) 23 29 gap23 case345 case352
  have case354 := leaf ({31,29,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,29,31,32,40,44,46,50,55,58,62,64,80,88,92,100,110,115,116,121,124,125,128,145,155,160,176,184,200,220,230,232,242,248,250,253,256,275,290,310,319,320,341,352,368,400] 37 1 0x100000001000100200001804000040008000125040140100001000101000108020001321840101101000144845101a2d10d36 (by decide) (by decide) (by decide +kernel)
  have case355 := leaf ({37,29,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,29,32,37,40,44,46,50,55,58,64,74,80,88,92,100,110,115,116,121,125,128,145,148,160,176,184,185,200,220,230,232,242,250,253,256,275,290,296,319,320,352,368,370,400,407,440,460,464,484,500,506,512,529,550,575,580,592,605,625,638,640,667,704,725,736,740,800,814,841,851,880,920,925,928,968,1000,1012,1024] 41 1 0x10010010000000100000000012100000000010000000802000000400100000000000000110020000100000000080000014002000020010010800000400002000104100010000110000100000000810000000500010000000180000104000800012404014010000100030100010012000122184010110104010484512122d10d36 (by decide) (by decide) (by decide +kernel)
  have case356 := leaf ({29,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,29,32,40,44,46,50,55,58,64,80,88,92,100,110,115,116,121,125,128,145,160,176,184,200,220,230,232,242,250,253,256,275,290,319,320,352,368,400,440,460,464,484,500,506,512,529,550,575,580,605,625,638,640,667,704,725,736,800,841,880,920,928,968,1000,1012,1024,1058,1100,1150,1160,1210,1250,1265,1276,1280,1331,1334,1375,1408,1450,1472,1595,1600,1682,1760,1840,1856,1936,2000,2024,2048,2116,2200,2300,2320,2420,2500,2530,2552,2560,2645,2662,2668] 41 2 0x10400020000000000000000000010100000400000010000000000000000000100000000000000000000000010000100000000000000000000000010000000000000000000010000000000000000100000100000100000000000000010000000000000000000100010000000000000000000100000000000000000004000000000000000000010800000000000000000000000000000100000400000000010000000080000000004800000000000110020004000000000400000000000100400000000000100000000004000000010010010000000100000000010100000000010000000002000000000100000000000000010020000100000000080000014002000020000010800000400002000104100010000110000100000000010000000100010000000180000004000800012404014010000100010100010002000122184010110100010484510122d10d36 (by decide) (by decide) (by decide +kernel)
  have case357 := branch ({29,23,11,5} : Finset ℕ) 37 41 gap37 case355 case356
  have case358 := branch ({29,23,11,5} : Finset ℕ) 31 37 gap31 case354 case357
  have case359 := leaf ({31,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,31,32,40,44,46,50,55,62,64,80,88,92,100,110,115,121,124,125,128,155,160,176,184,200,220,230,242,248,250,253,256,275,310,320,341,352,368,400,440,460,484,496,500,506,512,529,550,575,605,620,625,640,682,704,713,736,775,800,880,920,961,968,992,1000,1012,1024] 37 2 0x10010010100000102000000000100000000010000000000000000000100000080000000010000020100000400000000010002100020000000800000400002000104110010000010000100000000010000000100010020000100400000000800012504004010000100010100010800000132084010110100014084510182d10d36 (by decide) (by decide) (by decide +kernel)
  have case360 := leaf ({41,37,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,37,40,41,44,46,50,55,64,74,80,82,88,92,100,110,115,121,125,128,148,160,164,176,184,185,200,205,220,230,242,250,253,256,275,296,320,328,352,368,370,400,407,410,440,451,460,484,500,506,512,529,550,575,592,605,625,640,656,704,736,740,800,814,820,851,880,902,920,925,943,968,1000,1012,1024,1025] 43 1 0x30010010000000100000080002100004000010000000800000010400100000000000000110000000100000000000100010002000020010000800000400002000104100010000010080100000004810000000500010000010100000100000800012404004010002100030100110010000122084010110504010084532102d10d36 (by decide) (by decide) (by decide +kernel)
  have case361 := leaf ({43,37,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,37,40,43,44,46,50,55,64,74,80,86,88,92,100,110,115,121,125,128,148,160,172,176,184,185,200,215,220,230,242,250,253,256,275,296,320,344,352,368,370,400,407] 47 1 0x810000000500010100000100000100000800012404004010800100030110010010000122084010114104010084592102d10d36 (by decide) (by decide) (by decide +kernel)
  have case362 := leaf ({37,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,37,40,44,46,50,55,64,74,80,88,92,100,110,115,121,125,128,148,160,176,184,185,200,220,230,242,250,253,256,275,296,320,352,368,370,400,407,440,460,484,500,506,512,529,550,575,592,605,625,640,704,736,740,800,814,851,880,920,925,968,1000,1012,1024,1058,1100,1150,1184,1210,1250,1265,1280,1331,1369,1375,1408,1472,1480,1600,1628,1702,1760,1840,1850,1936,2000,2024,2035,2048,2116,2200,2300,2368,2420,2500,2530,2560,2645,2662] 47 2 0x400020000000000000000000010000000400000010000000000000000000100000000000010000000000000000100000000000000000000000010000000000000000000010000000000000000100080100000100000000000000010000000000000000000004010000000000000000000100000000000000400000000000000000100000010000000000000000000000000000010100000000000000010000000082000000000800000000000100020004000000000400000100000000400000000000100000000004000000010010010000000100000000002100000000010000000800000000400100000000000000110000000100000000000000010002000020010000800000400002000104100010000010000100000000810000000500010000000100000100000800012404004010000100030100010010000122084010110104010084512102d10d36 (by decide) (by decide) (by decide +kernel)
  have case363 := branch ({37,23,11,5} : Finset ℕ) 43 47 gap43 case361 case362
  have case364 := branch ({37,23,11,5} : Finset ℕ) 41 43 gap41 case360 case363
  have case365 := leaf ({41,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,40,41,44,46,50,55,64,80,82,88,92,100,110,115,121,125,128,160,164,176,184,200,205,220,230,242,250,253,256,275,320,328,352,368,400,410,440,451,460,484,500,506,512,529,550,575,605,625,640,656,704,736,800,820,880,902,920,943,968,1000,1012,1024,1025,1058,1100,1150,1210,1250,1265,1280,1312,1331,1375,1408,1472,1600,1640,1681,1760,1804,1840,1886,1936,2000,2024,2048,2050,2116,2200,2255,2300,2420,2500,2530,2560,2624,2645,2662] 43 2 0x400020000100000000000000010000000400000010000000000000000000100000000000000000000000000000100000000000800000000000010000000000000000000010000000000000000500000100000100000000000000010000000000004000000000010000000010000000000100000000000000000002000000000100000000010000000000000000000000000000000100000000000000010000000080000000000800010000000100020004000000000400000000000000400000000000100000000004000000030010010000000100000080000100004000010000000000000010000100000000000000010000000100000000000100010002000020000000800000400002000104100010000010080100000004010000000100010000010100000000000800012404004010002100010100110000000122084010110500010084530102d10d36 (by decide) (by decide) (by decide +kernel)
  have case366 := leaf ({43,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,40,43,44,46,50,55,64,80,86,88,92,100,110,115,121,125,128,160,172,176,184,200,215,220,230,242,250,253,256,275,320,344,352,368,400] 47 2 0x10000000100010100000100000000000800012404004010800100010110010000000122084010114100010084590102d10d36 (by decide) (by decide) (by decide +kernel)
  have case367 := leaf ({47,23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,40,44,46,47,50,55,64,80,88,92,94,100,110,115,121,125,128,160,176,184,188,200,220,230,235,242,250,253,256,275,320,352,368,376,400] 53 2 0x10000010100010000000100000000000800012404084010000100110100010000000122084010510100010084d10102d10d36 (by decide) (by decide) (by decide +kernel)
  have case368 := leaf ({23,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,23,25,32,40,44,46,50,55,64,80,88,92,100,110,115,121,125,128,160,176,184,200,220,230,242,250,253,256,275,320,352,368,400,440,460,484,500,506,512,529,550,575,605,625,640,704,736,800,880,920,968,1000,1012,1024,1058,1100,1150,1210,1250,1265,1280,1331,1375,1408,1472,1600,1760,1840,1936,2000,2024,2048,2116,2200,2300,2420,2500,2530,2560,2645,2662] 53 3 0x400020000000000000000000010000000400000010000000000000000000100000000000000000000000000000100000000000000000000000010000000000000000000010000000000000000100000100000100000000000000010000000000000000000000010000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000080000000000800000000000100020004000000000400000000000000400000000000100000000004000000010010010000000100000000000100000000010000000000000000000100000000000000010000000100000000000000010002000020000000800000400002000104100010000010000100000000010000000100010000000100000000000800012404004010000100010100010000000122084010110100010084510102d10d36 (by decide) (by decide) (by decide +kernel)
  have case369 := branch ({23,11,5} : Finset ℕ) 47 53 gap47 case367 case368
  have case370 := branch ({23,11,5} : Finset ℕ) 43 47 gap43 case366 case369
  have case371 := branch ({23,11,5} : Finset ℕ) 41 43 gap41 case365 case370
  have case372 := branch ({23,11,5} : Finset ℕ) 37 41 gap37 case364 case371
  have case373 := branch ({23,11,5} : Finset ℕ) 31 37 gap31 case359 case372
  have case374 := branch ({23,11,5} : Finset ℕ) 29 31 gap29 case358 case373
  have case375 := leaf ({31,29,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,29,31,32,40,44,50,55,58,62,64,80,88,100,110,116,121,124,125,128,145,155,160,176,200,220,232,242,248,250,256,275,290,310,319,320,341,352,400] 37 2 0x100000000000100200001804000040008000105040100100001000001000108020001321040100101000144841101a2510d36 (by decide) (by decide) (by decide +kernel)
  have case376 := leaf ({37,29,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,29,32,37,40,44,50,55,58,64,74,80,88,100,110,116,121,125,128,145,148,160,176,185,200,220,232,242,250,256,275,290,296,319,320,352,370,400,407,440,464,484,500,512,550,580,592,605,625,638,640,704,725,740,800,814,841,880,925,928,968,1000,1024,1073,1100,1160,1184,1210,1250,1276,1280,1331,1369,1375,1408,1450,1480,1595,1600,1628,1682,1760,1850,1856,1936,2000,2035,2048,2146,2200,2320,2368,2420,2500,2552,2560,2662] 41 2 0x400000000000000000000000010100000000000010000000000000000000100000000000010000000000010000000000000000000000000000010000000000000400000000000000000000000100080000000100000000000000010000000000000000000104000000000000000000000100000000000000000004000000000000100000010800000000000000000000000000010000000400000000010000000082000000000800000000000110000004000000000400000100000100000000000000100000020000000000010000010000000100000000012000000000010000000002000000400100000000000000100020000100000000000000014002000020010010000000400000000100100010000100000100000000810000000400010000000180000104000800010404010010000100020100010012000122104010010104010484112122510d36 (by decide) (by decide) (by decide +kernel)
  have case377 := leaf ({41,29,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,29,32,40,41,44,50,55,58,64,80,82,88,100,110,116,121,125,128,145,160,164,176,200,205,220,232,242,250,256,275,290,319,320,328,352,400,410,440,451,464,484,500,512,550,580,605,625,638,640,656,704,725,800,820,841,880,902,928,968,1000,1024,1025] 43 2 0x30000010000000100000000010000004000010000000002000010000100000000000000000020000100000000000100014002000020000010000000400000000100100010000100080100000004010000000000010000010180000004000800010404010010002100000100110002000122104010010500010484130122510d36 (by decide) (by decide) (by decide +kernel)
  have case378 := leaf ({43,29,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,29,32,40,43,44,50,55,58,64,80,86,88,100,110,116,121,125,128,145,160] 47 2 0x10002000122104010014100010484190122510d36 (by decide) (by decide) (by decide +kernel)
  have case379 := leaf ({29,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,29,32,40,44,50,55,58,64,80,88,100,110,116,121,125,128,145,160,176,200,220,232,242,250,256,275,290,319,320,352,400,440,464,484,500,512,550,580,605,625,638,640,704,725,800,841,880,928,968,1000,1024,1100,1160,1210,1250,1276,1280,1331,1375,1408,1450,1595,1600,1682,1760,1856,1936,2000,2048,2200,2320,2420,2500,2552,2560,2662] 47 3 0x400000000000000000000000010100000000000010000000000000000000100000000000000000000000010000000000000000000000000000010000000000000000000000000000000000000100000000000100000000000000010000000000000000000100000000000000000000000100000000000000000004000000000000000000010800000000000000000000000000000000000400000000010000000080000000000800000000000110000004000000000400000000000100000000000000100000000000000000010000010000000100000000010000000000010000000002000000000100000000000000000020000100000000000000014002000020000010000000400000000100100010000100000100000000010000000000010000000180000004000800010404010010000100000100010002000122104010010100010484110122510d36 (by decide) (by decide) (by decide +kernel)
  have case380 := branch ({29,11,5} : Finset ℕ) 43 47 gap43 case378 case379
  have case381 := branch ({29,11,5} : Finset ℕ) 41 43 gap41 case377 case380
  have case382 := branch ({29,11,5} : Finset ℕ) 37 41 gap37 case376 case381
  have case383 := branch ({29,11,5} : Finset ℕ) 31 37 gap31 case375 case382
  have case384 := leaf ({37,31,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,31,32,37,40,44,50,55,62,64,74,80,88,100,110,121,124,125,128,148,155,160,176,185,200,220,242,248,250,256,275,296,310,320,341,352,370,400,407] 41 2 0x810000000400010020000100400100000800010504000010000100020100010810000132004010010104014084112182510d36 (by decide) (by decide) (by decide +kernel)
  have case385 := leaf ({31,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,31,32,40,44,50,55,62,64,80,88,100,110,121,124,125,128,155,160,176,200,220,242,248,250,256,275,310,320,341,352,400,440,484,496,500,512,550,605,620,625,640,682,704,775,800,880,961,968,992,1000,1024] 41 3 0x10000010100000102000000000000000000010000000000000000000100000080000000000000000100000400000000010002100020000000000000400000000100110010000000000100000000010000000000010020000100400000000800010504000010000100000100010800000132004010010100014084110182510d36 (by decide) (by decide) (by decide +kernel)
  have case386 := branch ({31,11,5} : Finset ℕ) 37 41 gap37 case384 case385
  have case387 := leaf ({41,37,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,37,40,41,44,50,55,64,74,80,82,88,100,110,121,125,128,148,160,164,176,185,200,205,220,242,250,256,275,296,320,328,352,370,400,407,410,440,451,484,500,512,550,592,605,625,640,656,704,740,800,814,820,880,902,925,968,1000,1024,1025,1100,1184,1210,1250,1280,1312,1331,1369,1375,1408,1480,1517,1600,1628,1640,1681,1760,1804,1850,1936,2000,2035,2048,2050,2200,2255,2368,2420,2500,2560,2624,2662] 43 2 0x400000000100000000000000010000000000000010000000000000000000100000000000010000000000000000000000000000800000000000010000000000000000000000000000000000000500080000000100000000000000010000000000000000000004000000000010000000000100000000000000000002000000000100100000010000000000000000000020000000010000000000000000010000000082000000000800010000000100000004000000000400000100000000000000000000100000000000000000030000010000000100000000002000004000010000000000000010400100000000000000100000000100000000000100010002000020010000000000400000000100100010000000080100000004810000000400010000010100000100000800010404000010002100020100110010000122004010010504010084132102510d36 (by decide) (by decide) (by decide +kernel)
  have case388 := leaf ({43,37,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,37,40,43,44,50,55,64,74,80,86,88,100,110,121,125,128,148,160,172,176,185,200,215,220,242,250,256,275,296,320,344,352,370,400,407] 47 2 0x810000000400010100000100000100000800010404000010800100020110010010000122004010014104010084192102510d36 (by decide) (by decide) (by decide +kernel)
  have case389 := leaf ({47,37,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,37,40,44,47,50,55,64,74,80,88,94,100,110,121,125,128,148,160,176,185,188,200,220,235,242,250,256,275,296,320,352,370,376,400,407] 53 2 0x810000010400010000000100000100000800010404080010000100120100010010000122004010410104010084912102510d36 (by decide) (by decide) (by decide +kernel)
  have case390 := leaf ({37,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,37,40,44,50,55,64,74,80,88,100,110,121,125,128,148,160,176,185,200,220,242,250,256,275,296,320,352,370,400,407,440,484,500,512,550,592,605,625,640,704,740,800,814,880,925,968,1000,1024,1100,1184,1210,1250,1280,1331,1369,1375,1408,1480,1600,1628,1760,1850,1936,2000,2035,2048,2200,2368,2420,2500,2560,2662] 53 3 0x400000000000000000000000010000000000000010000000000000000000100000000000010000000000000000000000000000000000000000010000000000000000000000000000000000000100080000000100000000000000010000000000000000000004000000000000000000000100000000000000000000000000000000100000010000000000000000000000000000010000000000000000010000000082000000000800000000000100000004000000000400000100000000000000000000100000000000000000010000010000000100000000002000000000010000000000000000400100000000000000100000000100000000000000010002000020010000000000400000000100100010000000000100000000810000000400010000000100000100000800010404000010000100020100010010000122004010010104010084112102510d36 (by decide) (by decide) (by decide +kernel)
  have case391 := branch ({37,11,5} : Finset ℕ) 47 53 gap47 case389 case390
  have case392 := branch ({37,11,5} : Finset ℕ) 43 47 gap43 case388 case391
  have case393 := branch ({37,11,5} : Finset ℕ) 41 43 gap41 case387 case392
  have case394 := leaf ({43,41,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,41,43,44,50,55,64,80,82,86,88,100,110,121,125,128,160,164,172,176,200,205,215,220,242,250,256,275,320,328,344,352,400,410] 47 2 0x40100000000000101000101000000000008000104040000108021000001101100000001220040100145000100841b0102510d36 (by decide) (by decide) (by decide +kernel)
  have case395 := leaf ({47,41,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,41,44,47,50,55,64,80,82,88,94,100,110,121,125,128,160,164,176,188,200,205,220,235,242,250,256,275,320,328,352,376,400,410] 53 2 0x4010000010000010000010100000000000800010404080010002100100100110000000122004010410500010084930102510d36 (by decide) (by decide) (by decide +kernel)
  have case396 := leaf ({41,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,41,44,50,55,64,80,82,88,100,110,121,125,128,160,164,176,200,205,220,242,250,256,275,320,328,352,400,410,440,451,484,500,512,550,605,625,640,656,704,800,820,880,902,968,1000,1024,1025] 53 3 0x30000010000000100000000000000004000010000000000000010000100000000000000000000000100000000000100010002000020000000000000400000000100100010000000080100000004010000000000010000010100000000000800010404000010002100000100110000000122004010010500010084130102510d36 (by decide) (by decide) (by decide +kernel)
  have case397 := branch ({41,11,5} : Finset ℕ) 47 53 gap47 case395 case396
  have case398 := branch ({41,11,5} : Finset ℕ) 43 47 gap43 case394 case397
  have case399 := leaf ({43,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,43,44,50,55,64,80,86,88,100,110,121,125,128,160,172,176,200,215,220,242,250,256,275,320,344,352,400] 47 3 0x10000000000010100000100000000000800010404000010800100000110010000000122004010014100010084190102510d36 (by decide) (by decide) (by decide +kernel)
  have case400 := leaf ({47,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,44,47,50,55,64,80,88,94,100,110,121,125,128,160,176,188,200,220,235,242,250,256,275,320,352,376,400] 53 3 0x10000010000010000000100000000000800010404080010000100100100010000000122004010410100010084910102510d36 (by decide) (by decide) (by decide +kernel)
  have case401 := leaf ({53,11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,44,50,53,55,64,80,88,100,106,110,121,125,128,160,176,200,212,220,242,250,256,265,275,320,352,400] 59 3 0x100000000000100000001000000000008020104040000101001000001000100000001220044100101000100a4110102510d36 (by decide) (by decide) (by decide +kernel)
  have case402 := leaf ({11,5} : Finset ℕ) [1,2,4,5,8,10,11,16,20,22,25,32,40,44,50,55,64,80,88,100,110,121,125,128,160,176,200,220,242,250,256,275,320,352,400,440,484,500,512,550,605,625,640,704,800,880,968,1000,1024] 59 4 0x10000010000000100000000000000000000010000000000000000000100000000000000000000000100000000000000010002000020000000000000400000000100100010000000000100000000010000000000010000000100000000000800010404000010000100000100010000000122004010010100010084110102510d36 (by decide) (by decide) (by decide +kernel)
  have case403 := branch ({11,5} : Finset ℕ) 53 59 gap53 case401 case402
  have case404 := branch ({11,5} : Finset ℕ) 47 53 gap47 case400 case403
  have case405 := branch ({11,5} : Finset ℕ) 43 47 gap43 case399 case404
  have case406 := branch ({11,5} : Finset ℕ) 41 43 gap41 case398 case405
  have case407 := branch ({11,5} : Finset ℕ) 37 41 gap37 case393 case406
  have case408 := branch ({11,5} : Finset ℕ) 31 37 gap31 case386 case407
  have case409 := branch ({11,5} : Finset ℕ) 29 31 gap29 case383 case408
  have case410 := branch ({11,5} : Finset ℕ) 23 29 gap23 case374 case409
  have case411 := branch ({11,5} : Finset ℕ) 19 23 gap19 case353 case410
  have case412 := branch ({11,5} : Finset ℕ) 17 19 gap17 case340 case411
  have case413 := branch ({11,5} : Finset ℕ) 13 17 gap13 case259 case412
  have case414 := leaf ({23,19,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,19,20,23,25,26,32,34,38,40,46,50,52,64,65,68,76,80,85,92,95,100,104,115,125,128,130,136,152,160,169,170,184,190,200,208,221,230,247,250,256,260,272,289,299,304,320,323,325,338,340,361,368,380,391,400,416] 29 1 0x1000100801001020000140029000108020001001104800040200101004100060101000105200801109021101300144145069b2536 (by decide) (by decide) (by decide +kernel)
  have case415 := leaf ({29,19,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,19,20,25,26,29,32,34,38,40,50,52,58,64,65,68,76,80,85,95,100,104,116,125,128,130,136,145,152,160,169,170,190,200,208,221,232,247,250,256,260,272,289,290,304,320,323,325,338,340,361,377,380,400,416] 31 1 0x1000100001200020000140029000100060001001104800100200101004000060101020105201001108021101304140145261b2536 (by decide) (by decide) (by decide +kernel)
  have case416 := leaf ({19,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,19,20,25,26,32,34,38,40,50,52,64,65,68,76,80,85,95,100,104,125,128,130,136,152,160,169,170,190,200,208,221,247,250,256,260,272,289,304,320,323,325,338,340,361,380,400,416,425,442,475,494,500,512,520,544,578,608,625,640,646,650,676,680,722,760,800,832,845,850,884,950,988,1000,1024,1040,1088,1105,1156,1216,1235,1250,1280,1292,1300,1352,1360,1444,1445,1520,1600,1615,1625,1664,1690,1700,1768,1805,1900,1976,2000,2048,2080,2125,2176,2197,2210,2312,2375,2432,2470,2500,2560,2584,2600] 31 2 0x1000100000100000000000000100000004000000001000000000000008000000000000001000000000000000000000000040020000100000000000020000000000100000001000000000001000001000000000000000000100000000000000000000000200000000100000000000000001004000001000000000200800100000000000000000001000000000000000000300000000000000000000101000000000000101001000000040008000100000000000000100000000000020001000000000001000100000100100000000040000000000000001000000004200100000001000000000100000000040000000001100000044100020001000000040000000100000101001040000800000004000201000100001000020000140029000100020001001104800000200101004000060101000105200001108021101300140145061b2536 (by decide) (by decide) (by decide +kernel)
  have case417 := branch ({19,17,13,5} : Finset ℕ) 29 31 gap29 case415 case416
  have case418 := branch ({19,17,13,5} : Finset ℕ) 23 29 gap23 case414 case417
  have case419 := leaf ({29,23,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,23,25,26,29,32,34,40,46,50,52,58,64,65,68,80,85,92,100,104,115,116,125,128,130,136,145,160,169,170,184,200,208,221,230,232,250,256,260,272,289,290,299,320,325,338,340,368,377,391,400,416,425,442,460,464,493,500,512,520,529,544,575,578,580,598,625,640,650,667,676,680,725,736,754,782,800,832,841,845,850,884,920,928,986,1000,1024,1040] 31 1 0x100010000010004000000000000010100000000100000000422010000000100004000000400010020000000000110080004010002000000400014800000010002010100102000000110000400020100010080020100000014002100000806000100110400014020010100010006010002010520180110102100130414410526932536 (by decide) (by decide) (by decide +kernel)
  have case420 := leaf ({31,23,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,23,25,26,31,32,34,40,46,50,52,62,64,65,68,80,85,92,100,104,115,124,125,128,130,136,155,160,169,170,184,200,208,221,230,248,250,256,260,272,289,299,310,320,325,338,340,368,391,400,403,416] 37 1 0x100090080000100000014002100400802000100110500004020010100010006010800010530080110102100134014410586932536 (by decide) (by decide) (by decide +kernel)
  have case421 := leaf ({37,23,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,23,25,26,32,34,37,40,46,50,52,64,65,68,74,80,85,92,100,104,115,125,128,130,136,148,160,169,170,184,185,200,208,221,230,250,256,260,272,289,296,299,320,325,338,340,368,370,391,400,416,425,442,460,481,500,512,520,529,544,575,578,592,598,625,629,640,650,676,680,736,740,782,800,832,845,850,851,884,920,925,962,1000,1024,1040] 41 1 0x100010000010000000004000000002100000000100000000c20010000000100004000000000110000000000000110000004010022000000410004800000010002010100100002000010000400020100010080000500000014002100000902000100110400004020010100030006010010010520080110102104130014412506932536 (by decide) (by decide) (by decide +kernel)
  have case422 := leaf ({23,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,23,25,26,32,34,40,46,50,52,64,65,68,80,85,92,100,104,115,125,128,130,136,160,169,170,184,200,208,221,230,250,256,260,272,289,299,320,325,338,340,368,391,400,416,425,442,460,500,512,520,529,544,575,578,598,625,640,650,676,680,736,782,800,832,845,850,884,920,1000,1024,1040,1058,1088,1105,1150,1156,1196,1250,1280,1300,1352,1360,1445,1472,1495,1564,1600,1625,1664,1690,1700,1768,1840,1955,2000,2048,2080,2116,2125,2176,2197,2210,2300,2312,2392,2500,2560,2600,2645] 41 2 0x20000000000100000000010000000000000010000000000000000000000000010000000000000000000100100000000000000000000004002000010000000000002010000000010000000100000000000100000000000800000000000000000000000000010000000000000000010000000000000000100400000100000000020000010000000010000000000000000080000100000020000000000000000000010100000000000010000100000004000000000000100000000010400000000002000100000004000100010000010000000000000000000100000000100000000420010000000100004000000000010000000000000110000004010002000000400004800000010002010100100000000010000400020100010080000100000014002100000802000100110400004020010100010006010000010520080110102100130014410506932536 (by decide) (by decide) (by decide +kernel)
  have case423 := branch ({23,17,13,5} : Finset ℕ) 37 41 gap37 case421 case422
  have case424 := branch ({23,17,13,5} : Finset ℕ) 31 37 gap31 case420 case423
  have case425 := branch ({23,17,13,5} : Finset ℕ) 29 31 gap29 case419 case424
  have case426 := leaf ({31,29,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,29,31,32,34,40,50,52,58,62,64,65,68,80,85,100,104,116,124,125,128,130,136,145,155,160] 37 1 0x108020105301001100021001344140105a6132536 (by decide) (by decide) (by decide +kernel)
  have case427 := leaf ({29,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,29,32,34,40,50,52,58,64,65,68,80,85,100,104,116,125,128,130,136,145,160,169,170,200,208,221,232,250,256,260,272,289,290,320,325,338,340,377,400,416,425,442,464,493,500,512,520,544,578,580,625,640,650,676,680,725,754,800,832,841,845,850,884,928,986,1000,1024,1040,1088,1105,1156,1160,1250,1280,1300,1352,1360,1445,1450,1508,1600,1625,1664,1682,1690,1700,1768,1856,1885,1972,2000,2048,2080,2125,2176,2197,2210,2312,2320,2465,2500,2560,2600] 37 2 0x100000000010000000000000010000000020000000000000000000000000000000000010100000000000000000000000004002000010000000000002000000000010000000100000000000100000010000000000000000000002000000100000000000000000000010000000000000000100404000100000000020000010000000000000000000000100000000000000420000000000000000000010100000000000010000100000004000000000000000000000110000000000002000100000000000100010000010004000000000000010000000000100000000422010000000100000000000400000020000000000110000004010002000000000014000000010000010100102000000100000400020100010000020000000014002100000006000100110400010020010100000006010002010520100110002100130414010526132536 (by decide) (by decide) (by decide +kernel)
  have case428 := branch ({29,17,13,5} : Finset ℕ) 31 37 gap31 case426 case427
  have case429 := leaf ({31,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,31,32,34,40,50,52,62,64,65,68,80,85,100,104,124,125,128,130,136,155,160,169,170,200,208,221,248,250,256,260,272,289,310,320,325,338,340,400,403,416] 37 2 0x100090000000000000014002100400002000100110500000020010100000006010800010530000110002100134014010586132536 (by decide) (by decide) (by decide +kernel)
  have case430 := leaf ({37,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,32,34,37,40,50,52,64,65,68,74,80,85,100,104,125,128,130,136,148,160,169,170,185,200,208,221,250,256,260,272,289,296,320,325,338,340,370,400,416,425,442,481,500,512,520,544,578,592,625,629,640,650,676,680,740,800,832,845,850,884,925,962,1000,1024,1040,1088,1105,1156,1184,1250,1258,1280,1300,1352,1360,1369,1445,1480,1600,1625,1664,1690,1700,1768,1850,1924,2000,2048,2080,2125,2176,2197,2210,2312,2368,2405,2500,2516,2560,2600] 41 2 0x100000000010000000000100010000000000000000000000020000000010000000000000100000000000000000000000004002000010000000000002000000000010000000100000000000100000000000000000010000000000000000004000000000000000000010000000000000000100400000100000000020000010000000000000000000000000000010000000020000000000000000002010100000000000010000100000404000000000000000100000010000000000002000100000000000100010000010000000004000000002000000000100000000420010000000100000000000000100000000000000110000004010022000000010004000000010000010100100002000000000400020100010000000400000014002100000102000100110400000020010100020006010010010520000110002104130014012506132536 (by decide) (by decide) (by decide +kernel)
  have case431 := leaf ({41,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,32,34,40,41,50,52,64,65,68,80,82,85,100,104,125,128,130,136,160,164,169,170,200,205,208,221,250,256,260,272,289,320,325,328,338,340,400,410,416,425,442,500,512,520,533,544,578,625,640,650,656,676,680,697,800,820,832,845,850,884,1000,1024,1025,1040] 43 2 0x100030000010000000000000000000000000000100000000420010010000100000000000000000000000002000110000104010002000000000004000000010020010100100000000000000400020104010000000000000014012100000002000100110400000020012100000006110000010520000110002500130014030506132536 (by decide) (by decide) (by decide +kernel)
  have case432 := leaf ({43,17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,32,34,40,43,50,52,64,65,68,80,85,86,100,104,125,128,130,136,160,169,170,172,200,208,215,221,250,256,260,272,289,320,325,338,340,344,400,416] 47 2 0x100010000000000000114002100000002000100110400000020810100000016010000010520000110006100130014090506132536 (by decide) (by decide) (by decide +kernel)
  have case433 := leaf ({17,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,17,20,25,26,32,34,40,50,52,64,65,68,80,85,100,104,125,128,130,136,160,169,170,200,208,221,250,256,260,272,289,320,325,338,340,400,416,425,442,500,512,520,544,578,625,640,650,676,680,800,832,845,850,884,1000,1024,1040,1088,1105,1156,1250,1280,1300,1352,1360,1445,1600,1625,1664,1690,1700,1768,2000,2048,2080,2125,2176,2197,2210,2312,2500,2560,2600] 47 3 0x100000000010000000000000010000000000000000000000000000000000000000000000100000000000000000000000004002000010000000000002000000000010000000100000000000100000000000000000000000000000000000000000000000000000000010000000000000000100400000100000000020000010000000000000000000000000000000000000020000000000000000000010100000000000010000100000004000000000000000000000010000000000002000100000000000100010000010000000000000000000000000000100000000420010000000100000000000000000000000000000110000004010002000000000004000000010000010100100000000000000400020100010000000000000014002100000002000100110400000020010100000006010000010520000110002100130014010506132536 (by decide) (by decide) (by decide +kernel)
  have case434 := branch ({17,13,5} : Finset ℕ) 43 47 gap43 case432 case433
  have case435 := branch ({17,13,5} : Finset ℕ) 41 43 gap41 case431 case434
  have case436 := branch ({17,13,5} : Finset ℕ) 37 41 gap37 case430 case435
  have case437 := branch ({17,13,5} : Finset ℕ) 31 37 gap31 case429 case436
  have case438 := branch ({17,13,5} : Finset ℕ) 29 31 gap29 case428 case437
  have case439 := branch ({17,13,5} : Finset ℕ) 23 29 gap23 case425 case438
  have case440 := branch ({17,13,5} : Finset ℕ) 19 23 gap19 case418 case439
  have case441 := leaf ({23,19,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,19,20,23,25,26,32,38,40,46,50,52,64,65,76,80,92,95,100,104,115,125,128,130,152,160,169,184,190,200,208,230,247,250,256,260,299,304,320,325,338,361,368,380,400,416,437,460,475,494,500,512,520,529,575,598,608,625,640,650,676,722,736,760,800,832,845,874,920,950,988,1000,1024,1040] 29 2 0x100010000010010000000004000000100000000000400000020010000000100000000010000010004000000000010000004010002000100400000800000000002010100104000080010000020000100010000100102000004002100010800000000110480004000010100410002010100000520080110900110030014414106992536 (by decide) (by decide) (by decide +kernel)
  have case442 := leaf ({29,19,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,19,20,25,26,29,32,38,40,50,52,58,64,65,76,80,95,100,104,116,125,128,130,145,152,160,169,190,200,208,232,247,250,256,260,290,304,320,325,338,361,377,380,400,416] 31 2 0x100010000120002000004002100010004000000110480010000010100400002010102000520100110800110030414014126192536 (by decide) (by decide) (by decide +kernel)
  have case443 := leaf ({31,19,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,19,20,25,26,31,32,38,40,50,52,62,64,65,76,80,95,100,104,124,125,128,130,152,155,160] 37 2 0x10900000530000110800110034014014186192536 (by decide) (by decide) (by decide +kernel)
  have case444 := leaf ({19,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,19,20,25,26,32,38,40,50,52,64,65,76,80,95,100,104,125,128,130,152,160,169,190,200,208,247,250,256,260,304,320,325,338,361,380,400,416] 37 3 0x100010000100002000004002100010000000000110480000000010100400002010100000520000110800110030014014106192536 (by decide) (by decide) (by decide +kernel)
  have case445 := branch ({19,13,5} : Finset ℕ) 31 37 gap31 case443 case444
  have case446 := branch ({19,13,5} : Finset ℕ) 29 31 gap29 case442 case445
  have case447 := branch ({19,13,5} : Finset ℕ) 23 29 gap23 case441 case446
  have case448 := leaf ({29,23,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,23,25,26,29,32,40,46,50,52,58,64,65,80,92,100,104,115,116,125,128,130,145,160,169,184,200,208,230,232,250,256,260,290,299,320,325,338,368,377,400,416,460,464,500,512,520,529,575,580,598,625,640,650,667,676,725,736,754,800,832,841,845,920,928,1000,1024,1040,1058,1150,1160,1196,1250,1280,1300,1334,1352,1450,1472,1495,1508,1600,1625,1664,1682,1690,1840,1856,1885,2000,2048,2080,2116,2197,2300,2320,2392,2500,2560,2600,2645,2668] 31 2 0x10000020000000000100000000010000000000000010000000000000000000000000010000000000000000010000100000000000000000000000002000000000000000000010000000010000000100000000000100000000000000000000000000002000000100010000000000000000000000000000000000000404000100000000020000010000000000000000000000100080000100000400000000000000000000000100004000000010000100000004000000000000100000000100400000000000000000000004000100010000010000000000000000010100000000000000000022010000000100000000000400010020000000000010080004010002000000400010800000000002010100100000000110000000000100010000020100000004002100000804000000110400014000010100010002010002000520180110100100030414410126912536 (by decide) (by decide) (by decide +kernel)
  have case449 := leaf ({31,23,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,23,25,26,31,32,40,46,50,52,62,64,65,80,92,100,104,115,124,125,128,130,155,160] 37 2 0x10800000530080110100100034014410186912536 (by decide) (by decide) (by decide +kernel)
  have case450 := leaf ({37,23,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,23,25,26,32,37,40,46,50,52,64,65,74,80,92,100,104,115,125,128,130,148,160,169,184,185,200,208,230,250,256,260,296,299,320,325,338,368,370,400,416] 41 2 0x100010000000500000004002100000900000000110400004000010100030002010010000520080110100104030014412106912536 (by decide) (by decide) (by decide +kernel)
  have case451 := leaf ({23,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,23,25,26,32,40,46,50,52,64,65,80,92,100,104,115,125,128,130,160,169,184,200,208,230,250,256,260,299,320,325,338,368,400,416,460,500,512,520,529,575,598,625,640,650,676,736,800,832,845,920,1000,1024,1040,1058,1150,1196,1250,1280,1300,1352,1472,1495,1600,1625,1664,1690,1840,2000,2048,2080,2116,2197,2300,2392,2500,2560,2600,2645] 41 3 0x20000000000100000000010000000000000010000000000000000000000000010000000000000000000000100000000000000000000000002000000000000000000010000000010000000100000000000100000000000000000000000000000000000000010000000000000000000000000000000000000400000100000000020000010000000000000000000000000080000100000000000000000000000000000100000000000010000100000004000000000000100000000000400000000000000000000004000100010000010000000000000000000100000000000000000020010000000100000000000000010000000000000010000004010002000000400000800000000002010100100000000010000000000100010000000100000004002100000800000000110400004000010100010002010000000520080110100100030014410106912536 (by decide) (by decide) (by decide +kernel)
  have case452 := branch ({23,13,5} : Finset ℕ) 37 41 gap37 case450 case451
  have case453 := branch ({23,13,5} : Finset ℕ) 31 37 gap31 case449 case452
  have case454 := branch ({23,13,5} : Finset ℕ) 29 31 gap29 case448 case453
  have case455 := leaf ({31,29,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,29,31,32,40,50,52,58,62,64,65,80,100,104,116,124,125,128,130,145,155,160] 37 2 0x108020005301001100001000344140101a6112536 (by decide) (by decide) (by decide +kernel)
  have case456 := leaf ({29,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,29,32,40,50,52,58,64,65,80,100,104,116,125,128,130,145,160,169,200,208,232,250,256,260,290,320,325,338,377,400,416,464,500,512,520,580,625,640,650,676,725,754,800,832,841,845,928,1000,1024,1040,1160,1250,1280,1300,1352,1450,1508,1600,1625,1664,1682,1690,1856,1885,2000,2048,2080,2197,2320,2500,2560,2600] 37 3 0x100000000010000000000000010000000000000000000000000000000000000000000010000000000000000000000000000002000000000000000000000000000010000000100000000000100000000000000000000000000002000000100000000000000000000000000000000000000000404000100000000020000010000000000000000000000100000000000000400000000000000000000000100000000000010000100000004000000000000000000000100000000000000000000000000000100010000010000000000000000010000000000000000000022010000000100000000000400000020000000000010000004010002000000000010000000000000010100100000000100000000000100010000020000000004002100000004000000110400010000010100000002010002000520100110000100030414010126112536 (by decide) (by decide) (by decide +kernel)
  have case457 := branch ({29,13,5} : Finset ℕ) 31 37 gap31 case455 case456
  have case458 := leaf ({31,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,31,32,40,50,52,62,64,65,80,100,104,124,125,128,130,155,160,169,200,208,248,250,256,260,310,320,325,338,400,403,416] 37 3 0x100090000000000000004002100400000000000110500000000010100000002010800000530000110000100034014010186112536 (by decide) (by decide) (by decide +kernel)
  have case459 := leaf ({37,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,32,37,40,50,52,64,65,74,80,100,104,125,128,130,148,160,169,185,200,208,250,256,260,296,320,325,338,370,400,416,481,500,512,520,592,625,640,650,676,740,800,832,845,925,962,1000,1024,1040] 41 3 0x100010000010000000004000000002000000000000000000020010000000100000000000000100000000000000010000004010002000000010000000000000000010100100002000000000000000100010000000400000004002100000100000000110400000000010100020002010010000520000110000104030014012106112536 (by decide) (by decide) (by decide +kernel)
  have case460 := leaf ({41,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,32,40,41,50,52,64,65,80,82,100,104,125,128,130,160,164,169,200,205,208,250,256,260,320,325,328,338,400,410,416] 43 3 0x104010000000000000004012100000000000000110400000000012100000002110000000520000110000500030014030106112536 (by decide) (by decide) (by decide +kernel)
  have case461 := leaf ({43,13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,32,40,43,50,52,64,65,80,86,100,104,125,128,130,160,169,172,200,208,215,250,256,260,320,325,338,344,400,416] 47 3 0x100010000000000000104002100000000000000110400000000810100000012010000000520000110004100030014090106112536 (by decide) (by decide) (by decide +kernel)
  have case462 := leaf ({13,5} : Finset ℕ) [1,2,4,5,8,10,13,16,20,25,26,32,40,50,52,64,65,80,100,104,125,128,130,160,169,200,208,250,256,260,320,325,338,400,416,500,512,520,625,640,650,676,800,832,845,1000,1024,1040] 47 4 0x100010000010000000000000000000000000000000000000020010000000100000000000000000000000000000010000004010002000000000000000000000000010100100000000000000000000100010000000000000004002100000000000000110400000000010100000002010000000520000110000100030014010106112536 (by decide) (by decide) (by decide +kernel)
  have case463 := branch ({13,5} : Finset ℕ) 43 47 gap43 case461 case462
  have case464 := branch ({13,5} : Finset ℕ) 41 43 gap41 case460 case463
  have case465 := branch ({13,5} : Finset ℕ) 37 41 gap37 case459 case464
  have case466 := branch ({13,5} : Finset ℕ) 31 37 gap31 case458 case465
  have case467 := branch ({13,5} : Finset ℕ) 29 31 gap29 case457 case466
  have case468 := branch ({13,5} : Finset ℕ) 23 29 gap23 case454 case467
  have case469 := branch ({13,5} : Finset ℕ) 19 23 gap19 case447 case468
  have case470 := branch ({13,5} : Finset ℕ) 17 19 gap17 case440 case469
  have case471 := leaf ({23,19,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,19,20,23,25,32,34,38,40,46,50,64,68,76,80,85,92,95,100,115,125,128,136,152,160,170,184,190,200,230,250,256,272,289,304,320,323,340,361,368,380,391,400,425,437,460,475,500,512,529,544,575,578,608,625,640,646,680,722,736,760,782,800,850,874,920,950,1000,1024] 29 2 0x100000100000000000040000001000000000004000004000000000001000040000100000100040000000001000000004100020001000000048000000100020001001000000800100000200200000100801001020000100009000100020001000104000040000001004100040101000101200800109021101100044145029b0536 (by decide) (by decide) (by decide +kernel)
  have case472 := leaf ({29,19,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,19,20,25,29,32,34,38,40,50,58,64,68,76,80,85,95,100,116,125,128,136,145,152,160,170,190,200,232,250,256,272,289,290,304,320,323,340,361,380,400] 31 2 0x100001000020000100009000100060001000104000100000001004000040101020101201000108021101104040145221b0536 (by decide) (by decide) (by decide +kernel)
  have case473 := leaf ({31,19,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,19,20,25,31,32,34,38,40,50,62,64,68,76,80,85,95,100,124,125,128,136,152,155,160] 37 2 0x109000101300000108021101140040145821b0536 (by decide) (by decide) (by decide +kernel)
  have case474 := leaf ({19,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,19,20,25,32,34,38,40,50,64,68,76,80,85,95,100,125,128,136,152,160,170,190,200,250,256,272,289,304,320,323,340,361,380,400,425,475,500,512,544,578,608,625,640,646,680,722,760,800,850,950,1000,1024] 37 3 0x100000100000000000040000000000000000000000004000000000001000000000100000000040000000001000000004100020001000000040000000100000001001000000800000000000200000100001000020000100009000100020001000104000000000001004000040101000101200000108021101100040145021b0536 (by decide) (by decide) (by decide +kernel)
  have case475 := branch ({19,17,5} : Finset ℕ) 31 37 gap31 case473 case474
  have case476 := branch ({19,17,5} : Finset ℕ) 29 31 gap29 case472 case475
  have case477 := branch ({19,17,5} : Finset ℕ) 23 29 gap23 case471 case476
  have case478 := leaf ({29,23,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,23,25,29,32,34,40,46,50,58,64,68,80,85,92,100,115,116,125,128,136,145,160,170,184,200,230,232,250,256,272,289,290,320,340,368,391,400,425,460,464,493,500,512,529,544,575,578,580,625,640,667,680,725,736,782,800,841,850,920,928,986,1000,1024,1058,1088,1150,1156,1160,1250,1280,1334,1360,1445,1450,1472,1564,1600,1682,1700,1840,1856,1955,1972,2000,2048,2116,2125,2176,2300,2312,2320,2465,2500,2560,2645,2668] 31 2 0x10000020000000000000000000010000000000000010000000020000000000000000000000000000000000010100100000000000000000000000000000010000000000002010000000000000000100000000000100000010000800000000000000000000000100010000000000000000000000000000000000100004000000000000000000010000000010000000000000000000000100000420000000000000000000010000004000000000000100000004000000000000000000000110400000000000000100000004000000010000010004000000000000010100000000000000000402000000000100004000000000010020000000000100080000010002000000000014800000010002000100102000000110000000020000010080000100000010000100000006000100010400014000000100010004010002010120180010102100110404410522930536 (by decide) (by decide) (by decide +kernel)
  have case479 := leaf ({31,23,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,23,25,31,32,34,40,46,50,62,64,68,80,85,92,100,115,124,125,128,136,155,160] 37 2 0x10800010130080010102100114004410582930536 (by decide) (by decide) (by decide +kernel)
  have case480 := leaf ({37,23,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,23,25,32,34,37,40,46,50,64,68,74,80,85,92,100,115,125,128,136,148,160,170,184,185,200,230,250,256,272,289,296,320,340,368,370,391,400] 41 2 0x10080000500000010000100000102000100010400004000000100030004010010010120080010102104110004412502930536 (by decide) (by decide) (by decide +kernel)
  have case481 := leaf ({23,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,23,25,32,34,40,46,50,64,68,80,85,92,100,115,125,128,136,160,170,184,200,230,250,256,272,289,320,340,368,391,400,425,460,500,512,529,544,575,578,625,640,680,736,782,800,850,920,1000,1024,1058,1088,1150,1156,1250,1280,1360,1445,1472,1564,1600,1700,1840,1955,2000,2048,2116,2125,2176,2300,2312,2500,2560,2645] 41 3 0x20000000000000000000010000000000000010000000000000000000000000000000000000000000000100100000000000000000000000000000010000000000002010000000000000000100000000000100000000000800000000000000000000000000010000000000000000000000000000000000100000000000000000000000010000000010000000000000000000000100000020000000000000000000010000000000000000000100000004000000000000000000000010400000000000000100000004000000010000010000000000000000000100000000000000000400000000000100004000000000010000000000000100000000010002000000000004800000010002000100100000000010000000020000010080000100000010000100000002000100010400004000000100010004010000010120080010102100110004410502930536 (by decide) (by decide) (by decide +kernel)
  have case482 := branch ({23,17,5} : Finset ℕ) 37 41 gap37 case480 case481
  have case483 := branch ({23,17,5} : Finset ℕ) 31 37 gap31 case479 case482
  have case484 := branch ({23,17,5} : Finset ℕ) 29 31 gap29 case478 case483
  have case485 := leaf ({31,29,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,29,31,32,34,40,50,58,62,64,68,80,85,100,116,124,125,128,136,145,155,160] 37 2 0x108020101301000100021001144040105a2130536 (by decide) (by decide) (by decide +kernel)
  have case486 := leaf ({37,29,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,29,32,34,37,40,50,58,64,68,74,80,85,100,116,125,128,136,145,148,160,170,185,200,232,250,256,272,289,290,296,320,340,370,400] 41 2 0x10000000400000010000100000106000100010400010000000100020004010012010120100010002104110404012522130536 (by decide) (by decide) (by decide +kernel)
  have case487 := leaf ({29,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,29,32,34,40,50,58,64,68,80,85,100,116,125,128,136,145,160,170,200,232,250,256,272,289,290,320,340,400,425,464,493,500,512,544,578,580,625,640,680,725,800,841,850,928,986,1000,1024] 41 3 0x10000010004000000000000010000000000000000000402000000000100000000000000000020000000000100000000010002000000000014000000010000000100102000000100000000020000010000000000000010000100000006000100010400010000000100000004010002010120100010002100110404010522130536 (by decide) (by decide) (by decide +kernel)
  have case488 := branch ({29,17,5} : Finset ℕ) 37 41 gap37 case486 case487
  have case489 := branch ({29,17,5} : Finset ℕ) 31 37 gap31 case485 case488
  have case490 := leaf ({31,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,31,32,34,40,50,62,64,68,80,85,100,124,125,128,136,155,160,170,200,248,250,256,272,289,310,320,340,400] 37 3 0x10000000000000010000100400002000100010500000000000100000004010800010130000010002100114004010582130536 (by decide) (by decide) (by decide +kernel)
  have case491 := leaf ({37,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,32,34,37,40,50,64,68,74,80,85,100,125,128,136,148,160,170,185,200,250,256,272,289,296,320,340,370,400,425,500,512,544,578,592,625,629,640,680,740,800,850,925,1000,1024,1088,1156,1184,1250,1258,1280,1360,1369,1445,1480,1600,1700,1850,2000,2048,2125,2176,2312,2368,2500,2516,2560] 41 3 0x10000000000100010000000000000000000000000000000010000000000000100000000000000000000000000000000010000000000002000000000000000000100000000000100000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000010000000000000000000000000000010000000020000000000000000002010000000000000000000100000404000000000000000100000010000000000000000100000000000000010000010000000000000000002000000000000000000400000000000100000000000000100000000000000100000000010022000000010004000000010000000100100000000000000000020000010000000400000010000100000102000100010400000000000100020004010010010120000010002104110004012502130536 (by decide) (by decide) (by decide +kernel)
  have case492 := leaf ({41,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,32,34,40,41,50,64,68,80,82,85,100,125,128,136,160,164,170,200,205,250,256,272,289,320,328,340,400,410,425,500,512,544,578,625,640,656,680,697,800,820,850,1000,1024,1025] 43 3 0x30000010000000000000000000000000000000000000400000010000100000000000000000000000002000100000100010002000000000004000000010000000100100000000000000000020004010000000000000010010100000002000100010400000000002100000004110000010120000010002500110004030502130536 (by decide) (by decide) (by decide +kernel)
  have case493 := leaf ({43,17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,32,34,40,43,50,64,68,80,85,86,100,125,128,136,160,170,172,200,215,250,256,272,289,320,340,344,400] 47 3 0x10000000000000110000100000002000100010400000000800100000014010000010120000010006100110004090502130536 (by decide) (by decide) (by decide +kernel)
  have case494 := leaf ({17,5} : Finset ℕ) [1,2,4,5,8,10,16,17,20,25,32,34,40,50,64,68,80,85,100,125,128,136,160,170,200,250,256,272,289,320,340,400,425,500,512,544,578,625,640,680,800,850,1000,1024] 47 4 0x10000010000000000000000000000000000000000000400000000000100000000000000000000000000000100000000010002000000000004000000010000000100100000000000000000020000010000000000000010000100000002000100010400000000000100000004010000010120000010002100110004010502130536 (by decide) (by decide) (by decide +kernel)
  have case495 := branch ({17,5} : Finset ℕ) 43 47 gap43 case493 case494
  have case496 := branch ({17,5} : Finset ℕ) 41 43 gap41 case492 case495
  have case497 := branch ({17,5} : Finset ℕ) 37 41 gap37 case491 case496
  have case498 := branch ({17,5} : Finset ℕ) 31 37 gap31 case490 case497
  have case499 := branch ({17,5} : Finset ℕ) 29 31 gap29 case489 case498
  have case500 := branch ({17,5} : Finset ℕ) 23 29 gap23 case484 case499
  have case501 := branch ({17,5} : Finset ℕ) 19 23 gap19 case477 case500
  have case502 := leaf ({29,23,19,5} : Finset ℕ) [1,2,4,5,8,10,16,19,20,23,25,29,32,38,40,46,50,58,64,76,80,92,95,100,115,116,125,128,145,152,160] 31 2 0x10102000120180010900110010404414122990536 (by decide) (by decide) (by decide +kernel)
  have case503 := leaf ({23,19,5} : Finset ℕ) [1,2,4,5,8,10,16,19,20,23,25,32,38,40,46,50,64,76,80,92,95,100,115,125,128,152,160,184,190,200,230,250,256,304,320,361,368,380,400,437,460,475,500,512,529,575,608,625,640,722,736,760,800,874,920,950,1000,1024,1058,1150,1216,1250,1280,1444,1472,1520,1600,1748,1805,1840,1900,2000,2048,2116,2185,2300,2375,2432,2500,2560,2645] 31 3 0x20000000000000000000010000000000000010000000000000000100000000000000800000000000000000100000000000000000000000000002000000000000000010000000000000000100000000000100000000000000000000000010000000000000010000000020000000000000100000000000000000000000000000000000010000000000000000000100000000000100000010000000000000000000000000000000000000000100000004000000010000000000000000400000000000000000000004000000010000010000000000004000000100000000000400000000000000000100000000010000010004000000000000000000010002000100000000800000000002000100100000080010000020000000010000100102000000000100010000000000010400004000000100410000010100000120080010900110010004414102990536 (by decide) (by decide) (by decide +kernel)
  have case504 := branch ({23,19,5} : Finset ℕ) 29 31 gap29 case502 case503
  have case505 := leaf ({29,19,5} : Finset ℕ) [1,2,4,5,8,10,16,19,20,25,29,32,38,40,50,58,64,76,80,95,100,116,125,128,145,152,160,190,200,232,250,256,290,304,320,361,380,400,464,475,500,512,551,580,608,625,640,722,725,760,800,841,928,950,1000,1024] 31 3 0x10000010000000000004000010000000000000000000002000000000100000000010000000024000000000000000000010002000100000010000000800000000100100000080100000000000000010000100002000000000100010004000000010400010000000100400000010102000120100010800110010404014122190536 (by decide) (by decide) (by decide +kernel)
  have case506 := leaf ({31,19,5} : Finset ℕ) [1,2,4,5,8,10,16,19,20,25,31,32,38,40,50,62,64,76,80,95,100,124,125,128,152,155,160] 37 3 0x10900000130000010800110014004014182190536 (by decide) (by decide) (by decide +kernel)
  have case507 := leaf ({19,5} : Finset ℕ) [1,2,4,5,8,10,16,19,20,25,32,38,40,50,64,76,80,95,100,125,128,152,160,190,200,250,256,304,320,361,380,400,475,500,512,608,625,640,722,760,800,950,1000,1024] 37 4 0x10000010000000000004000000000000000000000000000000000000100000000010000000004000000000000000000010002000100000000000000000000000100100000080000000000000000010000100002000000000100010000000000010400000000000100400000010100000120000010800110010004014102190536 (by decide) (by decide) (by decide +kernel)
  have case508 := branch ({19,5} : Finset ℕ) 31 37 gap31 case506 case507
  have case509 := branch ({19,5} : Finset ℕ) 29 31 gap29 case505 case508
  have case510 := branch ({19,5} : Finset ℕ) 23 29 gap23 case504 case509
  have case511 := leaf ({31,29,23,5} : Finset ℕ) [1,2,4,5,8,10,16,20,23,25,29,31,32,40,46,50,58,62,64,80,92,100,115,116,124,125,128,145,155,160] 37 2 0x108020001301800101001000144044101a2910536 (by decide) (by decide) (by decide +kernel)
  have case512 := leaf ({29,23,5} : Finset ℕ) [1,2,4,5,8,10,16,20,23,25,29,32,40,46,50,58,64,80,92,100,115,116,125,128,145,160,184,200,230,232,250,256,290,320,368,400,460,464,500,512,529,575,580,625,640,667,725,736,800,841,920,928,1000,1024] 37 3 0x10000010000000000000000010100000000000000000002000000000100000000000000010020000000000000080000010002000000000010800000000002000100100000000110000000000000010000000100000000000100000004000000010400014000000100010000010002000120180010100100010404410122910536 (by decide) (by decide) (by decide +kernel)
  have case513 := branch ({29,23,5} : Finset ℕ) 31 37 gap31 case511 case512
  have case514 := leaf ({31,23,5} : Finset ℕ) [1,2,4,5,8,10,16,20,23,25,31,32,40,46,50,62,64,80,92,100,115,124,125,128,155,160] 37 3 0x10800000130080010100100014004410182910536 (by decide) (by decide) (by decide +kernel)
  have case515 := leaf ({37,23,5} : Finset ℕ) [1,2,4,5,8,10,16,20,23,25,32,37,40,46,50,64,74,80,92,100,115,125,128,148,160,184,185,200,230,250,256,296,320,368,370,400] 41 3 0x10000000500000000000100000100000000010400004000000100030000010010000120080010100104010004412102910536 (by decide) (by decide) (by decide +kernel)
  have case516 := leaf ({41,23,5} : Finset ℕ) [1,2,4,5,8,10,16,20,23,25,32,40,41,46,50,64,80,82,92,100,115,125,128,160,164,184,200,205,230,250,256,320,328,368,400,410] 43 3 0x4010000000100000000010100000000000000010400004000002100010000110000000120080010100500010004430102910536 (by decide) (by decide) (by decide +kernel)
  have case517 := leaf ({23,5} : Finset ℕ) [1,2,4,5,8,10,16,20,23,25,32,40,46,50,64,80,92,100,115,125,128,160,184,200,230,250,256,320,368,400,460,500,512,529,575,625,640,736,800,920,1000,1024] 43 4 0x10000010000000000000000000100000000000000000000000000000100000000000000010000000000000000000000010002000000000000800000000002000100100000000010000000000000010000000100000000000100000000000000010400004000000100010000010000000120080010100100010004410102910536 (by decide) (by decide) (by decide +kernel)
  have case518 := branch ({23,5} : Finset ℕ) 41 43 gap41 case516 case517
  have case519 := branch ({23,5} : Finset ℕ) 37 41 gap37 case515 case518
  have case520 := branch ({23,5} : Finset ℕ) 31 37 gap31 case514 case519
  have case521 := branch ({23,5} : Finset ℕ) 29 31 gap29 case513 case520
  have case522 := leaf ({31,29,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,29,31,32,40,50,58,62,64,80,100,116,124,125,128,145,155,160] 37 3 0x108020001301000100001000144040101a2110536 (by decide) (by decide) (by decide +kernel)
  have case523 := leaf ({37,29,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,29,32,37,40,50,58,64,74,80,100,116,125,128,145,148,160,185,200,232,250,256,290,296,320,370,400] 41 3 0x10000000400000000000100000104000000010400010000000100020000010012000120100010000104010404012122110536 (by decide) (by decide) (by decide +kernel)
  have case524 := leaf ({29,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,29,32,40,50,58,64,80,100,116,125,128,145,160,200,232,250,256,290,320,400,464,500,512,580,625,640,725,800,841,928,1000,1024] 41 4 0x10000010000000000000000010000000000000000000002000000000100000000000000000020000000000000000000010002000000000010000000000000000100100000000100000000000000010000000000000000000100000004000000010400010000000100000000010002000120100010000100010404010122110536 (by decide) (by decide) (by decide +kernel)
  have case525 := branch ({29,5} : Finset ℕ) 37 41 gap37 case523 case524
  have case526 := branch ({29,5} : Finset ℕ) 31 37 gap31 case522 case525
  have case527 := leaf ({31,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,31,32,40,50,62,64,80,100,124,125,128,155,160,200,248,250,256,310,320,400] 37 4 0x10000000000000000000100400000000000010500000000000100000000010800000130000010000100014004010182110536 (by decide) (by decide) (by decide +kernel)
  have case528 := leaf ({41,37,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,32,37,40,41,50,64,74,80,82,100,125,128,148,160,164,185,200,205,250,256,296,320,328,370,400,410] 43 3 0x4010000000400000000010100000100000000010400000000002100020000110010000120000010000504010004032102110536 (by decide) (by decide) (by decide +kernel)
  have case529 := leaf ({37,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,32,37,40,50,64,74,80,100,125,128,148,160,185,200,250,256,296,320,370,400,500,512,592,625,640,740,800,925,1000,1024] 43 4 0x10000010000000000000000002000000000000000000000000000000100000000000000100000000000000000000000010002000000010000000000000000000100100000000000000000000000010000000400000000000100000100000000010400000000000100020000010010000120000010000104010004012102110536 (by decide) (by decide) (by decide +kernel)
  have case530 := branch ({37,5} : Finset ℕ) 41 43 gap41 case528 case529
  have case531 := leaf ({41,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,32,40,41,50,64,80,82,100,125,128,160,164,200,205,250,256,320,328,400,410] 43 4 0x4010000000000000000010100000000000000010400000000002100000000110000000120000010000500010004030102110536 (by decide) (by decide) (by decide +kernel)
  have case532 := leaf ({43,5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,32,40,43,50,64,80,86,100,125,128,160] 47 4 0x10000000120000010004100010004090102110536 (by decide) (by decide) (by decide +kernel)
  have case533 := leaf ({5} : Finset ℕ) [1,2,4,5,8,10,16,20,25,32,40,50,64,80,100,125,128,160,200,250,256,320,400] 47 5 0x10000000000000000000100000000000000010400000000000100000000010000000120000010000100010004010102110536 (by decide) (by decide) (by decide +kernel)
  have case534 := branch ({5} : Finset ℕ) 43 47 gap43 case532 case533
  have case535 := branch ({5} : Finset ℕ) 41 43 gap41 case531 case534
  have case536 := branch ({5} : Finset ℕ) 37 41 gap37 case530 case535
  have case537 := branch ({5} : Finset ℕ) 31 37 gap31 case527 case536
  have case538 := branch ({5} : Finset ℕ) 29 31 gap29 case526 case537
  have case539 := branch ({5} : Finset ℕ) 23 29 gap23 case521 case538
  have case540 := branch ({5} : Finset ℕ) 19 23 gap19 case510 case539
  have case541 := branch ({5} : Finset ℕ) 17 19 gap17 case501 case540
  have case542 := branch ({5} : Finset ℕ) 13 17 gap13 case470 case541
  have case543 := branch ({5} : Finset ℕ) 11 13 gap11 case413 case542
  have gap7 : ∀ z : Fin 11, z.val.Prime → 7 ≤ z.val → z.val = 7 := by decide +kernel
  have case545 := branch ({5} : Finset ℕ) 7 11 gap7 case80 case543
  have case546 := leaf ({17,13,11,7} : Finset ℕ) [1,2,4,7,8,11,13,14,16,17,22,26,28,32,34,44,49,52,56,64,68,77,88,91,98,104,112,119,121,128,136,143,154] 19 2 0x400810102810104090020110112100514436996 (by decide) (by decide) (by decide +kernel)
  have case547 := leaf ({13,11,7} : Finset ℕ) [1,2,4,7,8,11,13,14,16,22,26,28,32,44,49,52,56,64,77,88,91,98,104,112,121,128,143,154,169,176,182,196,208,224,242,256,286,308,338,343,352,364,392,416] 19 3 0x100000100000010010084000000100000400000010004000100010010004102000400800102010104090020010112100114416996 (by decide) (by decide) (by decide +kernel)
  have case548 := branch ({13,11,7} : Finset ℕ) 17 19 gap17 case546 case547
  have case549 := leaf ({19,17,11,7} : Finset ℕ) [1,2,4,7,8,11,14,16,17,19,22,28,32,34,38,44,49,56,64,68,76,77,88,98,112,119,121,128,133,136,152,154] 23 2 0x5000121028100040100301101021045104b4996 (by decide) (by decide) (by decide +kernel)
  have case550 := leaf ({17,11,7} : Finset ℕ) [1,2,4,7,8,11,14,16,17,22,28,32,34,44,49,56,64,68,77,88,98,112,119,121,128,136,154,176,187,196,224,238,242,256,272,289,308,343,352,374,392] 23 3 0x100004000010080000000100002000100010004400100000010080100000400010102810004010020110102100510434996 (by decide) (by decide) (by decide +kernel)
  have case551 := branch ({17,11,7} : Finset ℕ) 19 23 gap19 case549 case550
  have case552 := leaf ({19,11,7} : Finset ℕ) [1,2,4,7,8,11,14,16,19,22,28,32,38,44,49,56,64,76,77,88,98,112,121,128,133,152,154,176,196,209,224,242,256,266,304,308,343,352,361,392,418] 23 3 0x400000100000002010080000000110000000004010004000100020010000100000500002102010004010030010102104110494996 (by decide) (by decide) (by decide +kernel)
  have case553 := leaf ({11,7} : Finset ℕ) [1,2,4,7,8,11,14,16,22,28,32,44,49,56,64,77,88,98,112,121,128,154,176,196,224,242,256,308,343,352,392,448,484,512,539,616,686,704,784,847,896,968,1024,1078,1232,1331,1372,1408,1568,1694,1792,1936,2048,2156,2401,2464,2662] 23 4 0x400000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000100000000000000000000000000100000000000000000000000000010000000000000000000000000000000000010000000000000000000000004000000000000000000000000000000100000000000000000000000000000000000000010000000010000000000800000000000000000000000100000000000000000000000000000000000000400000000000010000000000000100000000000000000100000000000080000000000000010000000000000000000100004000000000000000010000000000000000000800000100000010000000010000000000000100000000010080000000100000000000010004000100000010000100000400000102010004010020010102100110414996 (by decide) (by decide) (by decide +kernel)
  have case554 := branch ({11,7} : Finset ℕ) 19 23 gap19 case552 case553
  have case555 := branch ({11,7} : Finset ℕ) 17 19 gap17 case551 case554
  have case556 := branch ({11,7} : Finset ℕ) 13 17 gap13 case548 case555
  have case557 := leaf ({17,13,7} : Finset ℕ) [1,2,4,7,8,13,14,16,17,26,28,32,34,49,52,56,64,68,91,98,104,112,119,128,136] 19 3 0x10100810104080000110112000514036196 (by decide) (by decide) (by decide +kernel)
  have case558 := leaf ({19,13,7} : Finset ℕ) [1,2,4,7,8,13,14,16,19,26,28,32,38,49,52,56] 23 3 0x112004114096196 (by decide) (by decide) (by decide +kernel)
  have case559 := leaf ({13,7} : Finset ℕ) [1,2,4,7,8,13,14,16,26,28,32,49,52,56] 23 4 0x112000114016196 (by decide) (by decide) (by decide +kernel)
  have case560 := branch ({13,7} : Finset ℕ) 19 23 gap19 case558 case559
  have case561 := branch ({13,7} : Finset ℕ) 17 19 gap17 case557 case560
  have case562 := leaf ({19,17,7} : Finset ℕ) [1,2,4,7,8,14,16,17,19,28,32,34,38,49,56,64,68,76,98,112,119,128,133,136,152] 23 3 0x1000121008100040000101101020045100b4196 (by decide) (by decide) (by decide +kernel)
  have case563 := leaf ({17,7} : Finset ℕ) [1,2,4,7,8,14,16,17,28,32,34,49,56,64,68,98,112,119,128,136,196,224,238,256,272,289,343,392] 23 4 0x100000000000080000000000002000100010000400100000010000000000000010100810004000000110102000510034196 (by decide) (by decide) (by decide +kernel)
  have case564 := branch ({17,7} : Finset ℕ) 19 23 gap19 case562 case563
  have case565 := leaf ({19,7} : Finset ℕ) [1,2,4,7,8,14,16,19,28,32,38,49,56,64,76,98,112,128,133,152,196,224,256,266,304,343,361,392] 23 4 0x100000002000080000000010000000004010000000100000010000000000100002100010004000010010102004110094196 (by decide) (by decide) (by decide +kernel)
  have case566 := leaf ({23,7} : Finset ℕ) [1,2,4,7,8,14,16,23,28,32,46,49,56] 29 4 0x102400110814196 (by decide) (by decide) (by decide +kernel)
  have case567 := leaf ({7} : Finset ℕ) [1,2,4,7,8,14,16,28,32,49,56] 29 5 0x102000110014196 (by decide) (by decide) (by decide +kernel)
  have case568 := branch ({7} : Finset ℕ) 23 29 gap23 case566 case567
  have case569 := branch ({7} : Finset ℕ) 19 23 gap19 case565 case568
  have case570 := branch ({7} : Finset ℕ) 17 19 gap17 case564 case569
  have case571 := branch ({7} : Finset ℕ) 13 17 gap13 case561 case570
  have case572 := branch ({7} : Finset ℕ) 11 13 gap11 case556 case571
  have case573 := leaf ({19,17,13,11} : Finset ℕ) [1,2,4,8,11,13,16,17,19,22,26,32,34,38,44,52,64,68,76,88,104,121,128,136,143,152,169,176,187,208,209,221,242,247,256,272,286,289,304,323,338,352,361,374,416,418,442,484,494,512,544,572,578,608,646,676,704,722,748,832,836,884,968,988,1024] 23 2 0x100000000100001000000000000000000001000000000001100000000000000000000100000040001000000100000004000000001000000041000000100000001000040100000000004000005000000000040020100040008000100024001000100840000200300000801020001008101020001000100101100101045044b2916 (by decide) (by decide) (by decide +kernel)
  have case574 := leaf ({23,17,13,11} : Finset ℕ) [1,2,4,8,11,13,16,17,22,23,26,32,34,44,46,52,64,68,88,92,104,121,128,136,143] 29 2 0x810102000100110000110010500504c32916 (by decide) (by decide) (by decide +kernel)
  have case575 := leaf ({17,13,11} : Finset ℕ) [1,2,4,8,11,13,16,17,22,26,32,34,44,52,64,68,88,104,121,128,136,143] 29 3 0x810102000100010000110010100504432916 (by decide) (by decide) (by decide +kernel)
  have case576 := branch ({17,13,11} : Finset ℕ) 23 29 gap23 case574 case575
  have case577 := branch ({17,13,11} : Finset ℕ) 19 23 gap19 case573 case576
  have case578 := leaf ({23,19,13,11} : Finset ℕ) [1,2,4,8,11,13,16,19,22,23,26,32,38,44,46,52,64,76,88,92,104,121,128,143,152] 29 2 0x100800102000100110010010010504104c92916 (by decide) (by decide) (by decide +kernel)
  have case579 := leaf ({19,13,11} : Finset ℕ) [1,2,4,8,11,13,16,19,22,26,32,38,44,52,64,76,88,104,121,128,143,152,169,176,208,209,242,247,256,286,304,338,352,361,416,418] 29 3 0x500000000000002010004000000010000400000010084000000030000000102000100800102000100010010010010104104492916 (by decide) (by decide) (by decide +kernel)
  have case580 := branch ({19,13,11} : Finset ℕ) 23 29 gap23 case578 case579
  have case581 := leaf ({23,13,11} : Finset ℕ) [1,2,4,8,11,13,16,22,23,26,32,44,46,52] 29 3 0x10500104c12916 (by decide) (by decide) (by decide +kernel)
  have case582 := leaf ({13,11} : Finset ℕ) [1,2,4,8,11,13,16,22,26,32,44,52,64,88,104,121,128,143] 29 4 0x800102000100010000010010100104412916 (by decide) (by decide) (by decide +kernel)
  have case583 := branch ({13,11} : Finset ℕ) 23 29 gap23 case581 case582
  have case584 := branch ({13,11} : Finset ℕ) 19 23 gap19 case580 case583
  have case585 := branch ({13,11} : Finset ℕ) 17 19 gap17 case577 case584
  have case586 := leaf ({23,19,17,11} : Finset ℕ) [1,2,4,8,11,16,17,19,22,23,32,34,38,44,46,64,68,76,88,92,121,128,136,152] 29 2 0x100010102000000110010110000504500cb0916 (by decide) (by decide) (by decide +kernel)
  have case587 := leaf ({19,17,11} : Finset ℕ) [1,2,4,8,11,16,17,19,22,32,34,38,44,64,68,76,88,121,128,136,152,176,187,209,242,256,272,289,304,323,352,361,374,418] 29 3 0x4000000000040020100000008000100020001000100040000000200000801000001000101020000000100101100001045004b0916 (by decide) (by decide) (by decide +kernel)
  have case588 := branch ({19,17,11} : Finset ℕ) 23 29 gap23 case586 case587
  have case589 := leaf ({23,17,11} : Finset ℕ) [1,2,4,8,11,16,17,22,23,32,34,44,46] 29 3 0x500500c30916 (by decide) (by decide) (by decide +kernel)
  have case590 := leaf ({17,11} : Finset ℕ) [1,2,4,8,11,16,17,22,32,34,44,64,68,88,121,128,136] 29 4 0x10102000000010000110000100500430916 (by decide) (by decide) (by decide +kernel)
  have case591 := branch ({17,11} : Finset ℕ) 23 29 gap23 case589 case590
  have case592 := branch ({17,11} : Finset ℕ) 19 23 gap19 case588 case591
  have case593 := leaf ({23,19,11} : Finset ℕ) [1,2,4,8,11,16,19,22,23,32,38,44,46,64,76,88,92,121,128,152] 29 3 0x100000102000000110010010000504100c90916 (by decide) (by decide) (by decide +kernel)
  have case594 := leaf ({19,11} : Finset ℕ) [1,2,4,8,11,16,19,22,32,38,44,64,76,88,121,128,152,176,209,242,256,304,352,361,418] 29 4 0x400000000000002010000000000010000000000010004000000020000000100000100000102000000010010010000104100490916 (by decide) (by decide) (by decide +kernel)
  have case595 := branch ({19,11} : Finset ℕ) 23 29 gap23 case593 case594
  have case596 := leaf ({23,11} : Finset ℕ) [1,2,4,8,11,16,22,23,32,44,46] 29 4 0x500100c10916 (by decide) (by decide) (by decide +kernel)
  have case597 := leaf ({11} : Finset ℕ) [1,2,4,8,11,16,22,32,44,64,88,121,128,176,242,256,352] 29 5 0x10000000000000000000000010004000000000000000100000000000102000000010000010000100100410916 (by decide) (by decide) (by decide +kernel)
  have case598 := branch ({11} : Finset ℕ) 23 29 gap23 case596 case597
  have case599 := branch ({11} : Finset ℕ) 19 23 gap19 case595 case598
  have case600 := branch ({11} : Finset ℕ) 17 19 gap17 case592 case599
  have case601 := branch ({11} : Finset ℕ) 13 17 gap13 case585 case600
  have case602 := leaf ({23,19,17,13} : Finset ℕ) [1,2,4,8,13,16,17,19,23,26,32,34,38,46,52] 29 2 0x104045048b2116 (by decide) (by decide) (by decide +kernel)
  have case603 := leaf ({19,17,13} : Finset ℕ) [1,2,4,8,13,16,17,19,26,32,34,38,52,64,68,76,104,128,136,152] 29 3 0x1000101000001000000101100100045040b2116 (by decide) (by decide) (by decide +kernel)
  have case604 := branch ({19,17,13} : Finset ℕ) 23 29 gap23 case602 case603
  have case605 := leaf ({23,17,13} : Finset ℕ) [1,2,4,8,13,16,17,23,26,32,34,46,52] 29 3 0x10400504832116 (by decide) (by decide) (by decide +kernel)
  have case606 := leaf ({17,13} : Finset ℕ) [1,2,4,8,13,16,17,26,32,34,52] 29 4 0x10000504032116 (by decide) (by decide) (by decide +kernel)
  have case607 := branch ({17,13} : Finset ℕ) 23 29 gap23 case605 case606
  have case608 := branch ({17,13} : Finset ℕ) 19 23 gap19 case604 case607
  have case609 := leaf ({23,19,13} : Finset ℕ) [1,2,4,8,13,16,19,23,26,32,38,46,52] 29 3 0x10404104892116 (by decide) (by decide) (by decide +kernel)
  have case610 := leaf ({19,13} : Finset ℕ) [1,2,4,8,13,16,19,26,32,38,52,64,76,104,128,152] 29 4 0x100000100000100000010010010004104092116 (by decide) (by decide) (by decide +kernel)
  have case611 := branch ({19,13} : Finset ℕ) 23 29 gap23 case609 case610
  have case612 := leaf ({23,13} : Finset ℕ) [1,2,4,8,13,16,23,26,32,46,52] 29 4 0x10400104812116 (by decide) (by decide) (by decide +kernel)
  have case613 := leaf ({13} : Finset ℕ) [1,2,4,8,13,16,26,32,52] 29 5 0x10000104012116 (by decide) (by decide) (by decide +kernel)
  have case614 := branch ({13} : Finset ℕ) 23 29 gap23 case612 case613
  have case615 := branch ({13} : Finset ℕ) 19 23 gap19 case611 case614
  have case616 := branch ({13} : Finset ℕ) 17 19 gap17 case608 case615
  have case617 := leaf ({23,19,17} : Finset ℕ) [1,2,4,8,16,17,19,23,32,34,38,46] 29 3 0x4045008b0116 (by decide) (by decide) (by decide +kernel)
  have case618 := leaf ({19,17} : Finset ℕ) [1,2,4,8,16,17,19,32,34,38,64,68,76,128,136,152] 29 4 0x1000101000000000000101100000045000b0116 (by decide) (by decide) (by decide +kernel)
  have case619 := branch ({19,17} : Finset ℕ) 23 29 gap23 case617 case618
  have case620 := leaf ({23,17} : Finset ℕ) [1,2,4,8,16,17,23,32,34,46] 29 4 0x400500830116 (by decide) (by decide) (by decide +kernel)
  have case621 := leaf ({17} : Finset ℕ) [1,2,4,8,16,17,32,34] 29 5 0x500030116 (by decide) (by decide) (by decide +kernel)
  have case622 := branch ({17} : Finset ℕ) 23 29 gap23 case620 case621
  have case623 := branch ({17} : Finset ℕ) 19 23 gap19 case619 case622
  have case624 := leaf ({23,19} : Finset ℕ) [1,2,4,8,16,19,23,32,38,46] 29 4 0x404100890116 (by decide) (by decide) (by decide +kernel)
  have case625 := leaf ({19} : Finset ℕ) [1,2,4,8,16,19,32,38,64,76,128,152] 29 5 0x100000100000000000010010000004100090116 (by decide) (by decide) (by decide +kernel)
  have case626 := branch ({19} : Finset ℕ) 23 29 gap23 case624 case625
  have case627 := leaf ({23} : Finset ℕ) [1,2,4,8,16,23,32,46] 29 5 0x400100810116 (by decide) (by decide) (by decide +kernel)
  have case628 := leaf (∅ : Finset ℕ) [1,2,4,8,16,32,64,128] 29 6 0x100000000000000010000000100010116 (by decide) (by decide) (by decide +kernel)
  have case629 := branch (∅ : Finset ℕ) 23 29 gap23 case627 case628
  have case630 := branch (∅ : Finset ℕ) 19 23 gap19 case626 case629
  have case631 := branch (∅ : Finset ℕ) 17 19 gap17 case623 case630
  have case632 := branch (∅ : Finset ℕ) 13 17 gap13 case616 case631
  have case633 := branch (∅ : Finset ℕ) 11 13 gap11 case601 case632
  have case634 := branch (∅ : Finset ℕ) 7 11 gap7 case572 case633
  have gap5 : ∀ z : Fin 7, z.val.Prime → 5 ≤ z.val → z.val = 5 := by decide +kernel
  have case636 := branch (∅ : Finset ℕ) 5 7 gap5 case545 case634
  exact case636
end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset

/- The ordered-prime search is valid for arbitrarily large repeated primes. A gap in
the list of small primes is certified at each split. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem bound_from_table {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n) :
  let W : ℕ → ℕ × ℕ := fun (q : ℕ) => if q=7 then (64,51) else if q=13 then (56,51) else if q=19 then (320,291) else if q=31 then (256,243) else if q=37 then (304,291) else if q=43 then (176,171) else if q=61 then (248,243) else if q=67 then (272,267) else if q=73 then (296,291) else if q=103 then (416,411) else if q=109 then (88,87) else if q=127 then (512,507) else (q+1,q-1)
  let trial : ℕ → List ℕ := (fun (q : ℕ) => [((0x78e2c2bd00443856a009800a1c00d3a140000f4c28bdb940051a4c0250a003975e14011761c280002c0050e000000a006871614b8000d429f7a000054a1c0470a44e800e145801a5c287c200985562c3800a34f80001403b160029d0e4c685010c0070a01a80001438d0164280221f28501257ab0a2c0000014007004429316343850000be70a1c00b3e146800e7428000a4585000000d0a5c3918614025001c2801b3de850e00e800a000072e1400b26002f10001485001c5800b1c0000e14f936a2c2875e0088500003800a000001a14980000028b0e000053a340070a94580001438022002809e1c00500029af0ad400d16170873e002808e003851a012800a1c89300145d90e342ab0000e857a2e1910a00380d615780161c2800001a850ea400b0a4cb8700140001a002cf0045585921c06d0a2c0470e14000000028716bc68500f43930a7c00b001400d2e002800e00585b2ac9870a75d80221438000942973e1c005164c0290a44000001468701242eb0000385279458d0a1c01fa6152800e2c2801a00005005c01d0aec380001402fce1c28b22009850e006800a0058700140003a4428d002c005001c03d0aa64970e14880013c287260178500343c30a0001100145d300002930e000053e2f2870a0148d0014380165c280001c0051a4400b0abc000001400700342e72e003858f8403b0a1c6a900161800e0029116012850000fb50a0038b3a140131a1c28056005850e00b800a340075214980007c2a50074685161dde50a5c8800e1400b92002876b0c00500003910a00ed9261404f4a2c2800e3708522000070a01e930014397000028b001c00500ed58d0a00580001548700002801a2c38500023800a1cf8016140110e00280005c00500006800aac3bd22145a9001c28db27c0050e2da930a440071a1400016002e10000005a61c88b0a000000e14043531c28700024855e4c3800a2cb8d7a1401d00002b50e000051a000070a0000b00143ab0034280001c5853a000000b646af00148872e00280009438516000530a1c0116a1400b0e00297004dd85007c5800a343800014000001c28026006850e440000a000079e1400d3e0028b00ac885001c0000b0c59d0e15ea50000287002c00500bc39f0a029801614680224c2800e0000556000070a000174a1438026002801a1c005002c0000a748cf5e14b87160028076a4385000068b0a1e38000149800e5c28d012400522000590a2c3b51a14000001c2af16454850e3529d0a0158726140007a002bb0000585001c0000a0278d0e140113a00287011c00516003800a00980221648b00342800e00f8500745870a446800014380a62c2804a1c00552008800a021802e14e871ad428b000038500000130a1c5808e140170e94280222c6853ea49c90a00380161400d001c2ab5e000050e4c0000a01a873a1459f010c2d30034005261d4800a000110e14680160028700755852e0038b0a00025001400076002bd0e0098500440070a2ce800014380007c280161c88586ac6800a00b8b0015787000028d260038500000000a1c0001a163bb0e002937a00005163404f0a00380001400b2e1c29f00bc0050e005800aa48870014000002c29700012851a1c0110ad4fab0e15d80263428700f4b85231c3800a00580001401300002a50e2c005005e4870a00000161439d1a00280001da8500000000a340293e145874a0028000003853a2c0000a1c017221400d0eac2800000005000000b0a443935214bb5001c2c900357850f0c8800a2c9877614680005c2801600e85001c00d0a4d28b0e1400000002871a00585007c3c70abc01d001400000442800e0000516006870a0003b861438b3e0028d3a1c0057a005800a000111a140075e2c28000d43854a3559f0a1c00000140290e0028b000000526440000a0038d2e14000001c2c3002c8850ef40000aac0071615a9752342910000985001c01d0a7c6800e145802200287004c005002c3800aed780561400016a42800e5c0050001e870a3488000143a50000293001c6852e740110a2c01f001400700bc280160038522000170a1c00b4a14e800e4c2806a34585000003d0a003800014680261c2a900000050e0000d0a94007001400b00002801a00005001c5bb0a000000e149802e2c28752ac0053e003800a4402f0014000000028b0e7400500008870a005801a1439f0000280001cb855635a800a00e93161400700002802200385005cf800a1c98d00145800e4429d4a014851a2c02b0a4c3800014880161c2b500000050ebc00b0a00687001400000942800000005001c0130a2d5800e14b801a74287160000500443800a3400b5e15280005c29f0e00585524ce870a00000001438d00002912e1c00516000000a00fa5001400722002af003438500a45800a1c00000146800e2c280007c9853a00b8d0a003800014000001c28b1a4c0050e014910a5c5873e1400000002ab262c005221c6800a000000e1400000002870044e8500003a90a000001a1459700002800e01285002c0070a0001d0014391164c280001c005000000b0a0000d221400726002a53a5c3851a7c0000a1c00000140130e3428016000052e008800a7438b00149803e1c28000005850e000170a0000700140001a002802200005161c01f0a34b800e1400b00442870000685000039d0a00013001488d002c2800e0000500000070a0099100143802e0028b001c00500000000a4c58000146870000297002c385004400d0a1c00016140000e002801a0088500000130a003800014580001c29100000050e2c6800a000070014000160028d0000005001c00b0a000000e14000000028700000050000000 : ℕ) >>> (7*(q/6)))%128])
  let ok (K : Finset ℕ) (D : List ℕ) (u h M : ℕ) : Prop :=
    let A := (2*(∏ z ∈ K,z))^16
    let f := fun (m : ℕ) =>
      let q := 2*m-1
      if 2 ≤ q ∧ q%3=1 ∧ q ∉ K ∧
        (trial q).all (fun d => d ≤ 1 || q == d || q % d != 0) then W q else (1,1)
    (D.zipWith (fun a b => decide (a < b)) D.tail).all id = true ∧
    (D.map (fun m => 2^m)).foldr (· ||| ·) 0 = M ∧
    D.all (fun m => m%2 != 0 || M.testBit (m/2)) = true ∧
    D.all (fun m => A % m == 0) = true ∧
    1001/1000 * (∏ z ∈ K,(1+1/(z:ℚ)^2)) * (1+1/(u:ℚ)^2)^h *
      (((D.map (fun m => (f m).1)).prod:ℕ):ℚ) / ((D.map (fun m => (f m).2)).prod:ℕ) <
      2*(1-(2/3:ℚ)*(2*(∏ z ∈ K,((z:ℚ)/(z-1)))*((u:ℚ)/(u-1))^h-
        (((D.map (fun m => A / m)).sum:ℕ):ℚ)/A))
  (∀ P : Finset ℕ → ℕ → Prop,
    (∀ K D u h M, 2 ≤ u → K.card + h = 6 → ok K D u h M → P K u) →
    (∀ (K : Finset ℕ) (u v : ℕ), (∀ z : Fin v, z.val.Prime → u ≤ z.val → z.val = u) →
      P (insert u K) v → P K v → P K u) → P ∅ 5) → 7 ≤ S.card := by
  intro W trial ok table
  let w : ℕ → ℚ := fun (p : ℕ) => if p=7 then (64/51 : ℚ) else
    if p=13 then (56/51 : ℚ) else
    if p=19 then (320/291 : ℚ) else
    if p=31 then (256/243 : ℚ) else
    if p=37 then (304/291 : ℚ) else
    if p=43 then (176/171 : ℚ) else
    if p=61 then (248/243 : ℚ) else
    if p=67 then (272/267 : ℚ) else
    if p=73 then (296/291 : ℚ) else
    if p=103 then (416/411 : ℚ) else
    if p=109 then (88/87 : ℚ) else
    if p=127 then (512/507 : ℚ) else
    ((p:ℚ)+1)/(p-1)
  have caps := path_weights.1
  have step := path_weights.2
  have ratio (q : ℕ) (qt : 2 ≤ q) : 0 < (W q).2 ∧ (W q).2 ≤ (W q).1 ∧
      (q.Prime → q%3=1 → w q = ((W q).1:ℚ)/(W q).2) := by
    by_cases sm : q < 128
    · exact (by decide +kernel : ∀ j : Fin 128, 2 ≤ j.val →
        0 < (W j.val).2 ∧ (W j.val).2 ≤ (W j.val).1 ∧ (j.val.Prime → j.val%3=1 →
          w j.val = ((W j.val).1:ℚ)/(W j.val).2)) ⟨q,sm⟩ qt
    · have big : ∀ k < 128, q ≠ k := fun k hk => by omega
      simp only [W,w,if_neg (big 7 (by decide)),if_neg (big 13 (by decide)),if_neg (big 19 (by decide)),
        if_neg (big 31 (by decide)),if_neg (big 37 (by decide)),if_neg (big 43 (by decide)),
        if_neg (big 61 (by decide)),if_neg (big 67 (by decide)),if_neg (big 73 (by decide)),
        if_neg (big 103 (by decide)),if_neg (big 109 (by decide)),if_neg (big 127 (by decide))]
      refine ⟨by omega,by omega,fun _ _ => ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      rfl
  have sp (z : ℕ) (hz : z ∈ S) := ((hS z).mp hz).1
  have s2 : 2 ∉ S := fun hz => ((hS 2).mp hz).2.1 rfl
  obtain ⟨U,uq,env⟩ := half_leaves h hS h3 w caps step
  by_contra! short
  have short' : S.card ≤ 6 := by omega
  let P (K : Finset ℕ) (u : ℕ) : Prop := K ⊆ S → (∀ z ∈ S \ K, u ≤ z) → False
  have none := table P (fun K D u t M hu size checked sub large => by
    obtain ⟨order,mask,half,dvd,num⟩ := checked
    have data := list_certificate w W ratio trial K D u t (fun z hz => sp z (sub hz))
      (ordered_list D order) (checked_halves M mask half) dvd num
    apply reject_pattern w sp s2 caps uq env K D.toFinset u t hu sub _ large data.1 data.2
    rw [Finset.card_sdiff_of_subset sub]
    omega) (fun K u v gap yes no sub large => by
      have next (z : ℕ) (hz : z ∈ S \ K) (ne : z ≠ u) : v ≤ z := by
        by_contra! lt
        exact ne (gap ⟨z,lt⟩ (sp z (mem_sdiff.mp hz).1) (large z hz))
      by_cases zs : u ∈ S
      · apply yes (insert_subset zs sub)
        intro z hz
        have mem := mem_sdiff.mp hz
        have zK : z ∉ K := fun hK => mem.2 (mem_insert_of_mem hK)
        exact next z (mem_sdiff.mpr ⟨mem.1,zK⟩) (fun eq => mem.2 (eq ▸ mem_insert_self _ _))
      · exact no sub (fun z hz => next z hz (fun eq => zs (eq ▸ (mem_sdiff.mp hz).1))))
  apply none (empty_subset S)
  intro z hz
  have zS := (mem_sdiff.mp hz).1
  have lt := (sp z zS).two_le
  have zn2 := ((hS z).mp zS).2.1
  have zn3 : z ≠ 3 := fun eq => h3 (eq ▸ ((dvd_pow_self z (by decide : (2:ℕ) ≠ 0)).trans ((hS z).mp zS).2.2))
  have zn4 : z ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ sp z zS)
  omega

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect prod_eq_two_mul)

theorem odd_power_factor {q : ℕ} (hq : Odd q) (k : ℕ) :
    ∃ d : ℕ, Odd d ∧ 1+q^(2*k+1)=(1+q)*d := by
  obtain ⟨r,rfl⟩ := hq
  induction k with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨d,⟨v,hv⟩,eq⟩ := ih
    let x := (2*r+1)^(2*k+1)
    refine ⟨d+2*(r*x),⟨v+r*x,by omega⟩,?_⟩
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add]
    change 1+x*(2*r+1)^2=(1+(2*r+1))*(d+2*(r*x))
    calc
      _ = (1+x)+(1+(2*r+1))*(2*(r*x)) := by ring
      _ = _ := by rw [show 1+x=(1+(2*r+1))*d from eq]; ring

theorem one_two {t : ℕ} (ht : t%4=2) : t.factorization 2=1 := by
  have ne : t ≠ 0 := by omega
  have h1 := Nat.prime_two.factorization_pos_of_dvd ne (by omega : 2 ∣ t)
  have h2 : ¬2 ≤ t.factorization 2 := fun h => (by omega : ¬4 ∣ t) ((Nat.prime_two.pow_dvd_iff_le_factorization ne).mpr h)
  omega

theorem component_two {q e : ℕ} (hq : Odd q) :
    (1+q^e).factorization 2 =
      1 + (if e%2=1 ∧ q%4=3 then (q+1).factorization 2-1 else 0) := by
  have odd := Nat.odd_iff.mp hq
  by_cases eo : e%2=1
  · obtain ⟨k,hk⟩ := Nat.odd_iff.mpr eo
    obtain ⟨d,od,eq⟩ := odd_power_factor hq k
    have val : (1+q^e).factorization 2 = (q+1).factorization 2 := by
      rw [hk,eq,Nat.factorization_mul (by omega) od.pos.ne',Finsupp.coe_add,Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp od; omega : ¬2 ∣ d),add_zero,add_comm 1 q]
    rw [val]
    by_cases q3 : q%4=3
    · rw [if_pos ⟨eo,q3⟩]
      have pos : 1 ≤ (q+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (by omega : 2 ∣ q+1)
      omega
    · rw [if_neg (fun h => q3 h.2),one_two (by omega)]
  · obtain ⟨k,hk⟩ := Nat.even_iff.mpr (by omega : e%2=0)
    have sq : q^2 ≡ 1 [MOD 4] := by
      have h : q%4=1 ∨ q%4=3 := by omega
      change q^2%4=1%4
      rw [Nat.pow_mod]
      rcases h with h|h <;> rw [h] <;> decide
    have pow := sq.pow k
    rw [← pow_mul,one_pow,two_mul] at pow
    change q^(k+k)%4=1%4 at pow
    rw [if_neg (fun h => eo h.1),add_zero]
    apply one_two
    rw [hk]
    omega

/-- Each odd prime contributes one two. Only odd exponents at primes congruent
to three modulo four can contribute additional twos. -/
theorem binary_ledger {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n + 1 = (n.primeFactors.erase 2).card +
      ∑ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q%2=1 ∧ q%4=3),
        ((q+1).factorization 2-1) := by
  have d2 := two_dvd_of_isUnitaryPerfect h
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,h.2.ne'⟩
  have ep := Nat.prime_two.factorization_pos_of_dvd h.2.ne' d2
  have se : 2 ∣ 2^(n.factorization 2) := dvd_pow_self _ ep.ne'
  have zero := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 1+2^n.factorization 2)
  have val := congrArg (fun t : ℕ => t.factorization 2) (prod_eq_two_mul h)
  change (∏ q ∈ n.primeFactors,(1+q^n.factorization q)).factorization 2=(2*n).factorization 2 at val
  rw [Nat.factorization_prod (fun q _ => by positivity),Finsupp.finsetSum_apply,
    ← add_sum_erase _ _ h2,zero,zero_add,Nat.factorization_mul (by decide) h.2.ne',
    Finsupp.coe_add,Pi.add_apply,Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_def n Nat.prime_two] at val
  rw [add_comm,← val]
  calc
    _ = ∑ q ∈ n.primeFactors.erase 2,
      (1 + (if n.factorization q%2=1 ∧ q%4=3 then (q+1).factorization 2-1 else 0)) := by
        apply sum_congr rfl
        intro q hq
        exact component_two ((Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).odd_of_ne_two (mem_erase.mp hq).1)
    _ = _ := by rw [sum_add_distrib,sum_filter]; simp

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound)

/-- Lower bound obtained from the first seven available odd primes and the
merged lower bound on the binary exponent. -/
theorem size_from_seven {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n) (seven : 7 ≤ S.card) :
    2^125 * 37182145^2 ≤ n := by
  let A : Finset ℕ := {5,7,11,13,17,19,23}
  let I := A ∩ S
  have ia : I ⊆ A := inter_subset_left
  have is : I ⊆ S := inter_subset_right
  have al (p : ℕ) (hp : p ∈ A) : p ≤ 23 := by simp [A] at hp; omega
  have sl (p : ℕ) (hp : p ∈ S \ I) : 23 ≤ p := by
    obtain ⟨m,ni⟩ := mem_sdiff.mp hp
    have pr := ((hS p).mp m).1
    have ne := ((hS p).mp m).2.1
    have nt : p ≠ 3 := fun eq => h3 (eq ▸ ((dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans ((hS p).mp m).2.2))
    by_contra! lt
    apply ni (mem_inter.mpr ⟨?_,m⟩)
    exact (by decide +kernel : ∀ z : Fin 23, z.val.Prime → z.val ≠ 2 → z.val ≠ 3 → z.val ∈ A) ⟨p,lt⟩ pr ne nt
  have a7 : A.card=7 := by decide
  have num : (A \ I).card ≤ (S \ I).card := by rw [card_sdiff_of_subset ia,card_sdiff_of_subset is,a7]; omega
  have low : (∏ p ∈ A \ I,p) ≤ 23^(A \ I).card := by
    simpa using prod_le_prod (s := A \ I) (f:=fun p : ℕ => p) (g:=fun _ => 23)
      (fun _ _ => Nat.zero_le _) (fun p hp => al p (mem_sdiff.mp hp).1)
  have high : 23^(S \ I).card ≤ ∏ p ∈ S \ I,p := by
    simpa using prod_le_prod (s := S \ I) (f:=fun _ : ℕ => 23) (g:=fun p => p)
      (fun _ _ => Nat.zero_le _) sl
  have prod : 37182145 ≤ ∏ p ∈ S,p := by
    calc
      37182145 = ∏ p ∈ A,p := by decide +kernel
      _ = (∏ p ∈ A \ I,p)*(∏ p ∈ I,p) := (prod_sdiff (f:=id) ia).symm
      _ ≤ (∏ p ∈ S \ I,p)*(∏ p ∈ I,p) :=
        Nat.mul_le_mul_right _ (low.trans ((Nat.pow_le_pow_right (by decide : 0 < 23) num).trans high))
      _ = _ := prod_sdiff (f:=id) is
  have sub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨pr,ne,dv⟩ := (hS p).mp hp
    exact mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans dv,h.2.ne'⟩⟩
  have oddpart : 37182145^2 ≤ ∏ p ∈ n.primeFactors.erase 2, p^n.factorization p := by
    calc
      _ ≤ (∏ p ∈ S,p)^2 := Nat.pow_le_pow_left prod _
      _ = ∏ p ∈ S,p^2 := (prod_pow _ _ _).symm
      _ ≤ ∏ p ∈ S,p^n.factorization p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        obtain ⟨pr,_,dv⟩ := (hS p).mp hp
        exact Nat.pow_le_pow_right pr.pos ((pr.pow_dvd_iff_le_factorization h.2.ne').mp dv)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _) fun p hp _ =>
        Nat.succ_le_of_lt (pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos _)
  have a := lower_bound h hS h3
  rw [← Nat.factorization_def n Nat.prime_two] at a
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  calc
    _ ≤ 2^n.factorization 2 * (∏ p ∈ n.primeFactors.erase 2,p^n.factorization p) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) a) oddpart
    _ = ∏ p ∈ n.primeFactors,p^n.factorization p :=
      Finset.mul_prod_erase n.primeFactors (fun p => p^n.factorization p) h2
    _ = n := prod_primeFactors_pow_self h.2.ne'

end ThreeFreeSupport

namespace ThreeFreeSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

/-- A unitary perfect number coprime to three has at least seven distinct odd
primes occurring to exponent at least two. -/
theorem seven_support {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n) : 7 ≤ S.card :=
  bound_from_table h hS h3 support_table

theorem square_support_spec {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (p : ℕ) :
    p ∈ (n.primeFactors.erase 2).filter (fun q => q^2 ∣ n) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
  simp only [mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨ne,mem⟩,sq⟩
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne,sq⟩
  · rintro ⟨pr,ne,sq⟩
    exact ⟨⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans sq,h.2.ne'⟩⟩,sq⟩

theorem seven_prime_squares {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    7 ≤ ((n.primeFactors.erase 2).filter (fun p => p^2 ∣ n)).card :=
  seven_support h (square_support_spec h) h3

theorem size_of_three_free {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) :
    2^125 * 37182145^2 ≤ n :=
  size_from_seven h (square_support_spec h) h3 (seven_prime_squares h h3)

theorem three_dvd_of_at_most_six {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (small : ((n.primeFactors.erase 2).filter (fun p => p^2 ∣ n)).card ≤ 6) : 3 ∣ n := by
  by_contra free
  have := seven_prime_squares h free
  omega

/-- For a number coprime to three, the entire excess two-adic contribution is
concentrated at primes congruent to seven modulo twelve. -/
theorem three_free_ledger {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h3 : ¬3 ∣ n) :
    padicValNat 2 n + 1 = (n.primeFactors.erase 2).card +
      ∑ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q%2=1 ∧ q%12=7),
        ((q+1).factorization 2-1) := by
  have parity := (branch_none h hS h3).2.2.2.1
  have eq : (n.primeFactors.erase 2).filter (fun q => n.factorization q%2=1 ∧ q%4=3) =
      (n.primeFactors.erase 2).filter (fun q => n.factorization q%2=1 ∧ q%12=7) := by
    ext q
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨ne,mem⟩,odd,r4⟩
      have n0 : q%3 ≠ 0 := fun v => h3 ((Nat.dvd_of_mod_eq_zero v).trans (Nat.dvd_of_mem_primeFactors mem))
      have n2 : q%3 ≠ 2 := fun v => by have := parity q mem v; omega
      exact ⟨⟨ne,mem⟩,odd,by omega⟩
    · rintro ⟨mem,odd,r12⟩
      exact ⟨mem,odd,by omega⟩
  simpa only [eq] using binary_ledger h
end ThreeFreeSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2
open Finset
open ThreeFreeSupport

/-- Bound the number of distinct odd prime divisors in the surviving supplier family. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 7 ≤ S.card → 2^125 * 37182145^2 ≤ n →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (n.primeFactors.erase 2).card ≤ A

/-- Bound the excess valuation carried by odd-exponent primes congruent to seven modulo twelve. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 7 ≤ S.card → 2^125 * 37182145^2 ≤ n →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∑ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q%2=1 ∧ q%12=7),
      ((q+1).factorization 2-1)) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A+B,?_⟩
  intro n h S hS _ hnon h3 hae hamin hsimple hparity hseed hcard hsource ha h17S h17 hsupplier
  have seven := seven_support h hS h3
  have size := size_of_three_free h h3
  have count := hA n h S hS seven size hnon h3 hae hamin hsimple hparity hseed hcard hsource ha h17S h17 hsupplier
  have excess := hB n h S hS seven size hnon h3 hae hamin hsimple hparity hseed hcard hsource ha h17S h17 hsupplier
  have eq := three_free_ledger h hS h3
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2
