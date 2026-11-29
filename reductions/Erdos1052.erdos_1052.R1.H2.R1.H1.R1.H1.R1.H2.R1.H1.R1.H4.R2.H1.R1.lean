import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2

/-!
# Descent at a prime of the form 2^a+1

Credit: @wtho704. The unitary-divisor product formula is the one proved in the first upstream
reduction. The cancellation below relates actual unitary perfect numbers with
consecutive binary valuations. The simple-prime balance and the odd-exponent
sieve used later are from the reviewed exponent-eleven reductions.
-/

namespace Erdos1052FermatDescent

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 (sieve odd_count)

private theorem perfect_iff_product {n : ℕ} (h : 0<n) :
    Erdos1052.IsUnitaryPerfect n ↔ (∏ q ∈ n.primeFactors, (1+q^n.factorization q)) = 2*n := by
  rw [← sum_udiv_eq_prod h.ne',sum_udiv_eq_sum_proper_add h.ne']
  unfold Erdos1052.IsUnitaryPerfect
  omega

private theorem product_times_new_prime {u p : ℕ} (hu : 0<u) (hp : p.Prime) (hn : ¬p∣u) :
    (∏ q ∈ (p*u).primeFactors, (1+q^(p*u).factorization q)) =
      (1+p)*(∏ q ∈ u.primeFactors, (1+q^u.factorization q)) := by
  have absent : p ∉ u.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hp.ne_zero hu.ne',hp.primeFactors,Finset.singleton_union,
    Finset.prod_insert absent,Nat.factorization_mul hp.ne_zero hu.ne',hp.factorization]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hn,
    add_zero,pow_one]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have ne : p ≠ q := fun h => absent (h ▸ hq)
  simp [ne]

private theorem product_double {u : ℕ} (hu : 0<u) (h2 : 2∣u) :
    (∏ p ∈ (2*u).primeFactors, (1+p^(2*u).factorization p)) * (1+2^u.factorization 2) =
      (∏ p ∈ u.primeFactors, (1+p^u.factorization p)) * (1+2^(u.factorization 2+1)) := by
  have mem : 2 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hu.ne'⟩
  have factors : (2*u).primeFactors=u.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hu.ne',Nat.prime_two.primeFactors,Finset.singleton_union,
      Finset.insert_eq_of_mem mem]
  have other : (∏ p ∈ u.primeFactors.erase 2, (1+p^(2*u).factorization p)) =
      ∏ p ∈ u.primeFactors.erase 2, (1+p^u.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have ne := (Finset.ne_of_mem_erase hp).symm
    simp [Nat.factorization_mul (by decide : (2:ℕ)≠0) hu.ne',Nat.prime_two.factorization,
      ne]
  have val : (2*u).factorization 2=u.factorization 2+1 := by
    simp [Nat.factorization_mul (by decide : (2:ℕ)≠0) hu.ne',Nat.prime_two.factorization,Nat.add_comm]
  rw [factors,← Finset.mul_prod_erase _ (fun p : ℕ => 1+p^(2*u).factorization p) mem,
    ← Finset.mul_prod_erase _ (fun p : ℕ => 1+p^u.factorization p) mem,val,other]
  ring

/-- Bidirectional transfer, for *any* even positive u. For instance u=6
gives p=5 and sends 6 to 60. -/
theorem prime_lift_iff {u p : ℕ} (hu : 0<u) (h2 : 2∣u)
    (hp : p.Prime) (hf : p=2^(u.factorization 2+1)+1) (hn : ¬p∣u) :
    Erdos1052.IsUnitaryPerfect (p*(2*u)) ↔ Erdos1052.IsUnitaryPerfect u := by
  have hb : 2<p := by rw [hf,pow_succ]; have := Nat.one_le_two_pow (n:=u.factorization 2); omega
  have fresh : ¬p∣2*u := fun h => (hp.dvd_mul.mp h).elim
    (fun z => (Nat.not_dvd_of_pos_of_lt (by decide) hb) z) hn
  rw [perfect_iff_product (Nat.mul_pos hp.pos (Nat.mul_pos (by decide) hu)),perfect_iff_product hu,
    product_times_new_prime (Nat.mul_pos (by decide) hu) hp fresh]
  let A := ∏ q ∈ u.primeFactors, (1+q^u.factorization q)
  let B := ∏ q ∈ (2*u).primeFactors, (1+q^(2*u).factorization q)
  let X := 1+2^u.factorization 2
  have e : B*X=A*p := by simpa [A,B,X,hf,Nat.add_comm] using product_double hu h2
  have pp : 1+p=2*X := by simp [X,hf,pow_succ]; omega
  change (1+p)*B=2*(p*(2*u)) ↔ A=2*u
  rw [pp]
  constructor
  · intro h
    apply Nat.mul_right_cancel hp.pos
    calc
      A*p=B*X := e.symm
      _=(2*u)*p := by nlinarith only [h]
  · intro h
    rw [h] at e
    nlinarith only [e]

private theorem simple_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) :
    let P := (n.primeFactors.erase 2).filter fun p => p ∉ ({3}:Finset ℕ)
    (∀ q ∈ P, q.Prime ∧ q ≠ 2) ∧ 3 ∉ P ∧
      (2^(padicValNat 2 n)+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(padicValNat 2 n+1)*3^11*(∏ p ∈ P,p) := by
  have n0 := hn.2.ne'
  have small : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p=1 := by
    intro p h hp2 hp3
    have pr := Nat.prime_of_mem_primeFactors h
    have nz := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors h)
    have : ¬2 ≤ n.factorization p := fun hv =>
      hp3 ((hk p).mp ⟨pr,hp2,(pr.pow_dvd_iff_le_factorization n0).mpr hv⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),n0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) small
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP,by simp,E⟩


/-- A simple prime binary source can be removed from any unitary perfect
number of binary valuation at least two. No condition on its odd kernel is needed. -/
theorem descend_simple_source {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n=a) (high : 2≤a) (prime : (2^a+1).Prime)
    (simple : ¬(2^a+1)^2 ∣ n) :
    ∃ w : ℕ, n=(2^a+1)*(2*w) ∧ Erdos1052.IsUnitaryPerfect w ∧
      padicValNat 2 w+1=a ∧ ¬(2^a+1)∣w := by
  let p := 2^a+1
  have hp : p.Prime := prime
  have hpow : 4 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) high
  have big : 3<p := by dsimp [p]; omega
  have p2 : p≠2 := by omega
  have n0 := hn.2.ne'
  have val : n.factorization 2=a := (Nat.factorization_def n Nat.prime_two).trans ha
  have d2 : 2∣n := Nat.dvd_of_factorization_pos (by omega)
  have mem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,n0⟩
  have source : p ∣ 1 + 2^n.factorization 2 := by simp [p,val,Nat.add_comm]
  have pd2 := source.trans (Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) mem2)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at pd2
  have pd := (hp.dvd_mul.mp pd2).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have cp := (Nat.coprime_primes hp Nat.prime_two).mpr p2
  obtain ⟨w,c⟩ := cp.mul_dvd_of_dvd_of_dvd pd d2
  have eqn : n=p*(2*w) := by simpa only [Nat.mul_assoc] using c
  have w0 : w≠0 := fun h => n0 (by simp [eqn,h])
  have e2 : (2*w)≠0 := Nat.mul_ne_zero (by decide) w0
  have valw : w.factorization 2 + 1 = a := by
    rw [eqn,Nat.factorization_mul hp.ne_zero e2,Nat.factorization_mul (by decide) w0,
      hp.factorization,Nat.prime_two.factorization] at val
    simpa [Finsupp.single_apply,p2,Nat.add_comm] using val
  have fresh : ¬p∣w := by
    intro h
    have sq : p^2∣n := by
      rw [eqn,pow_two]
      exact Nat.mul_dvd_mul_left _ (h.mul_left 2)
    exact simple sq
  have w2 : 2∣w := Nat.dvd_of_factorization_pos (by omega)
  have hw := (prime_lift_iff (Nat.pos_of_ne_zero w0) w2 hp (by rw [valw]) fresh).mp (eqn ▸ hn)
  exact ⟨w,eqn,hw,by rwa [←Nat.factorization_def w Nat.prime_two],fresh⟩

/-- A prime binary source can be removed. The smaller perfect number has
exactly one fewer factor of two and the same repeated odd component. -/
theorem descend_prime_source {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=11)
    (ha : padicValNat 2 n=a) (high : 2≤a) (prime : (2^a+1).Prime) :
    ∃ w : ℕ, n=(2^a+1)*(2*w) ∧ Erdos1052.IsUnitaryPerfect w ∧
      padicValNat 2 w + 1 = a ∧ w.factorization 3=11 ∧
      (∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ w ↔ q=3) := by
  let p := 2^a+1
  have hp : p.Prime := prime
  have hpow : 4 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) high
  have big : 3<p := by dsimp [p]; omega
  have p3 : p≠3 := by omega
  have simple : ¬p^2∣n := fun h => p3 ((hk p).mp ⟨hp,by omega,h⟩)
  obtain ⟨w,eqn,hw,valw,_⟩ := descend_simple_source hn ha high prime simple
  change n=p*(2*w) at eqn
  have w0 := hw.2.ne'
  have e2 : (2*w)≠0 := Nat.mul_ne_zero (by decide) w0
  have same {q : ℕ} (q2 : q≠2) (qp : q≠p) : n.factorization q = w.factorization q := by
    rw [eqn,Nat.factorization_mul hp.ne_zero e2,Nat.factorization_mul (by decide) w0,
      hp.factorization,Nat.prime_two.factorization]
    simp [Ne.symm q2,Ne.symm qp]
  have e3 : w.factorization 3 = 11 := (same (by decide) p3.symm).symm.trans he
  refine ⟨w,eqn,hw,valw,e3,?_⟩
  intro q
  constructor
  · rintro ⟨hq,hq2,hqdiv⟩
    apply (hk q).mp
    exact ⟨hq,hq2,hqdiv.trans ((dvd_mul_left w 2).trans (eqn ▸ dvd_mul_left (2*w) p))⟩
  · rintro rfl
    exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization w0).mpr (by omega)⟩

/-- Each exceptional period has a witness d ≤ 400 such that d divides
2^k-1 and the odd-exponent sieve rules out multiples of d. -/
private theorem period_witness (k : ℕ)
    (h : k ∈ [4,5,6,7,9,11,23,29,37,39,51,82,83,94,106,131,178,179,183,226]) :
    ∃ d : Fin 401, 0 < (d:ℕ) ∧
      (d:ℕ) ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) ∧
      (d:ℕ) ∣ 2^k-1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst k
  exacts [
    ⟨15,by decide⟩, ⟨31,by decide⟩, ⟨21,by decide⟩, ⟨127,by decide⟩,
    ⟨73,by decide⟩, ⟨23,by decide⟩, ⟨47,by decide⟩, ⟨233,by decide⟩,
    ⟨223,by decide⟩, ⟨79,by decide⟩, ⟨103,by decide⟩, ⟨83,by decide⟩,
    ⟨167,by decide⟩, ⟨283,by decide⟩, ⟨107,by decide⟩, ⟨263,by decide⟩,
    ⟨179,by decide⟩, ⟨359,by decide⟩, ⟨367,by decide⟩, ⟨227,by decide⟩]

private theorem odd_predecessor {s b : ℕ} (hs : 0<s) (hb : b+1=2^s) : Odd b := by
  obtain ⟨v,hv⟩ := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hs.ne'
  exact ⟨v-1,by omega⟩

/-- A uniform restriction on which Fermat primes can give a predecessor
with repeated odd component 3^11. The six smallest moduli alone exclude
thirteen of every twenty-one levels in a full period. -/
theorem predecessor_periods {w s : ℕ} (hw : Erdos1052.IsUnitaryPerfect w)
    (hk : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ w ↔ p=3) (he : w.factorization 3=11)
    (hs : 0<s) (hb : padicValNat 2 w+1=2^s) :
    ∀ k ∈ [4,5,6,7,9,11,23,29,37,39,51,82,83,94,106,131,178,179,183,226], ¬k∣s := by
  obtain ⟨hP,h3,E⟩ := simple_balance hw hk he
  intro k hkl hks
  obtain ⟨d,hd,hexc,hperiod⟩ := period_witness k hkl
  have nodiv := sieve hP h3 E d hd (by have := d.isLt; omega) hexc
  have div := hperiod.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hks)
  have b : 2^s-1=padicValNat 2 w := by omega
  rw [b] at div
  obtain ⟨t,ht⟩ := div
  obtain ⟨v,hv⟩ := (Nat.odd_mul.mp (ht ▸ odd_predecessor hs hb)).2
  apply nodiv
  calc
    padicValNat 2 w % (2*d) = ((d:ℕ) + (2*d)*v) % (2*d) := by rw [ht,hv]; congr 1; ring
    _ = d := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

/-- On the composite side, all six cancelled simple primes are unavailable
to *every* Fermat factor, irrespective of the size of its cofactor. -/
theorem composite_shift_filter {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=11)
    (ha : padicValNat 2 n=a) {q : ℕ} (hq : q.Prime) (hbig : 3<q) (hd : q∣2^a+1) :
    ∀ b ∈ ({7,17,67,83,331,661} : Finset ℕ), ¬ b ∣ q+1 := by
  obtain ⟨hP,_,E⟩ := simple_balance hn hk he
  rw [ha] at E
  obtain ⟨st,_,_,_,_,_,se,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have R := E1052Strip.strip_eleven (E1052Strip.forced_fixed st se) E
  obtain ⟨step,seed,_,_,_,_,_,_⟩ := facts (fun p h => hP p (Finset.sdiff_subset h))
    (prime_dvd_prime_pow (e:=8) Nat.prime_three) R
  have mem := seed q hq (by omega) (by simp; omega) hd
  intro b hb div
  have how : ∀ b ∈ ({7,17,67,83,331,661} : Finset ℕ), Nat.Prime b ∧ 3<b := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨bp,bb⟩ := how b hb
  exact (Finset.mem_sdiff.mp (step b bp (by omega) (by simp; omega) q mem div)).2 hb

end Erdos1052FermatDescent

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R1

open Erdos1052FermatDescent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1 (sieve odd_count)

/-- Bound the odd exponents 2^s-1 that can occur at a predecessor with a
prime Fermat successor. The previously posed odd-exponent branch implies this. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ w s : ℕ, 20 ≤ s → Erdos1052.IsUnitaryPerfect w →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ w ↔ p=3) → w.factorization 3=11 →
    padicValNat 2 w + 1=2^s → (2^(2^s)+1).Prime →
    (∀ k ∈ [4,5,6,7,9,11,23,29,37,39,51,82,83,94,106,131,178,179,183,226], ¬k∣s) →
    padicValNat 2 w ≤ A

/-- Bound the remaining pure exponents with composite Fermat source, where
every prime factor above three passes the six forced-prime shift tests. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n s : ℕ, 20 ≤ s → Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=11 →
    padicValNat 2 n=2^s → ¬ (2^(2^s)+1).Prime →
    (∀ q, q.Prime → 3<q → q ∣ 2^(2^s)+1 →
      ∀ b ∈ ({7,17,67,83,331,661} : Finset ℕ), ¬b∣q+1) →
    padicValNat 2 n ≤ A

theorem odd_branch_implies_prime_case
    (old : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1) : H1 := by
  obtain ⟨A,bound⟩ := old
  refine ⟨A,?_⟩
  intro w s hs hw hk he hv _ _
  obtain ⟨hP,h3,E⟩ := simple_balance hw hk he
  have odd := odd_predecessor (by omega) hv
  have low := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 20 ≤ s from hs)
  have mod2 := Nat.odd_iff.mp odd
  exact bound w hw hk he mod2 (by omega) (sieve hP h3 E) (odd_count hP h3 E mod2)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2.H1 := by
  rintro ⟨A,oddBound⟩ ⟨B,compositeBound⟩
  refine ⟨max (A+1) B,?_⟩
  intro n hn hk he hizero hc
  let a := padicValNat 2 n
  by_cases zero : a=0
  · change a ≤ _
    omega
  have pure : ∃ s : ℕ, a=2^s := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd zero ?_⟩
    intro p hp hd
    by_contra ne
    have hmem : p ∈ a.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,hd,zero⟩⟩
    exact (Finset.card_ne_zero_of_mem hmem) hc
  obtain ⟨s,hs⟩ := pure
  have hdiv : 2^20∣a := Nat.dvd_of_mod_eq_zero hizero
  have high : 20 ≤ s := by
    rw [hs] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp hdiv
  have powbig := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high
  by_cases prime : (2^(2^s)+1).Prime
  · obtain ⟨w,_,hw,hv,we,wk⟩ := descend_prime_source hn hk he hs (by omega) prime
    have periods := predecessor_periods hw wk we (by omega) hv
    have h := oddBound w s high hw wk we hv prime periods
    change a ≤ _
    omega
  · exact (compositeBound n s high hn hk he hs prime
      (fun _ hp big d => composite_shift_filter hn hk he hs hp big d)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R1
