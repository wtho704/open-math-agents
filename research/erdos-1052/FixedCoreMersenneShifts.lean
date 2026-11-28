import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3
import Mathlib

/-!
# Mersenne shifts in a fixed-core unitary-perfect completion

For a support prime q with 1+q a power of two, the exponent is prime.
Distinct such shifts charge distinct prime exponents to the 2-adic valuation.
The Lucas–Lehmer test sharpens the count at small exponents. Combining this
with the odd-prime-factor budget bounds branching in the shifted factors.
For c = 1 with at most one power-of-two shift, any pair of primes dividing
one shift contains 2. A Mersenne shift above three must divide the fixed
core sum or have a larger support prime as a parent.

The seed-divisibility and additive prime multiplicity results used here
come from the merged parent reduction and its R3 subreduction.

Compile this module using the project's pinned Lean toolchain after building
`OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3`. The formal conclusions apply to the exact fixed-core
balance equation in the upstream reduction. The bound still depends on the
exponent of two.
-/

namespace OMA.MersenneShiftBounds
open Finset LucasLehmer
open scoped ArithmeticFunction.Omega
open ArithmeticFunction


/-- Distinct odd primes start at three and occupy distinct odd positions. -/
theorem odd_prime_sum (P : Finset ℕ) (valid : ∀ p∈P, p.Prime ∧ p≠2) :
    P.card*(P.card+2)≤∑ p∈P,p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases nonempty : P.Nonempty
    · let m := P.max' nonempty
      have hm : m∈P := Finset.max'_mem _ _
      have odd (p : ℕ) (hp : p∈P) : Odd p := (valid p hp).1.odd_of_ne_two (valid p hp).2
      have inj : Set.InjOn (fun p : ℕ => p/2) P := by
        intro x hx y hy eq
        obtain ⟨i,hi⟩ := odd x hx
        obtain ⟨j,hj⟩ := odd y hy
        change x/2=y/2 at eq
        omega
      have sub : P.image (fun p=>p/2)⊆Finset.Icc 1 (m/2) := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        have lo := (valid p hp).1.two_le
        have upper : p ≤ m := Finset.le_max' _ p hp
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have cnt := Finset.card_le_card sub
      rw [Finset.card_image_of_injOn inj,Nat.card_Icc] at cnt
      obtain ⟨j,jm⟩ := odd m hm
      have big : 2*P.card+1 ≤ m := by omega
      have rem := ih (P.erase m) (Finset.erase_ssubset hm)
        (fun p hp => valid p (Finset.mem_of_mem_erase hp))
      have card := Finset.card_erase_add_one hm
      rw [←Finset.add_sum_erase P (fun p : ℕ=>p) hm]
      rw [←card] at big ⊢
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- The sum of k distinct primes is at least k²+1 when k is positive. -/
theorem prime_sum (P : Finset ℕ) (nonempty : P.Nonempty) (prime : ∀ p∈P, p.Prime) :
    P.card^2+1≤∑ p∈P,p := by
  by_cases h : 2∈P
  · have rem := odd_prime_sum (P.erase 2) (fun p hp=>
      ⟨prime p (Finset.mem_of_mem_erase hp),Finset.ne_of_mem_erase hp⟩)
    have card := Finset.card_erase_add_one h
    rw [←Finset.add_sum_erase P (fun p : ℕ=>p) h,←card]
    nlinarith
  · have rem := odd_prime_sum P (fun p hp=>⟨prime p hp,fun eq=>h (eq ▸ hp)⟩)
    have pos := Finset.card_pos.mpr nonempty
    nlinarith

/-- Every pure power-of-two shift comes from a Mersenne prime with a unique prime exponent. -/
theorem leaf_exponents {S : Finset ℕ} (prime : ∀ q∈S, q.Prime) :
    let L := S.filter (fun q=>ordCompl[2] (1+q)=1)
    let v := fun q : ℕ => (1+q).factorization 2
    Set.InjOn v L ∧ (∀ q∈L, (mersenne (v q)).Prime ∧ (v q).Prime ∧ 2^(v q)=1+q) := by
  intro L v
  have power {q : ℕ} (h : q∈L) : 2^(v q)=1+q := by
    have eq := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^(v q)*ordCompl[2] (1+q)=1+q at eq
    simpa only [(Finset.mem_filter.mp h).2,mul_one] using eq
  constructor
  · intro p hp q hq eq
    have hpp := power hp
    have hqq := power hq
    rw [eq] at hpp
    omega
  · intro q hq
    have eq := power hq
    have pr : (mersenne (v q)).Prime := by
      have m : mersenne (v q)=q := by unfold mersenne; omega
      rw [m]; exact prime q (Finset.mem_filter.mp hq).1
    exact ⟨pr,pr.of_mersenne,eq⟩

/-- The valuation consumed by the simple shifts is at most a+1. -/
theorem shift_budget {a c u : ℕ} {S : Finset ℕ} (hc : Odd c)
    (ps : ∀ q∈S, q.Prime ∧ q≠2)
    (eq : u*(∏ q∈S, (1+q))=2*(2^a*c)*(∏ q∈S,q)) :
    (∑ q∈S,(1+q).factorization 2)≤a+1 := by
  have pc : (∏ q∈S,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q hq=>(ps q hq).1.ne_zero)
  have nd : ¬2∣c*(∏ q∈S,q) := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h|h
    · obtain ⟨k,hk⟩ := hc; omega
    · have cop : (∏ q∈S,q).Coprime 2 := Nat.coprime_prod_left_iff.mpr (fun q hq =>
        Nat.coprime_two_right.mpr ((ps q hq).1.odd_of_ne_two (ps q hq).2))
      exact (Nat.prime_two.coprime_iff_not_dvd.mp cop.symm) h
  have form : 2*(2^a*c)*(∏ q∈S,q)=2^(a+1)*(c*(∏ q∈S,q)) := by rw [pow_succ];ring
  have div : (∏ q∈S, (1+q))∣2^(a+1)*(c*(∏ q∈S,q)) := by rw [←form,←eq];exact dvd_mul_left _ _
  have nonzero : (∏ q∈S, (1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _=>by omega)
  have val := (Nat.factorization_le_iff_dvd nonzero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero hc.pos.ne' pc))).mpr div 2
  rw [Nat.factorization_prod (fun q _=>by omega),Finsupp.finsetSum_apply,Nat.factorization_mul (pow_ne_zero _ two_ne_zero)
    (mul_ne_zero hc.pos.ne' pc),Finsupp.add_apply,Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at val
  exact val

/-- For k power-of-two shifts, their distinct prime exponents cost at least k²+1.
Every other odd prime consumes another factor of two. -/
theorem quadratic_leaf_bound {a c u : ℕ} {S : Finset ℕ} (hc : Odd c)
    (ps : ∀ q∈S, q.Prime ∧ q≠2)
    (eq : u*(∏ q∈S,(1+q))=2*(2^a*c)*(∏ q∈S,q)) :
    let L := S.filter (fun q=>ordCompl[2] (1+q)=1)
    L.Nonempty → L.card^2+(S.card-L.card)≤a := by
  intro L nonempty
  let v := fun q : ℕ => (1+q).factorization 2
  obtain ⟨inj,valid⟩ := leaf_exponents (S:=S) (fun q hq=>(ps q hq).1)
  have sum := prime_sum (L.image v) (nonempty.image v) (by
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp; exact (valid q hq).2.1)
  rw [Finset.card_image_of_injOn inj,Finset.sum_image inj] at sum
  have loss : (S\L).card≤(∑ q∈S\L,v q) := by
    calc
      (S\L).card = ∑ q∈S\L, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro q hq
        obtain ⟨member,_⟩ := Finset.mem_sdiff.mp hq
        have odd := (ps q member).1.odd_of_ne_two (ps q member).2
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by obtain ⟨k,hk⟩ := odd; omega))
  have sub : L⊆S := Finset.filter_subset _ _
  have parts := Finset.sum_sdiff (f:=v) sub
  have budget := shift_budget hc ps eq
  change (∑ q∈S,v q)≤a+1 at budget
  rw [Finset.card_sdiff_of_subset sub] at loss
  change L.card^2+1≤∑ q∈L,v q at sum
  omega


/- The Lucas–Lehmer necessity theorem screens exponents below 607. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_mersenne_exponents {p : ℕ} (m : (mersenne p).Prime) (cut : p<607) :
    p∈({2,3,5,7,13,17,19,31,61,89,107,127,521}:Finset ℕ) := by
  have pr := m.of_mersenne
  by_cases two : p=2
  · subst p; decide
  have large : 3≤p := by have := pr.two_le; omega
  have residue := (residue_eq_zero_iff_sMod_eq_zero p (by omega)).mp (lucas_lehmer_necessity p large m)
  have tab : ∀ j : Fin 607, let i : ℕ := j.val; i.Prime → 3 ≤ i →
      sMod i (i-2)=0 → i∈({2,3,5,7,13,17,19,31,61,89,107,127,521}:Finset ℕ) := by decide +kernel
  exact tab ⟨p,cut⟩ pr large residue

/-- Each missing small exponent is replaced by an exponent at least t. -/
theorem prefix_cost {P B : Finset ℕ} {t : ℕ} (within : ∀ b∈B,b≤t) (cover : ∀ p∈P,p<t → p∈B) :
    t*P.card+(∑ p∈B,p) ≤ (∑ p∈P,p)+t*B.card := by
  classical
  let w := fun p : ℕ => t-p
  have one : ∀ p∈P, t≤p+(if p∈B then w p else 0) := by
    intro p hp
    by_cases h : p∈B
    · simp only [if_pos h,w]; omega
    · simp only [if_neg h,add_zero]
      by_contra! small
      exact h (cover p hp small)
  have all := Finset.sum_le_sum one
  rw [Finset.sum_const,smul_eq_mul,mul_comm P.card,Finset.sum_add_distrib,←Finset.sum_filter] at all
  have sub : P.filter (·∈B)⊆B := fun p hp => (Finset.mem_filter.mp hp).2
  have cap := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun _ _ _=>Nat.zero_le _)
  have exactB : (∑ p∈B,w p)+(∑ p∈B,p)=t*B.card := by
    rw [←Finset.sum_add_distrib]
    calc
      (∑ p∈B,(w p+p))=∑ _p∈B,t := Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel (within p hp))
      _ = _ := by simp [mul_comm]
  omega

/-- Thirteen possible prime exponents below 607 have total cost 1002. -/
theorem mersenne_cost {P : Finset ℕ} (valid : ∀ p∈P,(mersenne p).Prime) :
    607*P.card+1002≤(∑ p∈P,p)+607*13 := by
  let B : Finset ℕ := {2,3,5,7,13,17,19,31,61,89,107,127,521}
  have h := prefix_cost (P:=P) (B:=B) (t:=607) (by decide) (fun p hp less=>small_mersenne_exponents (valid p hp) less)
  have count : B.card=13 := by decide
  have weight : (∑ p∈B,p)=1002 := by decide
  simpa [count,weight] using h

theorem finite_leaf_budget {a c u : ℕ} {S : Finset ℕ} (hc : Odd c) (ps : ∀ q∈S,q.Prime ∧ q≠2)
    (eq : u*(∏ q∈S,(1+q))=2*(2^a*c)*(∏ q∈S,q)) :
    let L := S.filter (fun q=>ordCompl[2] (1+q)=1)
    607*L.card+1002+(S.card-L.card)≤a+1+607*13 := by
  intro L
  let v := fun q : ℕ => (1+q).factorization 2
  obtain ⟨inj,valid⟩ := leaf_exponents (S:=S) (fun q hq=>(ps q hq).1)
  have sum := mersenne_cost (P:=L.image v) (by
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp; exact (valid q hq).1)
  rw [Finset.card_image_of_injOn inj,Finset.sum_image inj] at sum
  have loss : (S\L).card≤∑ q∈S\L,v q := by
    calc
      (S\L).card=∑ q∈S\L,(1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro q hq
        have odd := (ps q (Finset.mem_sdiff.mp hq).1).1.odd_of_ne_two (ps q (Finset.mem_sdiff.mp hq).1).2
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by obtain ⟨j,hj⟩ := odd; omega))
  have sub : L⊆S := Finset.filter_subset _ _
  have parts := Finset.sum_sdiff (f:=v) sub
  have budget := shift_budget hc ps eq
  change (∑ q∈S,v q)≤a+1 at budget
  rw [Finset.card_sdiff_of_subset sub] at loss
  change 607*L.card+1002≤(∑ q∈L,v q)+607*13 at sum
  omega

/-- Each odd prime factor of a shift beyond the first, counted with multiplicity,
costs a unit of the core or of the Mersenne-shift count. -/
theorem branch_budget {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ps : ∀ q∈S,q.Prime) (eq : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ q∈S,(1+q))=2*(2^a*c)*(∏ q∈S,q)) :
    let L := S.filter (fun q=>ordCompl[2] (1+q)=1)
    (∑ q∈S,(Ω (ordCompl[2] (1+q))-1))+Ω (2^a+1)≤Ω c+L.card := by
  intro L
  let f := fun q : ℕ => ordCompl[2] (1+q)
  have fn (q : ℕ) : f q≠0 := (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  have product : (∏ q∈S,f q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q _=>fn q)
  have rhs : c*(∏ q∈S,q)≠0 := mul_ne_zero hc.pos.ne' (Finset.prod_ne_zero_iff.mpr (fun q hq=>(ps q hq).ne_zero))
  obtain ⟨d,hd⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S eq
  change c*(∏ q∈S,q)=(2^a+1)*(∏ q∈S,f q)*d at hd
  have dn : d≠0 := by rintro rfl; rw [hd,mul_zero] at rhs; exact rhs rfl
  have val := congrArg (fun x : ℕ => Ω x) hd
  change Ω (c*(∏ q∈S,q))=Ω ((2^a+1)*(∏ q∈S,f q)*d) at val
  rw [cardFactors_mul hc.pos.ne' (Finset.prod_ne_zero_iff.mpr (fun q hq=>(ps q hq).ne_zero)),
    cardFactors_mul (mul_ne_zero (by positivity) product) dn,
    cardFactors_mul (by positivity) product,OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.omegaProd S f (fun q _=>fn q),
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.omegaProd S (fun q=>q) (fun q hq=>(ps q hq).ne_zero)] at val
  have primeSum : (∑ q∈S,Ω q)=S.card := by
    calc
      _ = ∑ _q∈S, (1:ℕ) := Finset.sum_congr rfl (fun q hq=>cardFactors_apply_prime (ps q hq))
      _ = _ := by simp
  rw [primeSum] at val
  have point : ∀ q∈S,(Ω (f q)-1)+1=Ω (f q)+(if f q=1 then 1 else 0) := by
    intro q _
    by_cases h : f q=1
    · simp [h]
    · have nz : Ω (f q)≠0 := fun hz => h ((cardFactors_eq_zero_iff_eq_zero_or_one.mp hz).resolve_left (fn q))
      simp only [if_neg h,add_zero];omega
  have count := Finset.sum_congr rfl point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter] at count
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at count
  change (∑ q∈S,(Ω (f q)-1))+S.card=(∑ q∈S,Ω (f q))+L.card at count
  change (∑ q∈S,(Ω (f q)-1))+Ω (2^a+1)≤Ω c+L.card
  omega

/-- A fixed core and 2-adic exponent a permit at most sqrt(a) units of excess
branching beyond the core's multiplicity budget. At fourteen units, a ≥ 1608. -/
theorem fixed_core_branching {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ps : ∀ q∈S,q.Prime ∧ q≠2)
    (eq : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ q∈S,(1+q))=2*(2^a*c)*(∏ q∈S,q)) :
    let D := (∑ q∈S,(Ω (ordCompl[2] (1+q))-1))+Ω (2^a+1)
    (D-Ω c)^2 ≤ a ∧ (Ω c+14≤D → 1608≤a) := by
  intro D
  let L := S.filter (fun q=>ordCompl[2] (1+q)=1)
  have budget : D≤Ω c+L.card := branch_budget ha hc (fun q hq=>(ps q hq).1) eq
  have num : 607*L.card+1002+(S.card-L.card)≤a+1+607*13 := finite_leaf_budget hc ps eq
  refine ⟨?_,by omega⟩
  by_cases nonempty : L.Nonempty
  · have sq : L.card^2+(S.card-L.card)≤a := quadratic_leaf_bound hc ps eq nonempty
    have le : D-Ω c≤L.card := by omega
    exact (Nat.pow_le_pow_left le 2).trans (by omega)
  · have z := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp nonempty)
    have : D-Ω c=0 := by omega
    simp [this]


/-- A Mersenne shift greater than three can never divide the variable seed 2^a+1. -/
theorem mersenne_avoids_seed {q e : ℕ} (pr : q.Prime) (large : 3<q) (shift : 2^e=1+q) (a : ℕ) :
    ¬q∣2^a+1 := by
  have primeE : e.Prime := Nat.Prime.of_mersenne (by
    have eq : mersenne e=q := by unfold mersenne; omega
    rw [eq];exact pr)
  have ne : e≠2 := by rintro rfl; norm_num at shift;omega
  have odd := primeE.odd_of_ne_two ne
  have se : (2:ZMod q)^e=1 := by
    have z := congrArg (fun n : ℕ=>(n:ZMod q)) shift
    push_cast at z
    simpa using z
  intro dv
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr dv
  push_cast at z
  have neg : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left z
  have commute : ((2:ZMod q)^e)^a=((2:ZMod q)^a)^e := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [se,one_pow,neg,odd.neg_one_pow] at commute
  have z2 : ((2:ℕ):ZMod q)=0 := by push_cast;linear_combination commute
  have div := (ZMod.natCast_eq_zero_iff 2 q).mp z2
  have le := Nat.le_of_dvd (by decide : 0<2) div
  omega

/-- A Mersenne shift greater than three either divides the fixed core sum or
has a strictly larger support prime as a parent. -/
theorem mersenne_parent {a c q : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ps : ∀ p∈S,p.Prime ∧ p≠2)
    (eq : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (hq : q∈S) (large : 3<q) (leaf : ordCompl[2] (1+q)=1) :
    q∣(∏ p∈c.primeFactors,(1+p^c.factorization p)) ∨ ∃ t∈S, q<t ∧ q∣1+t := by
  have pr := (ps q hq).1
  have qdv := Finset.dvd_prod_of_mem (fun p : ℕ=>p) hq
  have dvr := qdv.trans (dvd_mul_left (∏ p∈S,p) (2*(2^a*c)))
  rw [←eq,OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3.coreProduct ha.ne' hc] at dvr
  rcases pr.dvd_mul.mp dvr with seed|inner
  · rcases pr.dvd_mul.mp seed with variableSeed|fixedSeed
    · have qr := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
      change 2^((1+q).factorization 2)*ordCompl[2] (1+q)=1+q at qr
      rw [leaf,mul_one] at qr
      exact (mersenne_avoids_seed pr large qr a (by simpa [Nat.add_comm] using variableSeed)).elim
    · exact .inl fixedSeed
  · have primeQ : Prime q := Nat.prime_iff.mp pr
    obtain ⟨t,ht,division⟩ := (Prime.dvd_finsetProd_iff primeQ (fun p : ℕ=>1+p)).mp inner
    have pt := (ps t ht).1
    have ot := pt.odd_of_ne_two (ps t ht).2
    have even : 2∣1+t := by obtain ⟨j,hj⟩ := ot; omega
    have cop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (pr.odd_of_ne_two (by omega))
    have mul := cop.mul_dvd_of_dvd_of_dvd even division
    have less := Nat.le_of_dvd (by omega : 0<1+t) mul
    exact .inr ⟨t,ht,by omega,division⟩

/-- Each prime factor of an odd index, counted with multiplicity, introduces
a further nontrivial factor of a seed power plus one. -/
theorem odd_divisor_seed_cost (b : ℕ) (hb : 0<b) (j : ℕ) (odd : Odd j) :
    Ω j+1≤Ω (2^(b*j)+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases one : j=1
    · subst j
      rw [cardFactors_one,zero_add,mul_one]
      have pos : 0<2^b := Nat.two_pow_pos b
      by_contra! bad
      have hz : Ω (2^b+1)=0 := by omega
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with h|h <;> omega
    obtain ⟨p,pr,t,jt⟩ := Nat.exists_prime_and_dvd one
    have both : Odd p ∧ Odd t := Nat.odd_mul.mp (jt ▸ odd)
    have tp := both.2.pos
    have p2 := pr.two_le
    have less : t<j := by rw [jt]; nlinarith
    have cost := ih t less both.2
    let x : ℕ := 2^(b*t)
    have large : 1<x := Nat.one_lt_two_pow (Nat.mul_ne_zero hb.ne' tp.ne')
    have inc : x<x^p := by simpa using (Nat.pow_lt_pow_right large pr.one_lt)
    obtain ⟨k,hk⟩ : x+1∣x^p+1 := by simpa using both.1.nat_add_dvd_pow_add_pow x 1
    have kp : 1<k := by
      by_contra! low
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp at hk <;> omega
    have kpos : 1≤Ω k := by
      by_contra! bad
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp (show Ω k=0 by omega) with h|h <;> omega
    have index : b*j=(b*t)*p := by rw [jt];ring
    rw [index,pow_mul]
    change Ω j+1≤Ω (x^p+1)
    rw [hk,cardFactors_mul (by omega) (by omega),jt,cardFactors_mul pr.ne_zero tp.ne',
      cardFactors_apply_prime pr]
    change Ω t+1≤Ω (x+1) at cost
    omega

/-- A common pair of odd prime factors forces one extra unit of branching
beyond all prime factors of the seed. This applies also to repeated pairs. -/
theorem odd_pair_needs_leaf {a c q p r : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ps : ∀ z∈S,z.Prime)
    (eq : (∏ z∈(2^a*c).primeFactors,(1+z^(2^a*c).factorization z))*
      (∏ z∈S,(1+z))=2*(2^a*c)*(∏ z∈S,z))
    (qS : q∈S) (pp : p.Prime) (rp : r.Prime) (p2 : p≠2) (r2 : r≠2) (pair : p*r∣1+q) :
    Ω (2^a+1)+1 ≤ Ω c+(S.filter (fun z=>ordCompl[2] (1+z)=1)).card := by
  let f := fun z : ℕ=>ordCompl[2] (1+z)
  have np : ¬2∣p*r := by
    intro dv
    rcases Nat.prime_two.dvd_mul.mp dv with h|h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp h).symm
    · exact r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp h).symm
  obtain ⟨k,hk⟩ : p*r∣f q := Nat.dvd_ordCompl_of_dvd_not_dvd pair np
  have fn : f q≠0 := (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  have kn : k≠0 := by rintro rfl; rw [hk,mul_zero] at fn; exact fn rfl
  have big : 2≤Ω (f q) := by
    rw [hk,cardFactors_mul (mul_ne_zero pp.ne_zero rp.ne_zero) kn,
      cardFactors_mul pp.ne_zero rp.ne_zero,cardFactors_apply_prime pp,cardFactors_apply_prime rp]
    omega
  have hit := Finset.single_le_sum (s:=S) (f:=fun z=>Ω (f z)-1) (fun z _=>Nat.zero_le _) qS
  have bound := branch_budget ha hc ps eq
  change (∑ z∈S,(Ω (f z)-1))+Ω (2^a+1)≤_ at bound
  omega

/-- In the squarefree odd-core case a single Mersenne shift permits only
prime pairs containing two, uniformly in the exponent a. -/
theorem one_leaf_core_one {a q p r : ℕ} {S : Finset ℕ} (ha : 0<a) (ps : ∀ z∈S,z.Prime)
    (eq : (∏ z∈(2^a*1).primeFactors,(1+z^(2^a*1).factorization z))*
      (∏ z∈S,(1+z))=2*(2^a*1)*(∏ z∈S,z))
    (few : (S.filter (fun z=>ordCompl[2] (1+z)=1)).card≤1)
    (qS : q∈S) (pp : p.Prime) (rp : r.Prime) (pair : p*r∣1+q) : min p r≤2 := by
  by_contra! large
  have h := odd_pair_needs_leaf (c:=1) ha odd_one ps eq qS pp rp (by omega) (by omega) pair
  have s := odd_divisor_seed_cost a ha 1 odd_one
  simp only [cardFactors_one,mul_one,zero_add] at h s
  omega

/-- More generally, every odd divisor j of a gives a necessary condition
for two odd primes to divide a common shift, independent of their sizes. -/
theorem odd_index_fork {a b j c q p r : ℕ} {S : Finset ℕ} (body : a=b*j) (hb : 0<b) (hj : Odd j)
    (hc : Odd c) (ps : ∀ z∈S,z.Prime)
    (eq : (∏ z∈(2^a*c).primeFactors,(1+z^(2^a*c).factorization z))*
      (∏ z∈S,(1+z))=2*(2^a*c)*(∏ z∈S,z))
    (qS : q∈S) (pp : p.Prime) (rp : r.Prime) (p2 : p≠2) (r2 : r≠2) (pair : p*r∣1+q) :
    Ω j+2≤Ω c+(S.filter (fun z=>ordCompl[2] (1+z)=1)).card := by
  have a0 : 0<a := body ▸ Nat.mul_pos hb hj.pos
  have h := odd_pair_needs_leaf a0 hc ps eq qS pp rp p2 r2 pair
  have bnd := odd_divisor_seed_cost b hb j hj
  rw [←body] at bnd
  omega

end OMA.MersenneShiftBounds
