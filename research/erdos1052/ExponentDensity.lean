import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform sieve for the exponent of two in unitary perfect numbers

Let a be the exponent of 2 in a unitary perfect number n, with a equal to
2 modulo 4. Suppose neither 9 nor 25 divides n. For each prime p dividing a
that is 5 or 7 modulo 8, the theorem `exceptional_source` produces an odd
prime q with q² dividing n, q equal to 2 modulo 3, and the multiplicative
order of −4 modulo q equal to p. Distinct p therefore require distinct q.

The order statement comes from the Aurifeuillean factors of 4^p+1.
A factor which is 2 modulo 3 and coprime to 5 supplies q. The unitary
divisor sum already receives a factor of 3 from the simple prime 5,
so a second such prime q must occur with multiplicity at least two.

Theorem `unitary_bounded_repeated_uniform` gives upper Banach density zero
when the number of possible q is bounded. The interval estimate is uniform
in the primes themselves and in their exponents. The sieve is elementary.
For a product D of forbidden primes, the Chinese remainder theorem produces
φ(D) positive numbers below 8D which are 5 modulo 8 and coprime to D.
Each has a new forbidden prime divisor. Adjoining the new primes increases
D/φ(D) by at least 1/8. Disjoint collections of prime divisors handle any
fixed number of exceptions.

When the only possible repeated odd prime is between 7 and 28, every odd
divisor of a is 1 or 3 modulo 8. The theorem `four_kernels_interval` applies
this to the desk's four values of z. At most 48 exponents in each interval
of length 560 pass the displayed necessary tests.
-/

namespace Erdos1052ExponentSieve
open Finset

/-- Prime divisors in the two residue classes eliminated by the factorization of 4^d+1. -/
def BadPrime (p : ℕ) : Prop := p.Prime ∧ (p%8=5 ∨ p%8=7)

instance (p : ℕ) : Decidable (BadPrime p) := by unfold BadPrime; infer_instance

private theorem bad_prime_factor {n : ℕ} (hn : n%8=5 ∨ n%8=7) :
    ∃ p : ℕ, BadPrime p ∧ p∣n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have nonunit : n ≠ 1 := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime nonunit
    obtain ⟨k,hk⟩ := Nat.minFac_dvd n
    by_cases bad : p%8=5 ∨ p%8=7
    · exact ⟨p,⟨hp,bad⟩,Nat.minFac_dvd n⟩
    have form : n=p*k := hk
    have hm : n%8=(p%8*(k%8))%8 := by conv_lhs => rw [form,Nat.mul_mod]
    have product_rule : ∀ a b : Fin 8, (a.val*b.val%8=5 ∨ a.val*b.val%8=7) →
        (a.val=5 ∨ a.val=7) ∨ (b.val=5 ∨ b.val=7) := by decide
    have kb := (product_rule ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨k%8,Nat.mod_lt _ (by decide)⟩
      (hm ▸ hn)).resolve_left bad
    have kt : k<n := by
      have kn : 0<k := by change k%8=5 ∨ k%8=7 at kb; omega
      have hlt := Nat.mul_lt_mul_of_pos_right hp.one_lt kn
      rw [one_mul] at hlt
      exact hlt.trans_eq form.symm
    obtain ⟨q,hq,dq⟩ := ih k kt kb
    exact ⟨q,hq,dq.trans (form ▸ dvd_mul_left k p)⟩

private def fresh (D : ℕ) : Finset ℕ := (range (8*D+1)).filter (fun p => BadPrime p ∧ ¬p∣D)

private theorem fresh_covers {D : ℕ} (hD : 0<D) (h8 : D.Coprime 8) :
    D.totient ≤ ∑ p ∈ fresh D, 8*D/p := by
  let X := 8*D
  let rows := (range D).filter (fun r => D.Coprime r)
  let multiples := fun p : ℕ => (range (X+1)).filter (fun k => k≠0 ∧ p∣k)
  let f := fun r : ℕ => (Nat.chineseRemainder h8 r 5).val
  have row_count : rows.card=D.totient := (Nat.totient_eq_card_coprime D).symm
  have left (r : ℕ) : f r ≡ r [MOD D] := (Nat.chineseRemainder h8 r 5).property.1
  have right (r : ℕ) : f r%8=5 := (Nat.chineseRemainder h8 r 5).property.2
  have bound (r : ℕ) : f r<X := by
    simpa only [X,Nat.mul_comm D 8] using Nat.chineseRemainder_lt_mul h8 r 5 hD.ne' (by decide)
  have count : rows.card≤((fresh D).biUnion multiples).card := by
    apply Finset.card_le_card_of_injOn f
    · intro r hr
      obtain ⟨p,hp,div⟩ := bad_prime_factor (Or.inl (right r))
      have nonzero : f r≠0 := by intro z; simpa [z] using right r
      have small := bound r
      have ple := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) div
      have hc : D.Coprime (f r) := by
        change D.gcd (f r)=1
        rw [Nat.gcd_rec D (f r),show f r%D=r%D from left r,←Nat.gcd_rec D r]
        exact (Finset.mem_filter.mp hr).2
      have nd : ¬p∣D := fun dvd => hp.1.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd div)
      apply Finset.mem_biUnion.mpr
      refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change p<X+1; omega),hp,nd⟩,?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),nonzero,div⟩
    · intro r hr t ht eq
      have c := (left r).symm.trans ((show f r ≡ f t [MOD D] from eq ▸ Nat.ModEq.refl _).trans (left t))
      change r%D=t%D at c
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)] at c
  rw [←row_count]
  exact count.trans (Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl
    (fun p _ => Nat.card_multiples' X p))))

private def ratio (D : ℕ) : ℚ := (D:ℚ)/D.totient

private theorem ratio_pos {D : ℕ} (h : 0<D) : 0<ratio D :=
  div_pos (by exact_mod_cast h) (by exact_mod_cast Nat.totient_pos.mpr h)

private theorem ratio_mul {x y : ℕ} (h : x.Coprime y) : ratio (x*y)=ratio x*ratio y := by
  simp only [ratio,Nat.totient_mul h,Nat.cast_mul]
  ring

private theorem reciprocal_sum {D : ℕ} (hd : 0<D) (h8 : D.Coprime 8) :
    (1:ℚ)/(8*ratio D) ≤ ∑ p ∈ fresh D, (1:ℚ)/p := by
  have total : (D.totient:ℚ) ≤ ∑ p ∈ fresh D, (8*(D:ℚ))/p := by
    have cover := fresh_covers hd h8
    calc (D.totient:ℚ) ≤ ((∑ p ∈ fresh D, 8*D/p : ℕ):ℚ) := by exact_mod_cast cover
         _ = ∑ p ∈ fresh D, ((8*D/p:ℕ):ℚ) := by simp
         _ ≤ ∑ p ∈ fresh D, (8*(D:ℚ))/p := by
           apply Finset.sum_le_sum
           intro p hp
           have pos := (Finset.mem_filter.mp hp).2.1.1.pos
           apply (le_div_iff₀ (by exact_mod_cast pos : 0<(p:ℚ))).mpr
           exact_mod_cast Nat.div_mul_le_self (8*D) p
  have ht : 0<(D.totient:ℚ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd' : 0<(D:ℚ) := by exact_mod_cast hd
  have h : (D.totient:ℚ)/(8*D) ≤ ∑ p ∈ fresh D, (1:ℚ)/p := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Finset.sum_mul]
    simpa only [div_eq_mul_inv,one_mul,mul_comm (8*(D:ℚ))] using total
  convert h using 1
  unfold ratio
  field_simp

private theorem prime_product_ratio (F : Finset ℕ) (hp : ∀ p∈F, p.Prime) :
    1+∑ p ∈ F, (1:ℚ)/p ≤ ratio (∏ p ∈ F, p) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ratio]
  | @insert p F nf ih =>
    have prime := hp p (by simp)
    have rest : ∀ q∈F, q.Prime := fun q hq => hp q (by simp [hq])
    have cop : p.Coprime (∏ q ∈ F, q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => prime.coprime_iff_not_dvd.mpr (fun d => nf ((Nat.prime_dvd_prime_iff_eq prime (rest q hq)).mp d ▸ hq)))
    have boundp : 1+(1:ℚ)/p ≤ ratio p := by
      rw [ratio,Nat.totient_prime prime,Nat.cast_sub prime.one_le,Nat.cast_one]
      have h : 1<(p:ℚ) := by exact_mod_cast prime.one_lt
      have pos : 0<(p:ℚ) := by linarith
      have rep : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp
      rw [rep]
      apply (div_le_div_iff₀ pos (by linarith)).mpr
      nlinarith
    have nonneg : 0≤∑ q ∈ F, (1:ℚ)/q := Finset.sum_nonneg (fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg q))
    rw [Finset.sum_insert nf,Finset.prod_insert nf,ratio_mul cop]
    calc 1+(1/(p:ℚ)+∑ q ∈ F, (1:ℚ)/q) ≤ (1+1/(p:ℚ))*(1+∑ q ∈ F, (1:ℚ)/q) := by
           nlinarith [mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg p) : 0≤1/(p:ℚ)) nonneg]
         _ ≤ ratio p * ratio (∏ q ∈ F, q) := mul_le_mul boundp (ih rest) (by linarith) (ratio_pos prime.pos).le

/-- Every prime factor of the modulus belongs to one of the two forbidden classes. -/
private def supported (D : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣D → BadPrime p

private theorem supported_mul {a b : ℕ} (ha : supported a) (hb : supported b) : supported (a*b) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

private theorem coprime_eight {D : ℕ} (h : supported D) : D.Coprime 8 := by
  have c : D.Coprime 2 := by
    apply Nat.coprime_comm.mp
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    rcases (h 2 Nat.prime_two hd).2 with e|e <;> omega
  exact c.pow_right 3

/-- In a single finite enlargement the reciprocal proportion of coprime
residues increases by at least 1/8. -/
private theorem enlarge (D : ℕ) (hd : 0<D) (hs : supported D) :
    ∃ M : ℕ, 0<M ∧ supported M ∧ D.Coprime M ∧ 8*ratio D+1≤8*ratio (D*M) := by
  let F := fresh D
  let M := ∏ p ∈ F, p
  have prop (p : ℕ) (h : p∈F) : BadPrime p ∧ ¬p∣D := (Finset.mem_filter.mp h).2
  have prime (p : ℕ) (h : p∈F) := (prop p h).1.1
  have pos : 0<M := Finset.prod_pos (fun p h => (prime p h).pos)
  have only : supported M := by
    intro q hq hdiv
    obtain ⟨p,mem,dvd⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdiv
    exact ((Nat.prime_dvd_prime_iff_eq hq (prime p mem)).mp dvd).symm ▸ (prop p mem).1
  have cop : D.Coprime M := Nat.coprime_prod_right_iff.mpr
    (fun p h => ((prime p h).coprime_iff_not_dvd.mpr (prop p h).2).symm)
  refine ⟨M,pos,only,cop,?_⟩
  have fraction := reciprocal_sum hd (coprime_eight hs)
  have product := prime_product_ratio F prime
  have step : 1+1/(8*ratio D)≤ratio M := by linarith
  rw [ratio_mul cop]
  have pos' : 0<8*ratio D := by have := ratio_pos hd; positivity
  have incr : 8*ratio D * (1/(8*ratio D))=1 := by simpa only [one_div] using mul_inv_cancel₀ pos'.ne'
  nlinarith [mul_le_mul_of_nonneg_left step pos'.le]

private theorem many (B k : ℕ) (hb : 0<B) (hs : supported B) :
    ∃ D : ℕ, 0<D ∧ supported D ∧ B.Coprime D ∧ (k:ℚ)≤8*ratio (B*D) := by
  induction k with
  | zero =>
    exact ⟨1,by decide,fun p hp div => (hp.not_dvd_one div).elim,Nat.coprime_one_right _,
      by rw [mul_one]; have := ratio_pos hb; positivity⟩
  | succ k ih =>
    obtain ⟨D,hd,ds,bc,size⟩ := ih
    obtain ⟨M,hm,ms,mc,grow⟩ := enlarge (B*D) (Nat.mul_pos hb hd) (supported_mul hs ds)
    refine ⟨D*M,Nat.mul_pos hd hm,supported_mul ds ms,bc.mul_right ((Nat.coprime_mul_iff_left.mp mc).1),?_⟩
    rw [←mul_assoc,Nat.cast_succ]
    linarith

private theorem sparse_modulus (B K : ℕ) (hb : 0<B) (hs : supported B) :
    ∃ D : ℕ, 0<D ∧ supported D ∧ B.Coprime D ∧ K*D.totient≤D := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*ratio B*(K:ℚ))
  obtain ⟨D,hd,hs',cop,big⟩ := many B k hb hs
  rw [ratio_mul cop] at big
  have pos : 0<8*ratio B := by have := ratio_pos hb; positivity
  have large : (K:ℚ) ≤ ratio D := by nlinarith [hk.trans_le big]
  have hp : 0<(D.totient:ℚ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have m := (le_div_iff₀ hp).mp large
  exact ⟨D,hd,hs',cop,by exact_mod_cast m⟩

private theorem interval_one (D k s T : ℕ) (hd : 0<D) (dt : D≤T) (hsmall : (2*k)*D.totient≤D) :
    k*((Ico s (s+T)).filter (fun n => D.Coprime n)).card ≤ T := by
  have bound := Nat.Ico_filter_coprime_le s T hd.ne'
  have b := (Nat.mul_le_mul_left k bound)
  have f : 1≤T/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa using dt)
  have half : T/D+1≤2*(T/D) := by omega
  calc k*(((Ico s (s+T)).filter (fun n => D.Coprime n)).card) ≤ k*(D.totient*(T/D+1)) := b
       _ ≤ k*(D.totient*(2*(T/D))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half)
       _ = ((2*k)*D.totient)*(T/D) := by ring
       _ ≤ D*(T/D) := Nat.mul_le_mul_right _ hsmall
       _ ≤ T := Nat.mul_div_le T D

/-- The bad prime divisors of n outside a previously selected modulus. -/
private def badAway (B n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => BadPrime p ∧ ¬p∣B)

private theorem loses_one {B D n : ℕ} (ds : supported D) (cop : B.Coprime D)
    (hn : n≠0) (not_cop : ¬D.Coprime n) : (badAway (B*D) n).card < (badAway B n).card := by
  obtain ⟨p,hp,pd,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp not_cop
  have out : ¬p∣B := fun h => hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h pd)
  have old : p∈badAway B n := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pn,hn⟩,ds p hp pd,out⟩
  have absent : p∉badAway (B*D) n := fun h =>
    (Finset.mem_filter.mp h).2.2 (pd.trans (dvd_mul_left _ _))
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro q h
    obtain ⟨mem,bad,nd⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,bad,fun d => nd (d.trans (dvd_mul_right _ _))⟩
  · intro eq
    exact absent (eq ▸ old)

private theorem away_uniform (j : ℕ) :
    ∀ B K : ℕ, 0<B → supported B → ∃ N : ℕ, 0<N ∧ ∀ s T : ℕ, N≤T →
    ∀ S : Finset ℕ, S⊆Ico s (s+T) → (∀ n∈S, n≠0 ∧ (badAway B n).card≤j) → K*S.card≤T := by
  induction j with
  | zero =>
    intro B K hb bs
    obtain ⟨D,hd,ds,cop,sparse⟩ := sparse_modulus B (2*K) hb bs
    refine ⟨D,hd,?_⟩
    intro s T dt S contained good
    apply le_trans (Nat.mul_le_mul_left K (Finset.card_le_card ?_)) (interval_one D K s T hd dt sparse)
    intro n hn
    refine Finset.mem_filter.mpr ⟨contained hn,?_⟩
    by_contra nd
    have loss := loses_one ds cop (good n hn).1 nd
    have bound := (good n hn).2
    omega
  | succ j ih =>
    intro B K hb bs
    obtain ⟨D,hd,ds,cop,sparse⟩ := sparse_modulus B (2*(2*K)) hb bs
    obtain ⟨N,_,next⟩ := ih (B*D) (2*K) (Nat.mul_pos hb hd) (supported_mul bs ds)
    refine ⟨max D N,hd.trans_le (le_max_left _ _),?_⟩
    intro s T ht S contained good
    let U := (Ico s (s+T)).filter (fun n => D.Coprime n)
    let V := S.filter (fun n => ¬D.Coprime n)
    have left : (2*K)*U.card ≤ T := interval_one D (2*K) s T hd ((le_max_left _ _).trans ht) sparse
    have right : (2*K)*V.card ≤ T := by
      apply next s T ((le_max_right _ _).trans ht) V
      · exact fun n hn => contained (Finset.mem_filter.mp hn).1
      · intro n hn
        obtain ⟨mem,not_cop⟩ := Finset.mem_filter.mp hn
        obtain ⟨nonzero,bound⟩ := good n mem
        exact ⟨nonzero,by have := loses_one ds cop nonzero not_cop; omega⟩
    have sub : S⊆U∪V := by
      intro n hn
      by_cases div : D.Coprime n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨contained hn,div⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,div⟩)
    have count := Nat.mul_le_mul_left K ((Finset.card_le_card sub).trans (Finset.card_union_le U V))
    nlinarith

/-- For any fixed number of exceptions, positive integers with at most that
many prime divisors equal to 5 or 7 modulo 8 have upper Banach density zero. -/
theorem bounded_bad_primes_uniform (j K : ℕ) : ∃ N : ℕ, 0<N ∧ ∀ s T : ℕ, N≤T →
    ∀ S : Finset ℕ, S⊆Ico s (s+T) → (∀ n∈S, n≠0 ∧ (n.primeFactors.filter BadPrime).card≤j) →
      K*S.card≤T := by
  have one : supported 1 := fun p hp d => (hp.not_dvd_one d).elim
  obtain ⟨N,positive,est⟩ := away_uniform j 1 K (by decide) one
  refine ⟨N,positive,?_⟩
  intro s T ht S contained good
  apply est s T ht S contained
  intro n hn
  rcases good n hn with ⟨nz,bound⟩
  refine ⟨nz,(Finset.card_le_card ?_).trans bound⟩
  exact fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩

/-! The two definitions below are definitionally equal to those in
FormalConjectures.ErdosProblems.1052 at 9097e2f90e66. The short derivation
of the product formula is from Adam M. Carter’s merged reduction #619.
They are included so this research file can be checked with Mathlib alone. -/

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def UnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
private theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : UnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
private theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private theorem prod_eq_two_mul {n : ℕ} (h : UnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

/-! The Aurifeuillean factor formulas and their residue check are from
PianothShaveck’s merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.
The mod-three extraction and single-source lemma below are from the merged
sibling reduction by przygodaas-cyber, Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R3,
which credits Adam M. Carter for the extraction. -/

private theorem factor_residues {f r : ℕ} (h : Nat.ModEq 15 f r)
    (h3 : r % 3 = 2) (h5 : r % 5 ≠ 0) : f % 3 = 2 ∧ ¬ 5 ∣ f := by
  have hmod3 : f % 3 = r % 3 := h.of_dvd (by decide : 3 ∣ 15)
  have hmod5 : f % 5 = r % 5 := h.of_dvd (by decide : 5 ∣ 15)
  exact ⟨hmod3.trans h3, fun hd => h5 (hmod5.symm.trans (Nat.mod_eq_zero_of_dvd hd))⟩

private theorem bad_factor {p : ℕ} (hr : p % 8 = 5 ∨ p % 8 = 7) :
    ∃ f : ℕ, f ∣ 4 ^ p + 1 ∧ f % 3 = 2 ∧ ¬ 5 ∣ f := by
  let k := p / 8
  let x := 16 ^ k
  have hx : 0 < x := by dsimp [x]; positivity
  have hmod : x % 15 = 1 := by
    simpa [Nat.ModEq, x] using (show Nat.ModEq 15 16 1 by decide).pow k
  have hx2 : x ^ 2 % 15 = 1 := by
    exact (show Nat.ModEq 15 x 1 from hmod).pow 2
  rcases hr with h | h
  · have he : p = 8 * k + 5 := by dsimp [k]; omega
    have hpow : 4 ^ p = 1024 * x ^ 4 := by
      rw [he, pow_add, pow_mul]
      dsimp [x]
      rw [pow_right_comm (16 : ℕ) k 4]
      norm_num
      ring
    let f := 32 * x ^ 2 + 8 * x + 1
    have hle : 8 * x ≤ 32 * x ^ 2 + 1 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
    have hrem := Nat.sub_add_cancel hle
    refine ⟨f, ⟨32 * x ^ 2 + 1 - 8 * x, ?_⟩, ?_⟩
    · rw [hpow]; dsimp [f]; nlinarith [congrArg (fun v : ℕ => (32*x^2 + 8*x + 1)*v) hrem]
    · have hf : Nat.ModEq 15 f 11 := by
        exact ((((Nat.ModEq.refl 32).mul (show Nat.ModEq 15 (x^2) 1 from hx2)).add
          ((Nat.ModEq.refl 8).mul (show Nat.ModEq 15 x 1 from hmod))).add (Nat.ModEq.refl 1) : Nat.ModEq 15 f 41) |>.trans (by decide)
      exact factor_residues hf (by decide) (by decide)
  · have he : p = 8 * k + 7 := by dsimp [k]; omega
    have hpow : 4 ^ p = 16384 * x ^ 4 := by
      rw [he, pow_add, pow_mul]
      dsimp [x]
      rw [pow_right_comm (16 : ℕ) k 4]
      norm_num
      ring
    let f := 128 * x ^ 2 + 1 - 16 * x
    have hle : 16 * x ≤ 128 * x ^ 2 + 1 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
    have hf : f + 16 * x = 128 * x ^ 2 + 1 := Nat.sub_add_cancel hle
    refine ⟨f, ⟨128 * x ^ 2 + 1 + 16 * x, ?_⟩, ?_⟩
    · rw [hpow]; nlinarith [congrArg (fun v : ℕ => (128*x^2+1+16*x)*v) hf]
    · have h1 : Nat.ModEq 15 (f + 16 * x) 129 := by
        rw [hf]
        exact (((Nat.ModEq.refl 128).mul (show Nat.ModEq 15 (x^2) 1 from hx2)).add (Nat.ModEq.refl 1))
      have h2 : Nat.ModEq 15 (16*x) 16 := (Nat.ModEq.refl 16).mul (show Nat.ModEq 15 x 1 from hmod)
      have hres : Nat.ModEq 15 f 113 := h2.add_right_cancel h1
      exact factor_residues hres (by decide) (by decide)

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem single_source {n p q : ℕ} (hn : n ≠ 0)
    (bal : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n)
    (h9 : ¬ 9 ∣ n) (pp : p.Prime) (qq : q.Prime)
    (pd : p ∣ n) (qd : q ∣ n) (pe : n.factorization p = 1) (qe : n.factorization q = 1)
    (p3 : p % 3 = 2) (q3 : q % 3 = 2) : p = q := by
  by_contra pq
  let f : ℕ → ℕ := fun r => 1 + r ^ n.factorization r
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pd, hn⟩
  have qm : q ∈ n.primeFactors.erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm pq, Nat.mem_primeFactors.mpr ⟨qq, qd, hn⟩⟩
  have hp3 : 3 ∣ f p := by simp only [f, pe, pow_one]; omega
  have hq3 : 3 ∣ f q := by simp only [f, qe, pow_one]; omega
  have h9' : 9 ∣ 2*n := by
    rw [← bal]
    change 9 ∣ ∏ r ∈ n.primeFactors, f r
    rw [← Finset.prod_erase_mul _ f pm]
    exact Nat.mul_dvd_mul (hq3.trans (Finset.dvd_prod_of_mem f qm)) hp3
  exact h9 (by omega)

private theorem odd_divisor_block {a d : ℕ} (hclass : a%4=2) (hd : Odd d) (dvd : d∣a) :
    4^d+1∣2^a+1 := by
  let u := a/2
  have form : a=2*u := by dsimp [u]; omega
  have uodd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have div : d∣2*u := form ▸ dvd
  obtain ⟨k,hk⟩ := (Nat.coprime_two_right.mpr hd).dvd_of_dvd_mul_left div
  have ko := (Nat.odd_mul.mp (show Odd (d*k) from hk ▸ uodd)).2
  have hInt : (4^d+1:ℤ)∣(4^d)^k+1 := by simpa only [one_pow] using ko.add_dvd_pow_add_pow ((4:ℤ)^d) 1
  have h : (4^d+1:ℕ)∣(4^d)^k+1 := by exact_mod_cast hInt
  simpa only [form,hk,pow_mul,show (2:ℕ)^2=4 by decide,one_pow] using h

private theorem source_order {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hq5 : q≠5) (hd : q∣4^p+1) : orderOf (-4 : ZMod q)=p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff (4^p+1) q).mpr hd
  push_cast at h
  have nonunit : (-4 : ZMod q)≠1 := by
    intro eq
    have five : ((5:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp ((ZMod.natCast_eq_zero_iff 5 q).mp five))
  exact orderOf_eq_prime (by rw [ho.neg_pow]; linear_combination -h) nonunit

private theorem simple_factor {n q : ℕ} (hn : n≠0) (hq : q.Prime) (dvd : q∣n)
    (hs : ¬q^2∣n) : n.factorization q=1 := by
  have lo := (hq.dvd_iff_one_le_factorization hn).mp dvd
  have hi := mt ((hq.pow_dvd_iff_le_factorization hn).mpr) hs
  omega

/-- Every forbidden prime divisor of a twice-odd binary exponent forces a repeated
odd prime in the number itself. The order identifies the divisor uniquely. -/
theorem exceptional_source {n p : ℕ} (h : UnitaryPerfect n) (h9 : ¬9∣n) (h25 : ¬25∣n)
    (ha : padicValNat 2 n%4=2) (bad : BadPrime p) (pa : p∣padicValNat 2 n) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠5 ∧ q%3=2 ∧ q^2∣n ∧ q∣4^p+1 ∧ orderOf (-4 : ZMod q)=p := by
  let a := n.factorization 2
  have val : a=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have amod : a%4=2 := (congrArg (fun k : ℕ => k%4) val).trans ha
  have pos : 1≤a := by omega
  have balance := prod_eq_two_mul h
  have mem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr pos,h.2.ne'⟩
  have root : 2^a+1∣2*n := by
    rw [←balance,add_comm (2^a) 1]
    exact Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) mem
  have oddp := Nat.odd_iff.mpr (show p%2=1 by rcases bad.2 with e|e <;> omega)
  have five : 5∣2^a+1 := by
    simpa using (odd_divisor_block (d:=1) amod (by decide) (one_dvd a))
  have fdvd : 5∣n :=
    ((show Nat.Prime 5 by decide).dvd_mul.mp (five.trans root)).resolve_left (by decide)
  obtain ⟨f,ff,f3,f5⟩ := bad_factor bad.2
  obtain ⟨q,hq,dq,q3⟩ := exists_prime_mod3 f f3
  have power := dq.trans ff
  have q2 : q≠2 := by
    intro eq
    subst q
    have he : 2∣4^p := dvd_pow (by decide) bad.1.ne_zero
    omega
  have q5 : q≠5 := by rintro rfl; exact f5 dq
  have qa := power.trans (odd_divisor_block amod oddp (by rwa [val]))
  have qn := (hq.dvd_mul.mp (qa.trans root)).resolve_left
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  refine ⟨q,hq,q2,q5,q3,?_,power,source_order bad.1 oddp hq q5 power⟩
  by_contra simple
  exact q5 (single_source h.2.ne' balance h9 hq (by decide) qn fdvd
    (simple_factor h.2.ne' hq qn simple) (simple_factor h.2.ne' (by decide) fdvd h25) q3 (by decide))

/-- Distinct forbidden primes require different repeated odd primes, even if
the odd part of the perfect number has several repeated primes. -/
theorem bad_support_card_le {n : ℕ} (h : UnitaryPerfect n) (h9 : ¬9∣n) (h25 : ¬25∣n)
    (ha : padicValNat 2 n%4=2) :
    (((padicValNat 2 n).primeFactors).filter BadPrime).card ≤
    (n.primeFactors.filter (fun q => q≠2 ∧ q≠5 ∧ q%3=2 ∧ q^2∣n)).card := by
  classical
  let source := ((padicValNat 2 n).primeFactors).filter BadPrime
  have select (p : ℕ) (hp : p∈source) :
      ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠5 ∧ q%3=2 ∧ q^2∣n ∧ q∣4^p+1 ∧ orderOf (-4 : ZMod q)=p :=
    exceptional_source h h9 h25 ha (Finset.mem_filter.mp hp).2
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  let pick (p : ℕ) := if hp : p∈source then (select p hp).choose else 0
  have witness (p : ℕ) (hp : p∈source) := (select p hp).choose_spec
  apply Finset.card_le_card_of_injOn pick
  · intro p hp
    have hp' : p∈source := hp
    obtain ⟨hq,h2,h5,h3,square,_⟩ := witness p hp'
    simp only [pick,dif_pos hp']
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,?_,h.2.ne'⟩,h2,h5,h3,square⟩
    exact (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans square
  · intro p hp t ht eq
    have pp : p∈source := hp
    have tt : t∈source := ht
    simp only [pick,dif_pos pp,dif_pos tt] at eq
    have one := (witness p pp).2.2.2.2.2.2
    have two := (witness t tt).2.2.2.2.2.2
    exact one.symm.trans ((congrArg (fun q : ℕ => orderOf (-4 : ZMod q)) eq).trans two)

/-- If at most j repeated primes 2 modulo 3 can feed the obstruction, the
twice-odd binary exponents have upper Banach density zero, uniformly over
all choices of the odd primes and their exponents. -/
theorem unitary_bounded_repeated_uniform (j K : ℕ) : ∃ N : ℕ, 0<N ∧ ∀ s T : ℕ, N≤T →
    ∀ S : Finset ℕ, S⊆Ico s (s+T) →
    (∀ a∈S, ∃ n : ℕ, UnitaryPerfect n ∧ a=padicValNat 2 n ∧ a%4=2 ∧ ¬9∣n ∧ ¬25∣n ∧
      (n.primeFactors.filter (fun q => q≠2 ∧ q≠5 ∧ q%3=2 ∧ q^2∣n)).card≤j) → K*S.card≤T := by
  obtain ⟨N,hn,estimate⟩ := bounded_bad_primes_uniform j K
  refine ⟨N,hn,?_⟩
  intro s T ht S contained belongs
  apply estimate s T ht S contained
  intro a ha
  obtain ⟨n,h,rfl,amod,h9,h25,bound⟩ := belongs a ha
  exact ⟨by omega,(bad_support_card_le h h9 h25 amod).trans bound⟩

/-- The case of one repeated odd prime, allowed to vary with n. -/
theorem unitary_twice_odd_uniform (K : ℕ) : ∃ N : ℕ, 0<N ∧ ∀ s T : ℕ, N≤T →
    ∀ S : Finset ℕ, S⊆Ico s (s+T) →
    (∀ a∈S, ∃ n z : ℕ, UnitaryPerfect n ∧ a=padicValNat 2 n ∧ a%4=2 ∧ 7≤z ∧
      ∀ q : ℕ, q.Prime → q≠2 → q^2∣n → q=z) → K*S.card≤T := by
  obtain ⟨N,hn,estimate⟩ := unitary_bounded_repeated_uniform 1 K
  refine ⟨N,hn,?_⟩
  intro s T ht S contained belongs
  apply estimate s T ht S contained
  intro a ha
  obtain ⟨n,z,h,rfl,amod,hz,unique⟩ := belongs a ha
  have h9 : ¬9∣n := fun d => by have := unique 3 (by decide) (by decide) d; omega
  have h25 : ¬25∣n := fun d => by have := unique 5 (by decide) (by decide) d; omega
  refine ⟨n,h,rfl,amod,h9,h25,?_⟩
  have sub : n.primeFactors.filter (fun q => q≠2 ∧ q≠5 ∧ q%3=2 ∧ q^2∣n) ⊆ {z} := by
    intro q hq
    obtain ⟨mem,odd,_,_,div⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_singleton.mpr (unique q (Nat.prime_of_mem_primeFactors mem) odd div)
  simpa only [Finset.card_singleton] using Finset.card_le_card sub

private theorem source_ge_twenty_nine {p q : ℕ} (bad : BadPrime p) (hq : q.Prime)
    (q2 : q≠2) (q5 : q≠5) (res : q%3=2) (power : q∣4^p+1) (order : orderOf (-4 : ZMod q)=p) :
    29≤q := by
  let : Fact q.Prime := ⟨hq⟩
  have unit : (-4 : ZMod q)≠0 := by
    intro eq
    have four : ((4:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    have hd := (ZMod.natCast_eq_zero_iff 4 q).mp four
    exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (show q∣2^2 from hd)))
  have step := ZMod.orderOf_dvd_card_sub_one unit
  rw [order] at step
  have hqp := hq.two_le
  have pp := Nat.le_of_dvd (by omega : 0<q-1) step
  by_contra! small
  have finite : ∀ a b : Fin 29, BadPrime a.val → b.val.Prime → b.val≠2 → b.val≠5 →
      b.val%3=2 → ¬b.val∣4^a.val+1 := by decide
  exact finite ⟨p,by omega⟩ ⟨q,small⟩ bad hq q2 q5 res power

/-- Every odd divisor of the exponent of two is 1 or 3 modulo 8 when the
only possible repeated odd prime is between 7 and 28. No condition on
the exponent of that repeated prime is required. -/
theorem small_kernel_divisors {n z : ℕ} (h : UnitaryPerfect n) (hz : 7≤z) (small : z<29)
    (unique : ∀ q : ℕ, q.Prime → q≠2 → q^2∣n → q=z) (ha : padicValNat 2 n%4=2)
    {d : ℕ} (hd : Odd d) (div : d∣padicValNat 2 n) : d%8=1 ∨ d%8=3 := by
  have h9 : ¬9∣n := fun k => by have := unique 3 (by decide) (by decide) k; omega
  have h25 : ¬25∣n := fun k => by have := unique 5 (by decide) (by decide) k; omega
  by_contra! bad
  have odd := Nat.odd_iff.mp hd
  obtain ⟨p,hp,pd⟩ := bad_prime_factor (n:=d) (by omega)
  obtain ⟨q,hq,h2,h5,res,square,power,order⟩ := exceptional_source h h9 h25 ha hp (pd.trans div)
  have lower := source_ge_twenty_nine hp hq h2 h5 res power order
  have equal := unique q hq h2 square
  omega

/-- A short periodic filter implied by the all-divisors criterion. -/
def candidateResidue (a : ℕ) : Bool := decide ((a%16=2 ∨ a%16=6) ∧ a%5≠0 ∧ a%7≠0)

theorem small_kernel_candidate {n z : ℕ} (h : UnitaryPerfect n) (hz : 7≤z) (small : z<29)
    (unique : ∀ q : ℕ, q.Prime → q≠2 → q^2∣n → q=z) (ha : padicValNat 2 n%4=2) :
    candidateResidue (padicValNat 2 n)=true := by
  let a := padicValNat 2 n
  have cls : a%4=2 := ha
  have form : a=2*(a/2) := by omega
  have d : a/2∣a := by refine ⟨2,?_⟩; omega
  have o : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have residue := small_kernel_divisors h hz small unique ha o d
  have ex (p : ℕ) (hp : Odd p) (bad : p%8≠1 ∧ p%8≠3) : a%p≠0 := by
    intro zero
    have := small_kernel_divisors h hz small unique ha hp (Nat.dvd_of_mod_eq_zero zero)
    tauto
  apply decide_eq_true
  exact ⟨by omega,ex 5 (by decide) (by decide),ex 7 (by decide) (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
/-- The periodic filter admits exactly 48 residues in every interval of
length 560. The count of exponents actually realized can be smaller. -/
theorem candidate_period_count (s : ℕ) :
    ((Ico s (s+560)).filter (fun a => candidateResidue a=true)).card=48 := by
  rw [Nat.filter_Ico_card_eq_of_periodic]
  · decide
  · intro n
    simp only [candidateResidue]
    have a : (n+560)%16=n%16 := (Nat.ModEq.add_left n (by decide : 560 ≡ 0 [MOD 16])).trans (by simp [Nat.ModEq])
    have b : (n+560)%5=n%5 := (Nat.ModEq.add_left n (by decide : 560 ≡ 0 [MOD 5])).trans (by simp [Nat.ModEq])
    have c : (n+560)%7=n%7 := (Nat.ModEq.add_left n (by decide : 560 ≡ 0 [MOD 7])).trans (by simp [Nat.ModEq])
    rw [a,b,c]

/-- A concrete consequence for the four-prime desk target. -/
theorem four_kernels_interval (s : ℕ) (S : Finset ℕ) (contained : S⊆Ico s (s+560))
    (given : ∀ a∈S, ∃ n z : ℕ, UnitaryPerfect n ∧ a=padicValNat 2 n ∧ a%4=2 ∧
      z∈({11,13,17,19} : Finset ℕ) ∧ ∀ q : ℕ, q.Prime → q≠2 → q^2∣n → q=z) : S.card≤48 := by
  rw [←candidate_period_count s]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨n,z,h,eq,amod,mem,unique⟩ := given a ha
  have bounds : 7≤z ∧ z<29 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  exact Finset.mem_filter.mpr ⟨contained ha,eq ▸ small_kernel_candidate h bounds.1 bounds.2 unique (eq ▸ amod)⟩

end Erdos1052ExponentSieve
