import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- uses note #207346 (literature reference from @VestigeClub)
/-!
Reduction of the exponent-five tail of Erdős 1052 by the odd part of the 2-adic exponent.
Credit: @wtho704.

The order bound is also a consequence of the primitive-divisor theorem of Bilu,
Hanrot and Voutier (2001), DOI 10.1515/crll.2001.080. Here it follows directly
from squarefreeness and elementary cyclotomic identities in Mathlib. The twenty-four
exclusions use explicit prime certificates and unitary divisor-sum multiplicities.
The 3-adic valuation five limits the total successor weight to five. The number of
seed primes congruent to two modulo three is exactly one, three or five.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3

/-- Pure powers of two reduce to bounding the Fermat index above the finite prefix.
Every prime in this squarefree Fermat number has the full Fermat order. -/
def H1 : Prop := ∃ B : ℕ, ∀ n t : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=5 →
    33≤t → padicValNat 2 n=2^t → Squarefree (2^(2^t)+1) →
    (∀ q : ℕ, q.Prime → q∣2^(2^t)+1 →
      orderOf (2:ZMod q)=2^(t+1) ∧ 2^(t+1)∣q-1) →
    ((∑ q ∈ (2^(2^t)+1).primeFactors, padicValNat 3 (q+1)) ≤ 5) →
    (((2^(2^t)+1).primeFactors.filter (fun q => q%3=2)).card ∈ ([1,3,5] : List ℕ)) → t≤B

/-- For a nontrivial odd multiplier, bound it together with the power-of-two index
on the surviving classes. Distinct cyclotomic orders and forced-square exclusions
supply constraints on each possible pair. -/
def H2 : Prop := ∃ C : ℕ, ∀ n t u : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) → n.factorization 3=5 →
    20≤t → 1<u → Odd u → padicValNat 2 n=2^t*u →
    Squarefree (2^(2^t*u)+1) → (2^t*u).Coprime (2^(2^t*u)+1) →
    u.divisors.card ≤ (2^(2^t*u)+1).primeFactors.card →
    (∀ d ∈ u.divisors, ∃ q : ℕ, q.Prime ∧ q∣2^(2^t*u)+1 ∧
      orderOf (2:ZMod q)=(2^t*d)*2 ∧ (2^t*d)*2∣q-1) →
    (∀ L : ℕ, (∃ q ∈ (2^(2^t*u)+1).primeFactors, orderOf (2:ZMod q)=L) ↔
      ∃ d ∈ u.divisors, L=(2^t*d)*2) →
    ((∑ q ∈ (2^(2^t*u)+1).primeFactors, padicValNat 3 (q+1)) ≤ 5) →
    (((2^(2^t*u)+1).primeFactors.filter (fun q => q%3=2)).card ∈ ([1,3,5] : List ℕ)) → 
    (t=20 → ∀ d ∈ ([7,11,13,15,43,69,93,103] : List ℕ), ¬d∣u) →
    (t=24 → ∀ d ∈ ([5,11,13,17,59,87,97,107] : List ℕ), ¬d∣u) →
    (t=33 → ∀ d ∈ ([7,15,19,59,79,109,111,115] : List ℕ), ¬d∣u) →
    t≤C ∧ u≤C

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3

namespace OMA.SeedExponent

private theorem odd_seed {a : ℕ} (ha : 0 < a) : ¬ 2 ∣ 2^a+1 := by
  have d : 2 ∣ 2^a := dvd_pow (dvd_refl 2) ha.ne'
  omega

/-- A squarefree divisor sum for the 2-primary component shares no prime
with its exponent. A common prime would occur twice by lifting the exponent. -/
theorem exponent_coprime_seed {a : ℕ} (ha : 0<a) (sf : Squarefree (2^a+1)) :
    a.Coprime (2^a+1) := by
  apply Nat.coprime_of_dvd
  intro p hp pa pr
  have np : p ≠ 2 := fun eq => odd_seed ha (eq ▸ pr)
  let _ : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two np
  obtain ⟨t,ht⟩ := pa
  have shape : a=t*p := by rw [ht,Nat.mul_comm]
  have dp : p ∣ 2^t + 1 := by
    have red := (ZMod.natCast_eq_zero_iff _ _).mpr pr
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at red ⊢
    rwa [shape,pow_mul,ZMod.pow_card] at red
  have nd : ¬p ∣ 2^t := by
    intro h
    exact np ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have lt := padicValNat.pow_add_pow (x:=2^t) (y:=1) (n:=p) odd (by simpa using dp) nd odd
  simp only [one_pow,← pow_mul,← shape,padicValNat.self hp.one_lt] at lt
  have one : 1 ≤ padicValNat p (2^t+1) :=
    (padicValNat_dvd_iff_le (by positivity : 2^t+1 ≠ 0)).mp (by simpa using dp)
  have twice : p^2 ∣ 2^a+1 :=
    (padicValNat_dvd_iff_le (by positivity : 2^a+1 ≠ 0)).mpr (by omega)
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (by simpa [pow_two] using twice)

/-- In the exponent-five tail the entire 2-primary divisor sum is squarefree. -/
theorem squarefree_seed_of_unitary {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : 0 < padicValNat 2 n) (ev : Even (padicValNat 2 n)) :
    Squarefree (2^(padicValNat 2 n)+1) := by
  let a := padicValNat 2 n
  have nz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect unit).1.ne'
  have prod := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod nz).symm.trans
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect unit).2
  have dn : 2 ∣ n := by
    have := (padicValNat_dvd_iff_le (p:=2) nz).mpr (show 1 ≤ padicValNat 2 n from ha)
    simpa using this
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dn,nz⟩
  have hroot : 2^a+1 ∣ 2*n := by
    rw [←prod]
    have div := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) mem
    simpa [a,Nat.factorization_def _ Nat.prime_two,Nat.add_comm] using div
  have cop : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (odd_seed ha)).symm
  have root_dvd : 2^a+1 ∣ n := cop.dvd_of_dvd_mul_left hroot
  have unit3 : ¬ 3 ∣ 2^a+1 := by
    obtain ⟨s,hs⟩ := ev
    have eq : a=2*s := by dsimp [a];omega
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at z
    rw [eq,pow_mul,show (2 : ZMod 3)^2=1 by decide,one_pow] at z
    exact (by decide : (1 : ZMod 3)+1 ≠ 0) z
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp bad
  have pdiv : p ∣ 2^a+1 := dvd_trans (dvd_mul_right p p) bad
  have diff : p≠2 := by
    intro h
    subst p
    exact odd_seed ha pdiv
  have rep := (repeated p).mp ⟨hp,diff,by simpa [pow_two] using bad.trans root_dvd⟩
  subst p
  exact unit3 pdiv

theorem tail_seed {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : 0 < padicValNat 2 n) (dv : 1048576 ∣ padicValNat 2 n) :
    Squarefree (2^(padicValNat 2 n)+1) ∧
      (padicValNat 2 n).Coprime (2^(padicValNat 2 n)+1) := by
  have ev := even_iff_two_dvd.mpr ((by decide : 2 ∣ 1048576).trans dv)
  have sf := squarefree_seed_of_unitary unit repeated ha ev
  exact ⟨sf,exponent_coprime_seed ha sf⟩

open Polynomial

/-- The cyclotomic factor indexed by 2s divides the positive half of 2^(2s)-1. -/
private theorem cyclotomic_layer_dvd {s : ℕ} (hs : 0 < s) :
    ((cyclotomic (s*2) ℤ).eval 2).natAbs ∣ 2^s+1 := by
  have proper : s ∈ (s*2).properDivisors := Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right s _,by omega⟩
  obtain ⟨f, hf⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have ev := congrArg (Polynomial.eval (2:ℤ)) hf
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_mul] at ev
  have nonzero : (2:ℤ)^s-1 ≠ 0 := by have := one_lt_pow₀ (by decide : (1:ℤ)<2) hs.ne'; omega
  have dv : (cyclotomic (s*2) ℤ).eval 2 ∣ ((2^s+1:ℕ):ℤ) := by
    refine ⟨f.eval 2,?_⟩
    push_cast
    apply mul_left_cancel₀ nonzero
    calc
      ((2:ℤ)^s-1)*(2^s+1) = 2^(s*2)-1 := by rw [pow_mul];ring
      _ = _ := ev.trans (by ring)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dv

/-- Each odd-quotient divisor s of a contributes a prime of exact order 2s.
Squarefreeness removes the exceptional primes dividing the cyclotomic index. -/
theorem prime_of_odd_layer {a s v : ℕ} (hs : 0 < s) (hv : Odd v)
    (shape : a=s*v) (sf : Squarefree (2^a+1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^a+1 ∧ orderOf (2 : ZMod p)=s*2 ∧ s*2 ∣ p-1 := by
  have ha : 0<a := shape ▸ Nat.mul_pos hs hv.pos
  let val := (cyclotomic (s*2) ℤ).eval 2
  have large : 1 < val.natAbs := by
    exact sub_one_lt_natAbs_cyclotomic_eval (q:=2) (by omega : 1<s*2) (by decide)
  let p := val.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime large.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  have dz : p ∣ val.natAbs := Nat.minFac_dvd _
  have ds : p ∣ 2^s+1 := dz.trans (cyclotomic_layer_dvd hs)
  have da : p ∣ 2^a+1 := by
    apply ds.trans
    rw [shape,pow_mul]
    simpa using hv.nat_add_dvd_pow_add_pow (2^s) 1
  have np2 : p ≠ 2 := by
    intro eq
    exact odd_seed ha (eq ▸ da)
  have ns : ¬p ∣ s*2 := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (h.trans (shape ▸ dvd_mul_right s v)) da)
        (exponent_coprime_seed ha sf)
    · exact np2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let _ : NeZero ((s*2 : ℕ) : ZMod p) := NeZero.of_not_dvd (ZMod p) ns
  have root : IsRoot (cyclotomic (s*2) (ZMod p)) ((2:ℕ):ZMod p) := by
    rw [IsRoot.def,← map_cyclotomic_int (s*2) (ZMod p),eval_map]
    have cast_eq : ((2:ℕ):ZMod p) = (Int.castRingHom (ZMod p)) (2:ℤ) := by norm_num
    rw [cast_eq,eval₂_hom,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact_mod_cast dz
  have ord : orderOf (2:ZMod p)=s*2 := (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
  have two : (2:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (fun hp2 => np2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2))
  exact ⟨p,hp,da,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one two⟩

/-- The odd part u contributes at least one distinct prime of 2^(D*u)+1
per positive divisor of u, with its multiplicative order prescribed. -/
theorem divisor_count_le_seed_primes {D u : ℕ} (pos : 0<D) (odd : Odd u)
    (sf : Squarefree (2^(D*u)+1)) : u.divisors.card ≤ (2^(D*u)+1).primeFactors.card := by
  classical
  let f (d : ℕ) := (D*d)*2
  let g (p : ℕ) := orderOf (2 : ZMod p)
  have sub : u.divisors.image f ⊆ (2^(D*u)+1).primeFactors.image g := by
    intro n hn
    obtain ⟨d,mem,rfl⟩ := Finset.mem_image.mp hn
    have dv := Nat.dvd_of_mem_divisors mem
    have dp := Nat.pos_of_mem_divisors mem
    have vo := odd.of_dvd_nat (Nat.div_dvd_of_dvd dv)
    have eq : D*u=(D*d)*(u/d) := by rw [Nat.mul_assoc,Nat.mul_div_cancel' dv]
    obtain ⟨p,pp,pd,ord,_⟩ := prime_of_odd_layer (Nat.mul_pos pos dp) vo eq sf
    exact Finset.mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd,by positivity⟩,ord⟩
  calc
    u.divisors.card = (u.divisors.image f).card := by
      symm
      apply Finset.card_image_of_injective
      intro i j eq
      dsimp [f] at eq
      exact Nat.mul_left_cancel pos (by omega)
    _ ≤ ((2^(D*u)+1).primeFactors.image g).card := Finset.card_le_card sub
    _ ≤ _ := Finset.card_image_le

/-- The exact unitary-perfect tail inherits all the distinct cyclotomic orders. -/
theorem tail_layer_orders {n t u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ht : 20 ≤ t) (odd : Odd u) (shape : padicValNat 2 n=2^t*u) :
    u.divisors.card ≤ (2^(padicValNat 2 n)+1).primeFactors.card ∧
      ∀ d ∈ u.divisors, ∃ p : ℕ, p.Prime ∧ p ∣ 2^(padicValNat 2 n)+1 ∧
        orderOf (2 : ZMod p)=(2^t*d)*2 ∧ (2^t*d)*2 ∣ p-1 := by
  have pos : 0<padicValNat 2 n := shape ▸ Nat.mul_pos (by positivity) odd.pos
  have dv : 1048576 ∣ padicValNat 2 n := by
    rw [shape]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ht : 2^20 ∣ 2^t) u
  have sf := (tail_seed unit repeated pos dv).1
  rw [shape] at sf ⊢
  refine ⟨divisor_count_le_seed_primes (by positivity) odd sf,?_⟩
  intro d mem
  have div := Nat.dvd_of_mem_divisors mem
  apply prime_of_odd_layer (Nat.mul_pos (by positivity) (Nat.pos_of_mem_divisors mem))
    (odd.of_dvd_nat (Nat.div_dvd_of_dvd div)) _ sf
  rw [Nat.mul_assoc,Nat.mul_div_cancel' div]


private theorem unit_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n :=
  (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h).1.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h).2

private theorem seed_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2^(padicValNat 2 n)+1 ∣ n := by
  have nz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h).1.ne'
  have dn : 2 ∣ n := by
    have := (padicValNat_dvd_iff_le (p:=2) nz).mpr (show 1 ≤ padicValNat 2 n from ha)
    simpa using this
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dn,nz⟩
  have div := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) mem
  rw [unit_product h] at div
  have d : 2^(padicValNat 2 n)+1 ∣ 2*n := by
    simpa [Nat.factorization_def _ Nat.prime_two,Nat.add_comm] using div
  have odd' : ¬ 2 ∣ 2^(padicValNat 2 n)+1 := by
    have := dvd_pow (dvd_refl 2) ha.ne'
    omega
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr odd').symm.dvd_of_dvd_mul_left d

private theorem simple_prime {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3)
    (hp : p.Prime) (large : 3<p) (dn : p∣n) :
    p∈n.primeFactors ∧ n.factorization p=1 := by
  have nz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h).1.ne'
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp,dn,nz⟩,?_⟩
  rw [Nat.factorization_def n hp]
  let _ : Fact p.Prime := ⟨hp⟩
  have lower : 1 ≤ padicValNat p n := (padicValNat_dvd_iff_le nz).mp (by simpa using dn)
  have upper : ¬2 ≤ padicValNat p n := by
    intro two
    have := (rep p).mp ⟨hp,by omega,(padicValNat_dvd_iff_le nz).mpr two⟩
    omega
  omega

private theorem component {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3)
    (hp : p.Prime) (large : 3<p) (dn : p∣n) : p+1 ∣ 2*n := by
  obtain ⟨mem,fac⟩ := simple_prime h rep hp large dn
  have div := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) mem
  rw [unit_product h] at div
  simpa [fac,Nat.add_comm] using div

private theorem next_prime {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3)
    (hp : p.Prime) (lp : 3<p) (pd : p∣n) (hq : q.Prime) (lq : 3<q) (edge : q∣p+1) :
    q∣n := by
  have cop := hq.coprime_iff_not_dvd.mpr (show ¬ q∣2 by
    intro d
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega)
  exact cop.dvd_of_dvd_mul_left (edge.trans (component h rep hp lp pd))

private theorem square_impossible {n r : ℕ} (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3)
    (hp : r.Prime) (large : 3<r) (bad : r^2 ∣ 2*n) : False := by
  have cop := hp.coprime_iff_not_dvd.mpr (show ¬r∣2 by
    intro d
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega)
  have := (rep r).mp ⟨hp,by omega,(cop.pow_left 2).dvd_of_dvd_mul_left bad⟩
  omega

private theorem colliding {n p s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3)
    (hp : p.Prime) (lp : 3<p) (pd : p∣n) (hs : s.Prime) (ls : 3<s) (sd : s∣n)
    (diff : p≠s) (hr : r.Prime) (lr : 3<r) (dr : r∣p+1) (er : r∣s+1) : False := by
  obtain ⟨pm,fp⟩ := simple_prime h rep hp lp pd
  obtain ⟨sm,fs⟩ := simple_prime h rep hs ls sd
  have sub : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hsing
    · exact pm
    · exact (Finset.mem_singleton.mp hsing) ▸ sm
  have div := Finset.prod_dvd_prod_of_subset {p,s} n.primeFactors
    (fun z => 1+z^n.factorization z) sub
  rw [unit_product h] at div
  have prod : (p+1)*(s+1)∣2*n := by simpa [diff,fp,fs,Nat.add_comm] using div
  exact square_impossible rep hr lr ((show r^2∣(p+1)*(s+1) by
    simpa [pow_two] using Nat.mul_dvd_mul dr er).trans prod)

private theorem seed_forces {n t u d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd u) (shape : padicValNat 2 n=2^t*u) (div : d∣u)
    (certificate : q∣2^(2^t*d)+1) : q∣n := by
  have pos : 0<padicValNat 2 n := shape ▸ Nat.mul_pos (by positivity) odd.pos
  apply certificate.trans (dvd_trans _ (seed_dvd h pos))
  have vodd := odd.of_dvd_nat (Nat.div_dvd_of_dvd div)
  have eq : 2^t*u=(2^t*d)*(u/d) := by rw [Nat.mul_assoc,Nat.mul_div_cancel' div]
  rw [shape,eq,pow_mul 2 (2^t*d) (u/d)]
  simpa using vodd.nat_add_dvd_pow_add_pow (2^(2^t*d)) 1

/-- Modular residues are evaluated by repeated squaring in the residue ring. -/
private theorem power_seed {p e : ℕ} (z : (2:ZMod p)^e+1=0) : p ∣ 2^e+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using z

-- Lucas certificates share prime factors across all the divisor chains.
private theorem prime_2 : Nat.Prime 2 := by decide +kernel
private theorem prime_3 : Nat.Prime 3 := by decide +kernel
private theorem prime_5 : Nat.Prime 5 := by decide +kernel
private theorem prime_7 : Nat.Prime 7 := by decide +kernel
private theorem prime_11 : Nat.Prime 11 := by decide +kernel
private theorem prime_13 : Nat.Prime 13 := by decide +kernel
private theorem prime_17 : Nat.Prime 17 := by decide +kernel
private theorem prime_19 : Nat.Prime 19 := by decide +kernel
private theorem prime_23 : Nat.Prime 23 := by decide +kernel
private theorem prime_29 : Nat.Prime 29 := by decide +kernel
private theorem prime_31 : Nat.Prime 31 := by decide +kernel
private theorem prime_37 : Nat.Prime 37 := by decide +kernel
private theorem prime_41 : Nat.Prime 41 := by decide +kernel
private theorem prime_43 : Nat.Prime 43 := by decide +kernel
private theorem prime_47 : Nat.Prime 47 := by decide +kernel
private theorem prime_53 : Nat.Prime 53 := by decide +kernel
private theorem prime_59 : Nat.Prime 59 := by decide +kernel
private theorem prime_67 : Nat.Prime 67 := by decide +kernel
private theorem prime_71 : Nat.Prime 71 := by decide +kernel
private theorem prime_73 : Nat.Prime 73 := by decide +kernel
private theorem prime_79 : Nat.Prime 79 := by decide +kernel
private theorem prime_83 : Nat.Prime 83 := by decide +kernel
private theorem prime_97 : Nat.Prime 97 := by decide +kernel
private theorem prime_103 : Nat.Prime 103 := by decide +kernel
private theorem prime_107 : Nat.Prime 107 := by decide +kernel
private theorem prime_109 : Nat.Prime 109 := by decide +kernel
private theorem prime_127 : Nat.Prime 127 := by decide +kernel
private theorem prime_149 : Nat.Prime 149 := by decide +kernel
private theorem prime_157 : Nat.Prime 157 := by decide +kernel
private theorem prime_163 : Nat.Prime 163 := by decide +kernel
private theorem prime_167 : Nat.Prime 167 := by decide +kernel
private theorem prime_179 : Nat.Prime 179 := by decide +kernel
private theorem prime_227 : Nat.Prime 227 := by decide +kernel
private theorem prime_229 : Nat.Prime 229 := by decide +kernel
private theorem prime_233 : Nat.Prime 233 := by decide +kernel
private theorem prime_241 : Nat.Prime 241 := by decide +kernel
private theorem prime_257 : Nat.Prime 257 := by decide +kernel
private theorem prime_263 : Nat.Prime 263 := by decide +kernel
private theorem prime_269 : Nat.Prime 269 := by decide +kernel
private theorem prime_311 : Nat.Prime 311 := by decide +kernel
private theorem prime_313 : Nat.Prime 313 := by decide +kernel
private theorem prime_331 : Nat.Prime 331 := by decide +kernel
private theorem prime_419 : Nat.Prime 419 := by decide +kernel
private theorem prime_491 : Nat.Prime 491 := by decide +kernel
private theorem prime_499 : Nat.Prime 499 := by decide +kernel
private theorem prime_569 : Nat.Prime 569 := by decide +kernel
private theorem prime_571 : Nat.Prime 571 := by decide +kernel
private theorem prime_577 : Nat.Prime 577 := by decide +kernel
private theorem prime_587 : Nat.Prime 587 := by decide +kernel
private theorem prime_647 : Nat.Prime 647 := by decide +kernel
private theorem prime_661 : Nat.Prime 661 := by decide +kernel
private theorem prime_739 : Nat.Prime 739 := by decide +kernel
private theorem prime_761 : Nat.Prime 761 := by decide +kernel
private theorem prime_769 : Nat.Prime 769 := by decide +kernel
private theorem prime_839 : Nat.Prime 839 := by decide +kernel
private theorem prime_883 : Nat.Prime 883 := by decide +kernel
private theorem prime_929 : Nat.Prime 929 := by decide +kernel
private theorem prime_967 : Nat.Prime 967 := by decide +kernel
private theorem prime_991 : Nat.Prime 991 := by decide +kernel

private theorem prime_1013 : Nat.Prime 1013 := by
  apply lucas_primality 1013 (3:ZMod 1013)
  · change (3:ZMod 1013)^1012=1
    reduce_mod_char
  intro r hr hd
  rw [show 1013-1=(2^2)*(11^1)*(23^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1013)^506≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1013)^92≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1013)^44≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1033 : Nat.Prime 1033 := by
  apply lucas_primality 1033 (5:ZMod 1033)
  · change (5:ZMod 1033)^1032=1
    reduce_mod_char
  intro r hr hd
  rw [show 1033-1=(2^3)*(3^1)*(43^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1033)^516≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1033)^344≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_43).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1033)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1123 : Nat.Prime 1123 := by
  apply lucas_primality 1123 (2:ZMod 1123)
  · change (2:ZMod 1123)^1122=1
    reduce_mod_char
  intro r hr hd
  rw [show 1123-1=(2^1)*(3^1)*(11^1)*(17^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1123)^561≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1123)^374≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1123)^102≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1123)^66≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1259 : Nat.Prime 1259 := by
  apply lucas_primality 1259 (2:ZMod 1259)
  · change (2:ZMod 1259)^1258=1
    reduce_mod_char
  intro r hr hd
  rw [show 1259-1=(2^1)*(17^1)*(37^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1259)^629≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1259)^74≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1259)^34≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1429 : Nat.Prime 1429 := by
  apply lucas_primality 1429 (6:ZMod 1429)
  · change (6:ZMod 1429)^1428=1
    reduce_mod_char
  intro r hr hd
  rw [show 1429-1=(2^2)*(3^1)*(7^1)*(17^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1429)^714≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1429)^476≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1429)^204≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1429)^84≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1481 : Nat.Prime 1481 := by
  apply lucas_primality 1481 (3:ZMod 1481)
  · change (3:ZMod 1481)^1480=1
    reduce_mod_char
  intro r hr hd
  rw [show 1481-1=(2^3)*(5^1)*(37^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1481)^740≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1481)^296≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1481)^40≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1789 : Nat.Prime 1789 := by
  apply lucas_primality 1789 (6:ZMod 1789)
  · change (6:ZMod 1789)^1788=1
    reduce_mod_char
  intro r hr hd
  rw [show 1789-1=(2^2)*(3^1)*(149^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1789)^894≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1789)^596≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_149).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1789)^12≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1879 : Nat.Prime 1879 := by
  apply lucas_primality 1879 (6:ZMod 1879)
  · change (6:ZMod 1879)^1878=1
    reduce_mod_char
  intro r hr hd
  rw [show 1879-1=(2^1)*(3^1)*(313^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1879)^939≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1879)^626≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_313).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1879)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1987 : Nat.Prime 1987 := by
  apply lucas_primality 1987 (2:ZMod 1987)
  · change (2:ZMod 1987)^1986=1
    reduce_mod_char
  intro r hr hd
  rw [show 1987-1=(2^1)*(3^1)*(331^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1987)^993≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1987)^662≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_331).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1987)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2017 : Nat.Prime 2017 := by
  apply lucas_primality 2017 (5:ZMod 2017)
  · change (5:ZMod 2017)^2016=1
    reduce_mod_char
  intro r hr hd
  rw [show 2017-1=(2^5)*(3^2)*(7^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2017)^1008≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2017)^672≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2017)^288≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2113 : Nat.Prime 2113 := by
  apply lucas_primality 2113 (5:ZMod 2113)
  · change (5:ZMod 2113)^2112=1
    reduce_mod_char
  intro r hr hd
  rw [show 2113-1=(2^6)*(3^1)*(11^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2113)^1056≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2113)^704≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2113)^192≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2927 : Nat.Prime 2927 := by
  apply lucas_primality 2927 (5:ZMod 2927)
  · change (5:ZMod 2927)^2926=1
    reduce_mod_char
  intro r hr hd
  rw [show 2927-1=(2^1)*(7^1)*(11^1)*(19^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2927)^1463≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2927)^418≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2927)^266≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2927)^154≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4051 : Nat.Prime 4051 := by
  apply lucas_primality 4051 (10:ZMod 4051)
  · change (10:ZMod 4051)^4050=1
    reduce_mod_char
  intro r hr hd
  rw [show 4051-1=(2^1)*(3^4)*(5^2) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 4051)^2025≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 4051)^1350≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 4051)^810≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4567 : Nat.Prime 4567 := by
  apply lucas_primality 4567 (3:ZMod 4567)
  · change (3:ZMod 4567)^4566=1
    reduce_mod_char
  intro r hr hd
  rw [show 4567-1=(2^1)*(3^1)*(761^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4567)^2283≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4567)^1522≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_761).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4567)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5441 : Nat.Prime 5441 := by
  apply lucas_primality 5441 (3:ZMod 5441)
  · change (3:ZMod 5441)^5440=1
    reduce_mod_char
  intro r hr hd
  rw [show 5441-1=(2^6)*(5^1)*(17^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5441)^2720≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5441)^1088≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5441)^320≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5869 : Nat.Prime 5869 := by
  apply lucas_primality 5869 (2:ZMod 5869)
  · change (2:ZMod 5869)^5868=1
    reduce_mod_char
  intro r hr hd
  rw [show 5869-1=(2^2)*(3^2)*(163^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5869)^2934≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5869)^1956≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_163).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5869)^36≠1
    reduce_mod_char
    all_goals decide

private theorem prime_8069 : Nat.Prime 8069 := by
  apply lucas_primality 8069 (2:ZMod 8069)
  · change (2:ZMod 8069)^8068=1
    reduce_mod_char
  intro r hr hd
  rw [show 8069-1=(2^2)*(2017^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 8069)^4034≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2017).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 8069)^4≠1
    reduce_mod_char
    all_goals decide

private theorem prime_8831 : Nat.Prime 8831 := by
  apply lucas_primality 8831 (7:ZMod 8831)
  · change (7:ZMod 8831)^8830=1
    reduce_mod_char
  intro r hr hd
  rw [show 8831-1=(2^1)*(5^1)*(883^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 8831)^4415≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 8831)^1766≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_883).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 8831)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_9133 : Nat.Prime 9133 := by
  apply lucas_primality 9133 (6:ZMod 9133)
  · change (6:ZMod 9133)^9132=1
    reduce_mod_char
  intro r hr hd
  rw [show 9133-1=(2^2)*(3^1)*(761^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 9133)^4566≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 9133)^3044≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_761).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 9133)^12≠1
    reduce_mod_char
    all_goals decide

private theorem prime_10331 : Nat.Prime 10331 := by
  apply lucas_primality 10331 (2:ZMod 10331)
  · change (2:ZMod 10331)^10330=1
    reduce_mod_char
  intro r hr hd
  rw [show 10331-1=(2^1)*(5^1)*(1033^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10331)^5165≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10331)^2066≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1033).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10331)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_16139 : Nat.Prime 16139 := by
  apply lucas_primality 16139 (2:ZMod 16139)
  · change (2:ZMod 16139)^16138=1
    reduce_mod_char
  intro r hr hd
  rw [show 16139-1=(2^1)*(8069^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 16139)^8069≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_8069).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 16139)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_19891 : Nat.Prime 19891 := by
  apply lucas_primality 19891 (2:ZMod 19891)
  · change (2:ZMod 19891)^19890=1
    reduce_mod_char
  intro r hr hd
  rw [show 19891-1=(2^1)*(3^2)*(5^1)*(13^1)*(17^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 19891)^9945≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 19891)^6630≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 19891)^3978≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 19891)^1530≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 19891)^1170≠1
    reduce_mod_char
    all_goals decide

private theorem prime_20663 : Nat.Prime 20663 := by
  apply lucas_primality 20663 (5:ZMod 20663)
  · change (5:ZMod 20663)^20662=1
    reduce_mod_char
  intro r hr hd
  rw [show 20663-1=(2^1)*(10331^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 20663)^10331≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_10331).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 20663)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_21803 : Nat.Prime 21803 := by
  apply lucas_primality 21803 (2:ZMod 21803)
  · change (2:ZMod 21803)^21802=1
    reduce_mod_char
  intro r hr hd
  rw [show 21803-1=(2^1)*(11^1)*(991^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 21803)^10901≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 21803)^1982≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_991).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 21803)^22≠1
    reduce_mod_char
    all_goals decide

private theorem prime_23417 : Nat.Prime 23417 := by
  apply lucas_primality 23417 (3:ZMod 23417)
  · change (3:ZMod 23417)^23416=1
    reduce_mod_char
  intro r hr hd
  rw [show 23417-1=(2^3)*(2927^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 23417)^11708≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2927).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 23417)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_24551 : Nat.Prime 24551 := by
  apply lucas_primality 24551 (7:ZMod 24551)
  · change (7:ZMod 24551)^24550=1
    reduce_mod_char
  intro r hr hd
  rw [show 24551-1=(2^1)*(5^2)*(491^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 24551)^12275≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 24551)^4910≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_491).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 24551)^50≠1
    reduce_mod_char
    all_goals decide

private theorem prime_25127 : Nat.Prime 25127 := by
  apply lucas_primality 25127 (5:ZMod 25127)
  · change (5:ZMod 25127)^25126=1
    reduce_mod_char
  intro r hr hd
  rw [show 25127-1=(2^1)*(17^1)*(739^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 25127)^12563≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 25127)^1478≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_739).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 25127)^34≠1
    reduce_mod_char
    all_goals decide

private theorem prime_40013 : Nat.Prime 40013 := by
  apply lucas_primality 40013 (2:ZMod 40013)
  · change (2:ZMod 40013)^40012=1
    reduce_mod_char
  intro r hr hd
  rw [show 40013-1=(2^2)*(7^1)*(1429^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 40013)^20006≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 40013)^5716≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1429).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 40013)^28≠1
    reduce_mod_char
    all_goals decide

private theorem prime_49103 : Nat.Prime 49103 := by
  apply lucas_primality 49103 (5:ZMod 49103)
  · change (5:ZMod 49103)^49102=1
    reduce_mod_char
  intro r hr hd
  rw [show 49103-1=(2^1)*(24551^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 49103)^24551≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_24551).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 49103)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_67987 : Nat.Prime 67987 := by
  apply lucas_primality 67987 (2:ZMod 67987)
  · change (2:ZMod 67987)^67986=1
    reduce_mod_char
  intro r hr hd
  rw [show 67987-1=(2^1)*(3^3)*(1259^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 67987)^33993≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 67987)^22662≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1259).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 67987)^54≠1
    reduce_mod_char
    all_goals decide

private theorem prime_73063 : Nat.Prime 73063 := by
  apply lucas_primality 73063 (3:ZMod 73063)
  · change (3:ZMod 73063)^73062=1
    reduce_mod_char
  intro r hr hd
  rw [show 73063-1=(2^1)*(3^4)*(11^1)*(41^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 73063)^36531≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 73063)^24354≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 73063)^6642≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_41).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 73063)^1782≠1
    reduce_mod_char
    all_goals decide

private theorem prime_153353 : Nat.Prime 153353 := by
  apply lucas_primality 153353 (3:ZMod 153353)
  · change (3:ZMod 153353)^153352=1
    reduce_mod_char
  intro r hr hd
  rw [show 153353-1=(2^3)*(29^1)*(661^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 153353)^76676≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 153353)^5288≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_661).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 153353)^232≠1
    reduce_mod_char
    all_goals decide

private theorem prime_174019 : Nat.Prime 174019 := by
  apply lucas_primality 174019 (2:ZMod 174019)
  · change (2:ZMod 174019)^174018=1
    reduce_mod_char
  intro r hr hd
  rw [show 174019-1=(2^1)*(3^1)*(13^1)*(23^1)*(97^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 174019)^87009≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 174019)^58006≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 174019)^13386≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 174019)^7566≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_97).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 174019)^1794≠1
    reduce_mod_char
    all_goals decide

private theorem prime_250361 : Nat.Prime 250361 := by
  apply lucas_primality 250361 (6:ZMod 250361)
  · change (6:ZMod 250361)^250360=1
    reduce_mod_char
  intro r hr hd
  rw [show 250361-1=(2^3)*(5^1)*(11^1)*(569^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 250361)^125180≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 250361)^50072≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 250361)^22760≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_569).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 250361)^440≠1
    reduce_mod_char
    all_goals decide

private theorem prime_305243 : Nat.Prime 305243 := by
  apply lucas_primality 305243 (2:ZMod 305243)
  · change (2:ZMod 305243)^305242=1
    reduce_mod_char
  intro r hr hd
  rw [show 305243-1=(2^1)*(7^1)*(21803^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 305243)^152621≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 305243)^43606≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_21803).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 305243)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_438377 : Nat.Prime 438377 := by
  apply lucas_primality 438377 (3:ZMod 438377)
  · change (3:ZMod 438377)^438376=1
    reduce_mod_char
  intro r hr hd
  rw [show 438377-1=(2^3)*(37^1)*(1481^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 438377)^219188≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 438377)^11848≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1481).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 438377)^296≠1
    reduce_mod_char
    all_goals decide

private theorem prime_500723 : Nat.Prime 500723 := by
  apply lucas_primality 500723 (2:ZMod 500723)
  · change (2:ZMod 500723)^500722=1
    reduce_mod_char
  intro r hr hd
  rw [show 500723-1=(2^1)*(250361^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 500723)^250361≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_250361).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 500723)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_909173 : Nat.Prime 909173 := by
  apply lucas_primality 909173 (2:ZMod 909173)
  · change (2:ZMod 909173)^909172=1
    reduce_mod_char
  intro r hr hd
  rw [show 909173-1=(2^2)*(11^1)*(20663^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 909173)^454586≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 909173)^82652≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_20663).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 909173)^44≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1660229 : Nat.Prime 1660229 := by
  apply lucas_primality 1660229 (2:ZMod 1660229)
  · change (2:ZMod 1660229)^1660228=1
    reduce_mod_char
  intro r hr hd
  rw [show 1660229-1=(2^2)*(47^1)*(8831^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1660229)^830114≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_47).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1660229)^35324≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_8831).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1660229)^188≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1826689 : Nat.Prime 1826689 := by
  apply lucas_primality 1826689 (11:ZMod 1826689)
  · change (11:ZMod 1826689)^1826688=1
    reduce_mod_char
  intro r hr hd
  rw [show 1826689-1=(2^7)*(3^1)*(67^1)*(71^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1826689)^913344≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1826689)^608896≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_67).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1826689)^27264≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_71).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1826689)^25728≠1
    reduce_mod_char
    all_goals decide

private theorem prime_25737011 : Nat.Prime 25737011 := by
  apply lucas_primality 25737011 (2:ZMod 25737011)
  · change (2:ZMod 25737011)^25737010=1
    reduce_mod_char
  intro r hr hd
  rw [show 25737011-1=(2^1)*(5^1)*(13^2)*(97^1)*(157^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 25737011)^12868505≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 25737011)^5147402≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 25737011)^1979770≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_97).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 25737011)^265330≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_157).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 25737011)^163930≠1
    reduce_mod_char
    all_goals decide

private theorem prime_34571233 : Nat.Prime 34571233 := by
  apply lucas_primality 34571233 (5:ZMod 34571233)
  · change (5:ZMod 34571233)^34571232=1
    reduce_mod_char
  intro r hr hd
  rw [show 34571233-1=(2^5)*(3^3)*(40013^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 34571233)^17285616≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 34571233)^11523744≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_40013).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 34571233)^864≠1
    reduce_mod_char
    all_goals decide

private theorem prime_35884601 : Nat.Prime 35884601 := by
  apply lucas_primality 35884601 (3:ZMod 35884601)
  · change (3:ZMod 35884601)^35884600=1
    reduce_mod_char
  intro r hr hd
  rw [show 35884601-1=(2^3)*(5^2)*(23^1)*(29^1)*(269^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35884601)^17942300≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35884601)^7176920≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35884601)^1560200≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35884601)^1237400≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_269).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35884601)^133400≠1
    reduce_mod_char
    all_goals decide

private theorem prime_40187159 : Nat.Prime 40187159 := by
  apply lucas_primality 40187159 (11:ZMod 40187159)
  · change (11:ZMod 40187159)^40187158=1
    reduce_mod_char
  intro r hr hd
  rw [show 40187159-1=(2^1)*(11^1)*(1826689^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 40187159)^20093579≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 40187159)^3653378≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1826689).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 40187159)^22≠1
    reduce_mod_char
    all_goals decide

private theorem prime_49488809 : Nat.Prime 49488809 := by
  apply lucas_primality 49488809 (3:ZMod 49488809)
  · change (3:ZMod 49488809)^49488808=1
    reduce_mod_char
  intro r hr hd
  rw [show 49488809-1=(2^3)*(311^1)*(19891^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 49488809)^24744404≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_311).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 49488809)^159128≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19891).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 49488809)^2488≠1
    reduce_mod_char
    all_goals decide

private theorem prime_76370533 : Nat.Prime 76370533 := by
  apply lucas_primality 76370533 (5:ZMod 76370533)
  · change (5:ZMod 76370533)^76370532=1
    reduce_mod_char
  intro r hr hd
  rw [show 76370533-1=(2^2)*(3^1)*(7^1)*(909173^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 76370533)^38185266≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 76370533)^25456844≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 76370533)^10910076≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_909173).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 76370533)^84≠1
    reduce_mod_char
    all_goals decide

private theorem prime_81788929 : Nat.Prime 81788929 := by
  apply lucas_primality 81788929 (7:ZMod 81788929)
  · change (7:ZMod 81788929)^81788928=1
    reduce_mod_char
  intro r hr hd
  rw [show 81788929-1=(2^21)*(3^1)*(13^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 81788929)^40894464≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 81788929)^27262976≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 81788929)^6291456≠1
    reduce_mod_char
    all_goals decide

private theorem prime_126539573 : Nat.Prime 126539573 := by
  apply lucas_primality 126539573 (2:ZMod 126539573)
  · change (2:ZMod 126539573)^126539572=1
    reduce_mod_char
  intro r hr hd
  rw [show 126539573-1=(2^2)*(1259^1)*(25127^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 126539573)^63269786≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1259).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 126539573)^100508≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_25127).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 126539573)^5036≠1
    reduce_mod_char
    all_goals decide

private theorem prime_163577857 : Nat.Prime 163577857 := by
  apply lucas_primality 163577857 (23:ZMod 163577857)
  · change (23:ZMod 163577857)^163577856=1
    reduce_mod_char
  intro r hr hd
  rw [show 163577857-1=(2^22)*(3^1)*(13^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (23:ZMod 163577857)^81788928≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (23:ZMod 163577857)^54525952≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (23:ZMod 163577857)^12582912≠1
    reduce_mod_char
    all_goals decide

private theorem prime_178261913 : Nat.Prime 178261913 := by
  apply lucas_primality 178261913 (3:ZMod 178261913)
  · change (3:ZMod 178261913)^178261912=1
    reduce_mod_char
  intro r hr hd
  rw [show 178261913-1=(2^3)*(73^1)*(305243^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 178261913)^89130956≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_73).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 178261913)^2441944≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_305243).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 178261913)^584≠1
    reduce_mod_char
    all_goals decide

private theorem prime_260395937 : Nat.Prime 260395937 := by
  apply lucas_primality 260395937 (3:ZMod 260395937)
  · change (3:ZMod 260395937)^260395936=1
    reduce_mod_char
  intro r hr hd
  rw [show 260395937-1=(2^5)*(17^2)*(37^1)*(761^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 260395937)^130197968≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 260395937)^15317408≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 260395937)^7037728≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_761).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 260395937)^342176≠1
    reduce_mod_char
    all_goals decide

private theorem prime_645922817 : Nat.Prime 645922817 := by
  apply lucas_primality 645922817 (3:ZMod 645922817)
  · change (3:ZMod 645922817)^645922816=1
    reduce_mod_char
  intro r hr hd
  rw [show 645922817-1=(2^23)*(7^1)*(11^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 645922817)^322961408≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 645922817)^92274688≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 645922817)^58720256≠1
    reduce_mod_char
    all_goals decide

private theorem prime_713047651 : Nat.Prime 713047651 := by
  apply lucas_primality 713047651 (3:ZMod 713047651)
  · change (3:ZMod 713047651)^713047650=1
    reduce_mod_char
  intro r hr hd
  rw [show 713047651-1=(2^1)*(3^1)*(5^2)*(7^1)*(29^1)*(23417^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713047651)^356523825≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713047651)^237682550≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713047651)^142609530≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713047651)^101863950≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713047651)^24587850≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23417).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713047651)^30450≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1389798593 : Nat.Prime 1389798593 := by
  apply lucas_primality 1389798593 (3:ZMod 1389798593)
  · change (3:ZMod 1389798593)^1389798592=1
    reduce_mod_char
  intro r hr hd
  rw [show 1389798593-1=(2^6)*(7^1)*(13^1)*(127^1)*(1879^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1389798593)^694899296≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1389798593)^198542656≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1389798593)^106907584≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_127).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1389798593)^10943296≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1879).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1389798593)^739648≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2281701377 : Nat.Prime 2281701377 := by
  apply lucas_primality 2281701377 (3:ZMod 2281701377)
  · change (3:ZMod 2281701377)^2281701376=1
    reduce_mod_char
  intro r hr hd
  rw [show 2281701377-1=(2^27)*(17^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2281701377)^1140850688≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2281701377)^134217728≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2344615937 : Nat.Prime 2344615937 := by
  apply lucas_primality 2344615937 (3:ZMod 2344615937)
  · change (3:ZMod 2344615937)^2344615936=1
    reduce_mod_char
  intro r hr hd
  rw [show 2344615937-1=(2^22)*(13^1)*(43^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2344615937)^1172307968≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2344615937)^180355072≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_43).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2344615937)^54525952≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3489660929 : Nat.Prime 3489660929 := by
  apply lucas_primality 3489660929 (3:ZMod 3489660929)
  · change (3:ZMod 3489660929)^3489660928=1
    reduce_mod_char
  intro r hr hd
  rw [show 3489660929-1=(2^28)*(13^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3489660929)^1744830464≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3489660929)^268435456≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5788139521 : Nat.Prime 5788139521 := by
  apply lucas_primality 5788139521 (11:ZMod 5788139521)
  · change (11:ZMod 5788139521)^5788139520=1
    reduce_mod_char
  intro r hr hd
  rw [show 5788139521-1=(2^24)*(3^1)*(5^1)*(23^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 5788139521)^2894069760≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 5788139521)^1929379840≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 5788139521)^1157627904≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 5788139521)^251658240≠1
    reduce_mod_char
    all_goals decide

private theorem prime_7776239617 : Nat.Prime 7776239617 := by
  apply lucas_primality 7776239617 (5:ZMod 7776239617)
  · change (5:ZMod 7776239617)^7776239616=1
    reduce_mod_char
  intro r hr hd
  rw [show 7776239617-1=(2^23)*(3^2)*(103^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 7776239617)^3888119808≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 7776239617)^2592079872≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_103).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 7776239617)^75497472≠1
    reduce_mod_char
    all_goals decide

private theorem prime_9374253731 : Nat.Prime 9374253731 := by
  apply lucas_primality 9374253731 (2:ZMod 9374253731)
  · change (2:ZMod 9374253731)^9374253730=1
    reduce_mod_char
  intro r hr hd
  rw [show 9374253731-1=(2^1)*(5^1)*(17^1)*(1123^1)*(49103^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9374253731)^4687126865≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9374253731)^1874850746≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9374253731)^551426690≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1123).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9374253731)^8347510≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_49103).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9374253731)^190910≠1
    reduce_mod_char
    all_goals decide

private theorem prime_78732174821 : Nat.Prime 78732174821 := by
  apply lucas_primality 78732174821 (3:ZMod 78732174821)
  · change (3:ZMod 78732174821)^78732174820=1
    reduce_mod_char
  intro r hr hd
  rw [show 78732174821-1=(2^2)*(5^1)*(13^1)*(29^1)*(647^1)*(16139^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 78732174821)^39366087410≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 78732174821)^15746434964≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 78732174821)^6056321140≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 78732174821)^2714902580≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_647).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 78732174821)^121688060≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_16139).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 78732174821)^4878380≠1
    reduce_mod_char
    all_goals decide

private theorem prime_108905103361 : Nat.Prime 108905103361 := by
  apply lucas_primality 108905103361 (13:ZMod 108905103361)
  · change (13:ZMod 108905103361)^108905103360=1
    reduce_mod_char
  intro r hr hd
  rw [show 108905103361-1=(2^22)*(3^2)*(5^1)*(577^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 108905103361)^54452551680≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 108905103361)^36301701120≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 108905103361)^21781020672≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_577).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 108905103361)^188743680≠1
    reduce_mod_char
    all_goals decide

private theorem prime_157464349643 : Nat.Prime 157464349643 := by
  apply lucas_primality 157464349643 (2:ZMod 157464349643)
  · change (2:ZMod 157464349643)^157464349642=1
    reduce_mod_char
  intro r hr hd
  rw [show 157464349643-1=(2^1)*(78732174821^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 157464349643)^78732174821≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_78732174821).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 157464349643)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_201704079361 : Nat.Prime 201704079361 := by
  apply lucas_primality 201704079361 (37:ZMod 201704079361)
  · change (37:ZMod 201704079361)^201704079360=1
    reduce_mod_char
  intro r hr hd
  rw [show 201704079361-1=(2^23)*(3^1)*(5^1)*(7^1)*(229^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (37:ZMod 201704079361)^100852039680≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (37:ZMod 201704079361)^67234693120≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (37:ZMod 201704079361)^40340815872≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (37:ZMod 201704079361)^28814868480≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_229).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (37:ZMod 201704079361)^880803840≠1
    reduce_mod_char
    all_goals decide

private theorem prime_242866978817 : Nat.Prime 242866978817 := by
  apply lucas_primality 242866978817 (3:ZMod 242866978817)
  · change (3:ZMod 242866978817)^242866978816=1
    reduce_mod_char
  intro r hr hd
  rw [show 242866978817-1=(2^26)*(7^1)*(11^1)*(47^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 242866978817)^121433489408≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 242866978817)^34695282688≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 242866978817)^22078816256≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_47).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 242866978817)^5167382528≠1
    reduce_mod_char
    all_goals decide

private theorem prime_356134158337 : Nat.Prime 356134158337 := by
  apply lucas_primality 356134158337 (7:ZMod 356134158337)
  · change (7:ZMod 356134158337)^356134158336=1
    reduce_mod_char
  intro r hr hd
  rw [show 356134158337-1=(2^22)*(3^1)*(11^1)*(31^1)*(83^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 356134158337)^178067079168≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 356134158337)^118711386112≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 356134158337)^32375832576≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_31).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 356134158337)^11488198656≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_83).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 356134158337)^4290772992≠1
    reduce_mod_char
    all_goals decide

private theorem prime_603174469633 : Nat.Prime 603174469633 := by
  apply lucas_primality 603174469633 (5:ZMod 603174469633)
  · change (5:ZMod 603174469633)^603174469632=1
    reduce_mod_char
  intro r hr hd
  rw [show 603174469633-1=(2^28)*(3^1)*(7^1)*(107^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 603174469633)^301587234816≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 603174469633)^201058156544≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 603174469633)^86167781376≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_107).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 603174469633)^5637144576≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1231380545537 : Nat.Prime 1231380545537 := by
  apply lucas_primality 1231380545537 (5:ZMod 1231380545537)
  · change (5:ZMod 1231380545537)^1231380545536=1
    reduce_mod_char
  intro r hr hd
  rw [show 1231380545537-1=(2^26)*(59^1)*(311^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1231380545537)^615690272768≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_59).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1231380545537)^20870856704≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_311).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1231380545537)^3959422976≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1825696645121 : Nat.Prime 1825696645121 := by
  apply lucas_primality 1825696645121 (3:ZMod 1825696645121)
  · change (3:ZMod 1825696645121)^1825696645120=1
    reduce_mod_char
  intro r hr hd
  rw [show 1825696645121-1=(2^26)*(5^1)*(5441^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1825696645121)^912848322560≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1825696645121)^365139329024≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5441).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1825696645121)^335544320≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2027224563713 : Nat.Prime 2027224563713 := by
  apply lucas_primality 2027224563713 (3:ZMod 2027224563713)
  · change (3:ZMod 2027224563713)^2027224563712=1
    reduce_mod_char
  intro r hr hd
  rw [show 2027224563713-1=(2^35)*(59^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2027224563713)^1013612281856≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_59).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2027224563713)^34359738368≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4638564679681 : Nat.Prime 4638564679681 := by
  apply lucas_primality 4638564679681 (17:ZMod 4638564679681)
  · change (17:ZMod 4638564679681)^4638564679680=1
    reduce_mod_char
  intro r hr hd
  rw [show 4638564679681-1=(2^35)*(3^3)*(5^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 4638564679681)^2319282339840≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 4638564679681)^1546188226560≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 4638564679681)^927712935936≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5005851492353 : Nat.Prime 5005851492353 := by
  apply lucas_primality 5005851492353 (3:ZMod 5005851492353)
  · change (3:ZMod 5005851492353)^5005851492352=1
    reduce_mod_char
  intro r hr hd
  rw [show 5005851492353-1=(2^26)*(97^1)*(769^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5005851492353)^2502925746176≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_97).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5005851492353)^51606716416≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_769).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5005851492353)^6509559808≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5645801619457 : Nat.Prime 5645801619457 := by
  apply lucas_primality 5645801619457 (7:ZMod 5645801619457)
  · change (7:ZMod 5645801619457)^5645801619456=1
    reduce_mod_char
  intro r hr hd
  rw [show 5645801619457-1=(2^26)*(3^1)*(29^1)*(967^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 5645801619457)^2822900809728≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 5645801619457)^1881933873152≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 5645801619457)^194682814464≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_967).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 5645801619457)^5838471168≠1
    reduce_mod_char
    all_goals decide

private theorem prime_18726057410561 : Nat.Prime 18726057410561 := by
  apply lucas_primality 18726057410561 (3:ZMod 18726057410561)
  · change (3:ZMod 18726057410561)^18726057410560=1
    reduce_mod_char
  intro r hr hd
  rw [show 18726057410561-1=(2^35)*(5^1)*(109^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 18726057410561)^9363028705280≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 18726057410561)^3745211482112≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_109).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 18726057410561)^171798691840≠1
    reduce_mod_char
    all_goals decide

private theorem prime_90881507983361 : Nat.Prime 90881507983361 := by
  apply lucas_primality 90881507983361 (3:ZMod 90881507983361)
  · change (3:ZMod 90881507983361)^90881507983360=1
    reduce_mod_char
  intro r hr hd
  rw [show 90881507983361-1=(2^35)*(5^1)*(23^2) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 90881507983361)^45440753991680≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 90881507983361)^18176301596672≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 90881507983361)^3951369912320≠1
    reduce_mod_char
    all_goals decide

private theorem prime_152110561755137 : Nat.Prime 152110561755137 := by
  apply lucas_primality 152110561755137 (3:ZMod 152110561755137)
  · change (3:ZMod 152110561755137)^152110561755136=1
    reduce_mod_char
  intro r hr hd
  rw [show 152110561755137-1=(2^35)*(19^1)*(233^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 152110561755137)^76055280877568≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 152110561755137)^8005819039744≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_233).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 152110561755137)^652835028992≠1
    reduce_mod_char
    all_goals decide

private theorem prime_586383294988289 : Nat.Prime 586383294988289 := by
  apply lucas_primality 586383294988289 (3:ZMod 586383294988289)
  · change (3:ZMod 586383294988289)^586383294988288=1
    reduce_mod_char
  intro r hr hd
  rw [show 586383294988289-1=(2^36)*(7^1)*(23^1)*(53^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 586383294988289)^293191647494144≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 586383294988289)^83769042141184≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 586383294988289)^25494925869056≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_53).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 586383294988289)^11063835754496≠1
    reduce_mod_char
    all_goals decide

private theorem prime_713892284071937 : Nat.Prime 713892284071937 := by
  apply lucas_primality 713892284071937 (3:ZMod 713892284071937)
  · change (3:ZMod 713892284071937)^713892284071936=1
    reduce_mod_char
  intro r hr hd
  rw [show 713892284071937-1=(2^35)*(79^1)*(263^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713892284071937)^356946142035968≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_79).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713892284071937)^9036611190784≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_263).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 713892284071937)^2714419331072≠1
    reduce_mod_char
    all_goals decide

private theorem prime_919157361082369 : Nat.Prime 919157361082369 := by
  apply lucas_primality 919157361082369 (7:ZMod 919157361082369)
  · change (7:ZMod 919157361082369)^919157361082368=1
    reduce_mod_char
  intro r hr hd
  rw [show 919157361082369-1=(2^35)*(3^1)*(37^1)*(241^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 919157361082369)^459578680541184≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 919157361082369)^306385787027456≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 919157361082369)^24842090840064≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_241).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 919157361082369)^3813930958848≠1
    reduce_mod_char
    all_goals decide

private theorem exclude_20_7 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬7∣u := by
  intro div
  have d201704079361 : 201704079361∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 201704079361)^7340032+1=0
    reduce_mod_char))
  have d126539573 := next_prime unit rep prime_201704079361 (by decide) d201704079361 prime_126539573 (by decide) (by decide)
  have d167 := next_prime unit rep prime_126539573 (by decide) d126539573 prime_167 (by decide) (by decide)
  exact colliding unit rep prime_167 (by decide) d167 prime_126539573 (by decide) d126539573
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_20_11 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬11∣u := by
  intro div
  have d645922817 : 645922817∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 645922817)^11534336+1=0
    reduce_mod_char))
  have d35884601 := next_prime unit rep prime_645922817 (by decide) d645922817 prime_35884601 (by decide) (by decide)
  have d153353 := next_prime unit rep prime_35884601 (by decide) d35884601 prime_153353 (by decide) (by decide)
  have d419 := next_prime unit rep prime_153353 (by decide) d153353 prime_419 (by decide) (by decide)
  have d13 := next_prime unit rep prime_35884601 (by decide) d35884601 prime_13 (by decide) (by decide)
  exact colliding unit rep prime_419 (by decide) d419 prime_13 (by decide) d13
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_20_13 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬13∣u := by
  intro div
  have d163577857 : 163577857∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 163577857)^13631488+1=0
    reduce_mod_char))
  have d81788929 := next_prime unit rep prime_163577857 (by decide) d163577857 prime_81788929 (by decide) (by decide)
  have d174019 := next_prime unit rep prime_81788929 (by decide) d81788929 prime_174019 (by decide) (by decide)
  exact colliding unit rep prime_174019 (by decide) d174019 prime_81788929 (by decide) d81788929
    (by decide) prime_5 (by decide) (by decide) (by decide)

private theorem exclude_20_15 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬15∣u := by
  intro div
  have d108905103361 : 108905103361∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 108905103361)^15728640+1=0
    reduce_mod_char))
  have d257 := next_prime unit rep prime_108905103361 (by decide) d108905103361 prime_257 (by decide) (by decide)
  have d43 := next_prime unit rep prime_257 (by decide) d257 prime_43 (by decide) (by decide)
  exact colliding unit rep prime_43 (by decide) d43 prime_108905103361 (by decide) d108905103361
    (by decide) prime_11 (by decide) (by decide) (by decide)

private theorem exclude_20_43 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬43∣u := by
  intro div
  have d2344615937 : 2344615937∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 2344615937)^45088768+1=0
    reduce_mod_char))
  have d311 := next_prime unit rep prime_2344615937 (by decide) d2344615937 prime_311 (by decide) (by decide)
  have d13 := next_prime unit rep prime_311 (by decide) d311 prime_13 (by decide) (by decide)
  exact colliding unit rep prime_13 (by decide) d13 prime_2344615937 (by decide) d2344615937
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_20_69 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬69∣u := by
  intro div
  have d5788139521 : 5788139521∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 5788139521)^72351744+1=0
    reduce_mod_char))
  have d499 := next_prime unit rep prime_5788139521 (by decide) d5788139521 prime_499 (by decide) (by decide)
  exact square_impossible rep prime_5 (by decide)
    ((by decide : 5^2∣499+1).trans (component unit rep prime_499 (by decide) d499))

private theorem exclude_20_93 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬93∣u := by
  intro div
  have d356134158337 : 356134158337∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 356134158337)^97517568+1=0
    reduce_mod_char))
  have d1789 := next_prime unit rep prime_356134158337 (by decide) d356134158337 prime_1789 (by decide) (by decide)
  have d179 := next_prime unit rep prime_1789 (by decide) d1789 prime_179 (by decide) (by decide)
  exact colliding unit rep prime_179 (by decide) d179 prime_1789 (by decide) d1789
    (by decide) prime_5 (by decide) (by decide) (by decide)

private theorem exclude_20_103 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^20*u) : ¬103∣u := by
  intro div
  have d7776239617 : 7776239617∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 7776239617)^108003328+1=0
    reduce_mod_char))
  have d839 := next_prime unit rep prime_7776239617 (by decide) d7776239617 prime_839 (by decide) (by decide)
  exact colliding unit rep prime_839 (by decide) d839 prime_7776239617 (by decide) d7776239617
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_24_5 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬5∣u := by
  intro div
  have d1825696645121 : 1825696645121∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 1825696645121)^83886080+1=0
    reduce_mod_char))
  have d2113 := next_prime unit rep prime_1825696645121 (by decide) d1825696645121 prime_2113 (by decide) (by decide)
  exact colliding unit rep prime_2113 (by decide) d2113 prime_1825696645121 (by decide) d1825696645121
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_24_11 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬11∣u := by
  intro div
  have d242866978817 : 242866978817∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 242866978817)^184549376+1=0
    reduce_mod_char))
  have d5869 := next_prime unit rep prime_242866978817 (by decide) d242866978817 prime_5869 (by decide) (by decide)
  have d587 := next_prime unit rep prime_5869 (by decide) d5869 prime_587 (by decide) (by decide)
  exact square_impossible rep prime_7 (by decide)
    ((by decide : 7^2∣587+1).trans (component unit rep prime_587 (by decide) d587))

private theorem exclude_24_13 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬13∣u := by
  intro div
  have d3489660929 : 3489660929∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 3489660929)^218103808+1=0
    reduce_mod_char))
  exact square_impossible rep prime_7 (by decide)
    ((by decide : 7^2∣3489660929+1).trans (component unit rep prime_3489660929 (by decide) d3489660929))

private theorem exclude_24_17 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬17∣u := by
  intro div
  have d2281701377 : 2281701377∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 2281701377)^285212672+1=0
    reduce_mod_char))
  have d34571233 := next_prime unit rep prime_2281701377 (by decide) d2281701377 prime_34571233 (by decide) (by decide)
  have d4051 := next_prime unit rep prime_34571233 (by decide) d34571233 prime_4051 (by decide) (by decide)
  have d1013 := next_prime unit rep prime_4051 (by decide) d4051 prime_1013 (by decide) (by decide)
  exact square_impossible rep prime_13 (by decide)
    ((by decide : 13^2∣1013+1).trans (component unit rep prime_1013 (by decide) d1013))

private theorem exclude_24_59 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬59∣u := by
  intro div
  have d1231380545537 : 1231380545537∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 1231380545537)^989855744+1=0
    reduce_mod_char))
  have d49488809 := next_prime unit rep prime_1231380545537 (by decide) d1231380545537 prime_49488809 (by decide) (by decide)
  have d13 := next_prime unit rep prime_1231380545537 (by decide) d1231380545537 prime_13 (by decide) (by decide)
  exact colliding unit rep prime_49488809 (by decide) d49488809 prime_13 (by decide) d13
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_24_87 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬87∣u := by
  intro div
  have d5645801619457 : 5645801619457∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 5645801619457)^1459617792+1=0
    reduce_mod_char))
  have d13 := next_prime unit rep prime_5645801619457 (by decide) d5645801619457 prime_13 (by decide) (by decide)
  exact colliding unit rep prime_13 (by decide) d13 prime_5645801619457 (by decide) d5645801619457
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_24_97 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬97∣u := by
  intro div
  have d5005851492353 : 5005851492353∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 5005851492353)^1627389952+1=0
    reduce_mod_char))
  have d9374253731 := next_prime unit rep prime_5005851492353 (by decide) d5005851492353 prime_9374253731 (by decide) (by decide)
  have d260395937 := next_prime unit rep prime_9374253731 (by decide) d9374253731 prime_260395937 (by decide) (by decide)
  have d438377 := next_prime unit rep prime_260395937 (by decide) d260395937 prime_438377 (by decide) (by decide)
  have d73063 := next_prime unit rep prime_438377 (by decide) d438377 prime_73063 (by decide) (by decide)
  have d9133 := next_prime unit rep prime_73063 (by decide) d73063 prime_9133 (by decide) (by decide)
  have d4567 := next_prime unit rep prime_9133 (by decide) d9133 prime_4567 (by decide) (by decide)
  have d571 := next_prime unit rep prime_4567 (by decide) d4567 prime_571 (by decide) (by decide)
  exact colliding unit rep prime_571 (by decide) d571 prime_260395937 (by decide) d260395937
    (by decide) prime_11 (by decide) (by decide) (by decide)

private theorem exclude_24_107 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^24*u) : ¬107∣u := by
  intro div
  have d603174469633 : 603174469633∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 603174469633)^1795162112+1=0
    reduce_mod_char))
  have d76370533 := next_prime unit rep prime_603174469633 (by decide) d603174469633 prime_76370533 (by decide) (by decide)
  have d1660229 := next_prime unit rep prime_76370533 (by decide) d76370533 prime_1660229 (by decide) (by decide)
  exact colliding unit rep prime_1660229 (by decide) d1660229 prime_603174469633 (by decide) d603174469633
    (by decide) prime_11 (by decide) (by decide) (by decide)

private theorem exclude_33_7 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬7∣u := by
  intro div
  have d586383294988289 : 586383294988289∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 586383294988289)^60129542144+1=0
    reduce_mod_char))
  have d40187159 := next_prime unit rep prime_586383294988289 (by decide) d586383294988289 prime_40187159 (by decide) (by decide)
  exact colliding unit rep prime_40187159 (by decide) d40187159 prime_586383294988289 (by decide) d586383294988289
    (by decide) prime_5 (by decide) (by decide) (by decide)

private theorem exclude_33_15 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬15∣u := by
  intro div
  have d4638564679681 : 4638564679681∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 4638564679681)^128849018880+1=0
    reduce_mod_char))
  have d500723 := next_prime unit rep prime_4638564679681 (by decide) d4638564679681 prime_500723 (by decide) (by decide)
  have d1987 := next_prime unit rep prime_500723 (by decide) d500723 prime_1987 (by decide) (by decide)
  exact colliding unit rep prime_1987 (by decide) d1987 prime_500723 (by decide) d500723
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_33_19 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬19∣u := by
  intro div
  have d152110561755137 : 152110561755137∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 152110561755137)^163208757248+1=0
    reduce_mod_char))
  have d157464349643 := next_prime unit rep prime_152110561755137 (by decide) d152110561755137 prime_157464349643 (by decide) (by decide)
  exact colliding unit rep prime_157464349643 (by decide) d157464349643 prime_152110561755137 (by decide) d152110561755137
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_33_59 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬59∣u := by
  intro div
  have d2027224563713 : 2027224563713∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 2027224563713)^506806140928+1=0
    reduce_mod_char))
  have d41 := next_prime unit rep prime_2027224563713 (by decide) d2027224563713 prime_41 (by decide) (by decide)
  exact colliding unit rep prime_41 (by decide) d41 prime_2027224563713 (by decide) d2027224563713
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_33_79 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬79∣u := by
  intro div
  have d713892284071937 : 713892284071937∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 713892284071937)^678604832768+1=0
    reduce_mod_char))
  have d1389798593 := next_prime unit rep prime_713892284071937 (by decide) d713892284071937 prime_1389798593 (by decide) (by decide)
  have d25737011 := next_prime unit rep prime_1389798593 (by decide) d1389798593 prime_25737011 (by decide) (by decide)
  have d41 := next_prime unit rep prime_25737011 (by decide) d25737011 prime_41 (by decide) (by decide)
  exact colliding unit rep prime_41 (by decide) d41 prime_25737011 (by decide) d25737011
    (by decide) prime_7 (by decide) (by decide) (by decide)

private theorem exclude_33_109 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬109∣u := by
  intro div
  have d18726057410561 : 18726057410561∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 18726057410561)^936302870528+1=0
    reduce_mod_char))
  have d713047651 := next_prime unit rep prime_18726057410561 (by decide) d18726057410561 prime_713047651 (by decide) (by decide)
  have d178261913 := next_prime unit rep prime_713047651 (by decide) d713047651 prime_178261913 (by decide) (by decide)
  have d67987 := next_prime unit rep prime_178261913 (by decide) d178261913 prime_67987 (by decide) (by decide)
  exact colliding unit rep prime_67987 (by decide) d67987 prime_178261913 (by decide) d178261913
    (by decide) prime_23 (by decide) (by decide) (by decide)

private theorem exclude_33_111 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬111∣u := by
  intro div
  have d919157361082369 : 919157361082369∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 919157361082369)^953482739712+1=0
    reduce_mod_char))
  have d59 := next_prime unit rep prime_919157361082369 (by decide) d919157361082369 prime_59 (by decide) (by decide)
  exact colliding unit rep prime_59 (by decide) d59 prime_919157361082369 (by decide) d919157361082369
    (by decide) prime_5 (by decide) (by decide) (by decide)

private theorem exclude_33_115 {n u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^33*u) : ¬115∣u := by
  intro div
  have d90881507983361 : 90881507983361∣n := seed_forces unit odd shape div (power_seed (by
    change (2:ZMod 90881507983361)^987842478080+1=0
    reduce_mod_char))
  have d227 := next_prime unit rep prime_90881507983361 (by decide) d90881507983361 prime_227 (by decide) (by decide)
  have d19 := next_prime unit rep prime_227 (by decide) d227 prime_19 (by decide) (by decide)
  have d929 := next_prime unit rep prime_90881507983361 (by decide) d90881507983361 prime_929 (by decide) (by decide)
  exact colliding unit rep prime_19 (by decide) d19 prime_929 (by decide) d929
    (by decide) prime_5 (by decide) (by decide) (by decide)

/-- Forbidden divisors of the odd part at three exact 2-adic layers. Each
exclusion forces the square of an ordinary odd prime into the unitary product. -/
theorem forbidden_divisors {n t u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ z, z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n ↔ z=3) (odd : Odd u)
    (shape : padicValNat 2 n=2^t*u) :
    (t=20 → ∀ d ∈ ([7, 11, 13, 15, 43, 69, 93, 103] : List ℕ), ¬d∣u) ∧
    (t=24 → ∀ d ∈ ([5, 11, 13, 17, 59, 87, 97, 107] : List ℕ), ¬d∣u) ∧
    (t=33 → ∀ d ∈ ([7, 15, 19, 59, 79, 109, 111, 115] : List ℕ), ¬d∣u) := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl d mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact exclude_20_7 unit rep odd shape
    · exact exclude_20_11 unit rep odd shape
    · exact exclude_20_13 unit rep odd shape
    · exact exclude_20_15 unit rep odd shape
    · exact exclude_20_43 unit rep odd shape
    · exact exclude_20_69 unit rep odd shape
    · exact exclude_20_93 unit rep odd shape
    · exact exclude_20_103 unit rep odd shape
  · rintro rfl d mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact exclude_24_5 unit rep odd shape
    · exact exclude_24_11 unit rep odd shape
    · exact exclude_24_13 unit rep odd shape
    · exact exclude_24_17 unit rep odd shape
    · exact exclude_24_59 unit rep odd shape
    · exact exclude_24_87 unit rep odd shape
    · exact exclude_24_97 unit rep odd shape
    · exact exclude_24_107 unit rep odd shape
  · rintro rfl d mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact exclude_33_7 unit rep odd shape
    · exact exclude_33_15 unit rep odd shape
    · exact exclude_33_19 unit rep odd shape
    · exact exclude_33_59 unit rep odd shape
    · exact exclude_33_79 unit rep odd shape
    · exact exclude_33_109 unit rep odd shape
    · exact exclude_33_111 unit rep odd shape
    · exact exclude_33_115 unit rep odd shape

/-- Every divisor prime at a pure power of two has the full Fermat order. -/
theorem fermat_prime_order {t q : ℕ} (hq : q.Prime) (hd : q ∣ 2^(2^t)+1) :
    orderOf (2:ZMod q)=2^(t+1) ∧ 2^(t+1)∣q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ntwo : q≠2 := by
    rintro rfl
    have even : 2∣2^(2^t) := dvd_pow (dvd_refl 2) (by positivity)
    omega
  have nodev : ¬q∣2 := fun h => ntwo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have nonzero : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr nodev
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have flip : (2:ZMod q)^(2^t) = -1 := eq_neg_of_add_eq_zero_left hz
  have period : orderOf (2:ZMod q)∣2^(t+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,pow_mul,flip]
    norm_num
  obtain ⟨k,le,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp period
  have exact_k : k=t+1 := by
    by_contra ne
    have kp : k≤t := by omega
    have previous : orderOf (2:ZMod q)∣2^t := eq ▸ pow_dvd_pow 2 kp
    have one := orderOf_dvd_iff_pow_eq_one.mp previous
    rw [one] at hz
    exact nonzero (by simpa only [one_add_one_eq_two] using hz)
  have order := eq.trans (congrArg (2^·) exact_k)
  exact ⟨order,order ▸ ZMod.orderOf_dvd_card_sub_one nonzero⟩


/-- A prime of 2^a+1 has an order whose 2-part is exactly twice
the 2-part of a and whose odd part divides the odd part of a. -/
theorem order_of_seed_prime {q t u : ℕ} (hq : q.Prime) (odd : Odd u)
    (div : q∣2^(2^t*u)+1) :
    ∃ d ∈ u.divisors, orderOf (2:ZMod q)=(2^t*d)*2 := by
  let a := 2^t*u
  let m := orderOf (2:ZMod q)
  let _ : Fact q.Prime := ⟨hq⟩
  have apos : 0<a := Nat.mul_pos (by positivity) odd.pos
  have nq : q≠2 := by
    rintro rfl
    have even : 2∣2^a := dvd_pow (dvd_refl 2) apos.ne'
    change 2∣2^a+1 at div
    omega
  have nz : (2:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff 2 q).not.mpr
    (fun h => nq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  change (2:ZMod q)^a+1=0 at z
  have flip := eq_neg_of_add_eq_zero_left z
  have period : m∣a*2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul,flip]
    norm_num
  have nohalf : ¬m∣a := by
    intro dv
    rw [show (2:ZMod q)^a=1 from orderOf_dvd_iff_pow_eq_one.mp dv] at z
    exact nz (by simpa only [one_add_one_eq_two] using z)
  have pos : 0 < m := Nat.pos_of_dvd_of_pos period (by positivity)
  obtain ⟨k,d,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have dbl : a*2=2^(t+1)*u := by dsimp [a];rw [pow_succ];ring
  rw [eq,dbl] at period
  have twopow := (dvd_mul_right (2^k) d).trans period
  have upper : k≤t+1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
    (((Nat.coprime_two_left.mpr odd).pow_left k).dvd_of_dvd_mul_right twopow)
  have ddiv := (dvd_mul_left d (2^k)).trans period
  have du : d∣u := (((Nat.coprime_two_left.mpr od).symm).pow_right (t+1)).dvd_of_dvd_mul_left ddiv
  have kexact : k=t+1 := by
    by_contra ne
    have smaller : k≤t := by omega
    exact nohalf (eq ▸ Nat.mul_dvd_mul (pow_dvd_pow 2 smaller) du)
  refine ⟨d,Nat.mem_divisors.mpr ⟨du,odd.pos.ne'⟩,?_⟩
  change m=(2^t*d)*2
  rw [eq,kexact,pow_succ]
  ring

/-- The distinct orders occurring in the squarefree seed are indexed exactly
by the divisors of u. Multiple primes may have the same order. -/
theorem exact_order_support {n t u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (ht : 20≤t)
    (odd : Odd u) (shape : padicValNat 2 n=2^t*u) :
    ∀ L : ℕ, (∃ q ∈ (2^(padicValNat 2 n)+1).primeFactors, orderOf (2:ZMod q)=L) ↔
      ∃ d ∈ u.divisors, L=(2^t*d)*2 := by
  intro L
  constructor
  · rintro ⟨q,qmem,eq⟩
    subst L
    obtain ⟨pq,qd,_⟩ := Nat.mem_primeFactors.mp qmem
    rw [shape] at qd
    exact order_of_seed_prime pq odd qd
  · rintro ⟨d,mem,rfl⟩
    obtain ⟨q,hq,dq,order,_⟩ := (tail_layer_orders unit rep ht odd shape).2 d mem
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dq,by positivity⟩,order⟩


/-- The ordinary primes of a unitary-perfect number share one 3-adic budget.
Every successor contributes its full valuation, including valuations above one. -/
theorem three_weight_of_subset {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (five : n.factorization 3=5)
    (s : Finset ℕ) (supp : ∀ q ∈ s, q.Prime ∧ 3<q ∧ q∣n) :
    ∑ q ∈ s, padicValNat 3 (q+1) ≤ 5 := by
  have nz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect unit).1.ne'
  have subset : s ⊆ n.primeFactors := fun q qm =>
    Nat.mem_primeFactors.mpr ⟨(supp q qm).1,(supp q qm).2.2,nz⟩
  have term : ∀ q ∈ s, 3^padicValNat 3 (q+1) ∣ 1+q^n.factorization q := by
    intro q mem
    obtain ⟨hp,large,dn⟩ := supp q mem
    rw [(simple_prime unit rep hp large dn).2,pow_one,Nat.add_comm 1 q]
    exact (padicValNat_dvd_iff_le (by omega : q+1≠0)).mpr (le_refl _)
  have prod := Finset.prod_dvd_prod_of_dvd
    (fun q => 3^padicValNat 3 (q+1)) (fun q => 1+q^n.factorization q) term
  rw [Finset.prod_pow_eq_pow_sum] at prod
  have div := prod.trans (Finset.prod_dvd_prod_of_subset s n.primeFactors
    (fun q => 1+q^n.factorization q) subset)
  rw [unit_product unit] at div
  have dn := ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left div
  rw [Nat.factorization_def n Nat.prime_three] at five
  exact ((padicValNat_dvd_iff_le nz).mp dn).trans five.le

/-- The weighted budget applies to the full seed. -/
theorem seed_three_weight {n t u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (five : n.factorization 3=5)
    (ht : 20≤t) (odd : Odd u) (shape : padicValNat 2 n=2^t*u) :
    ∑ q ∈ (2^(padicValNat 2 n)+1).primeFactors, padicValNat 3 (q+1) ≤ 5 := by
  apply three_weight_of_subset unit rep five
  intro q qm
  obtain ⟨hp,qd,_⟩ := Nat.mem_primeFactors.mp qm
  have pos : 0<padicValNat 2 n := shape ▸ Nat.mul_pos (by positivity) odd.pos
  have p2 : q ≠ 2 := by
    rintro rfl
    have := dvd_pow (dvd_refl 2) pos.ne'
    omega
  have p3 : q ≠ 3 := by
    rintro rfl
    have big : 1048576 ∣ padicValNat 2 n := by
      rw [shape]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ht : 2^20∣2^t) u
    have ev := even_iff_two_dvd.mpr ((by decide : 2∣1048576).trans big)
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    push_cast at z
    rw [show (2:ZMod 3) = -1 by decide,ev.neg_one_pow] at z
    exact (by decide : (1:ZMod 3)+1≠0) z
  exact ⟨hp,by have := hp.two_le;omega,qd.trans (seed_dvd unit pos)⟩


private theorem residue_sign (s : Finset ℕ) (safe : ∀ q ∈ s, q%3 ≠ 0) :
    (∏ q ∈ s, (q:ZMod 3))=(-1 : ZMod 3)^(s.filter (fun q => q%3=2)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s fresh ih =>
    have lower : ∀ q ∈ s, q%3≠0 := fun q h => safe q (Finset.mem_insert_of_mem h)
    have nz := safe a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert fresh,ih lower,Finset.filter_insert]
    by_cases two : a%3=2
    · have z : (a:ZMod 3) = -1 := by
        rw [←ZMod.natCast_mod a 3,two]
        decide
      have outside : a∉s.filter (fun q => q%3=2) := by simp [fresh]
      simp [two,z,Finset.card_insert_of_notMem outside,pow_succ,mul_comm]
    · have one : a%3=1 := by omega
      have z : (a:ZMod 3) = 1 := by rw [←ZMod.natCast_mod a 3,one];decide
      simp [two,z]

/-- Exactly one, three or five distinct seed primes are 2 modulo 3 in
the exponent-five branch. Each contributes a factor of 3 to the unitary sum. -/
theorem three_budget {n t u : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (five : n.factorization 3=5)
    (ht : 20≤t) (odd : Odd u) (shape : padicValNat 2 n=2^t*u) :
    let R := 2^(padicValNat 2 n)+1
    let k := (R.primeFactors.filter (fun q => q%3=2)).card
    k=1 ∨ k=3 ∨ k=5 := by
  let a := padicValNat 2 n
  let R := 2^a+1
  let S := R.primeFactors.filter (fun q => q%3=2)
  change S.card=1 ∨ S.card=3 ∨ S.card=5
  have ha : 0<a := by
    dsimp [a]
    rw [shape]
    exact Nat.mul_pos (by positivity) odd.pos
  have big : 1048576 ∣ a := by
    dsimp [a]
    rw [shape]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ht : 2^20∣2^t) u
  have ev : Even a := even_iff_two_dvd.mpr ((by decide : 2∣1048576).trans big)
  have sf : Squarefree R := squarefree_seed_of_unitary unit rep ha ev
  have rd : R∣n := seed_dvd unit ha
  have oddseed : ¬2∣R := by
    dsimp [R]
    have := dvd_pow (dvd_refl 2) ha.ne'
    omega
  have val : (R:ZMod 3) = -1 := by
    dsimp [R]
    push_cast
    rw [show (2:ZMod 3) = -1 by decide, ev.neg_one_pow]
    decide
  have safe : ∀ q ∈ R.primeFactors, q%3≠0 := by
    intro q mem bad
    have dv := (Nat.dvd_of_mod_eq_zero bad).trans (Nat.dvd_of_mem_primeFactors mem)
    have z := (ZMod.natCast_eq_zero_iff R 3).mpr dv
    rw [val] at z
    exact (by decide : (-1:ZMod 3)≠0) z
  have signs := residue_sign _ safe
  rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sf,val] at signs
  change (-1:ZMod 3)=(-1)^S.card at signs
  have parity : Odd S.card := by
    rcases Nat.even_or_odd S.card with he|ho
    · rw [he.neg_one_pow] at signs
      exact False.elim ((by decide : (-1:ZMod 3)≠1) signs)
    · exact ho
  have subset : S ⊆ n.primeFactors := by
    intro q mem
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1,
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp mem).1).trans rd,
      (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect unit).1.ne'⟩
  have local_dvd : ∀ q ∈ S, 3 ∣ 1+q^n.factorization q := by
    intro q qm
    obtain ⟨rm,modq⟩ := Finset.mem_filter.mp qm
    have hq := Nat.prime_of_mem_primeFactors rm
    have qr := Nat.dvd_of_mem_primeFactors rm
    have nq : q≠2 := fun eq => oddseed (eq ▸ qr)
    have large : 3<q := by have := hq.two_le;omega
    rw [(simple_prime unit rep hq large (qr.trans rd)).2,pow_one]
    omega
  have powers : (3^S.card)∣∏ q ∈ S, (1+q^n.factorization q) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => (3:ℕ)) (fun q => 1+q^n.factorization q) local_dvd)
  have div := powers.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors
    (fun q => 1+q^n.factorization q) subset)
  rw [unit_product unit] at div
  have nz := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect unit).1.ne'
  have den := ((by decide : Nat.Coprime 3 2).pow_left S.card).dvd_of_dvd_mul_left div
  have upper : S.card≤padicValNat 3 n := (padicValNat_dvd_iff_le nz).mp den
  rw [Nat.factorization_def n Nat.prime_three] at five
  obtain ⟨j,hj⟩ := parity
  omega

end OMA.SeedExponent

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max (2^(max 33 B)) (2^C*C),?_⟩
  intro n unit rep three big
  by_cases zero : padicValNat 2 n=0
  · rw [zero]
    exact Nat.zero_le _
  obtain ⟨t,u,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd zero
  have cop : (2^20).Coprime u := (Nat.coprime_two_left.mpr odd).pow_left 20
  have dv : 2^20 ∣ 2^t*u := by rw [←shape,show (2:ℕ)^20=1048576 by decide];exact big
  have high : 20≤t := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
    (cop.dvd_of_dvd_mul_right dv)
  obtain ⟨sf,co⟩ := OMA.SeedExponent.tail_seed unit rep (Nat.pos_of_ne_zero zero) big
  have wt := OMA.SeedExponent.seed_three_weight unit rep three high odd shape
  have bud := OMA.SeedExponent.three_budget unit rep three high odd shape
  have number : ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q%3=2)).card ∈ ([1,3,5] : List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using bud
  by_cases one : u=1
  · subst u
    simp only [Nat.mul_one] at shape
    rw [shape] at sf wt number ⊢
    have tb : t ≤ max 33 B := by
      by_cases large : 33≤t
      · exact (hB n t unit rep three large shape sf
          (fun _ pq dq => OMA.SeedExponent.fermat_prime_order pq dq) wt number).trans (le_max_right _ _)
      · omega
    exact (Nat.pow_le_pow_right (by decide : 0<2) tb).trans (le_max_left _ _)
  · have nontrivial : 1<u := by have := odd.pos;omega
    obtain ⟨count,orders⟩ := OMA.SeedExponent.tail_layer_orders unit rep high odd shape
    obtain ⟨cut20,cut24,cut33⟩ := OMA.SeedExponent.forbidden_divisors unit rep odd shape
    have support := OMA.SeedExponent.exact_order_support unit rep high odd shape
    rw [shape] at sf co count orders support wt number ⊢
    obtain ⟨ti,ui⟩ := hC n t u unit rep three high nontrivial odd shape sf co count orders support wt number
      cut20 cut24 cut33
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ti) ui).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3
