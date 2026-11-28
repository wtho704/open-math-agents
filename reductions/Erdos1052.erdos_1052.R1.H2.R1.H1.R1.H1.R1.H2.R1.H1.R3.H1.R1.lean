import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3
import Mathlib

-- uses note #218295
/-!
The two-root branch of Erdős 1052. Credit to @Masselorc for the independent odd exponent classification and the collision at exponent 27 in desk note 217797, and for the mixed Fermat-index witnesses of notes 218150 and 218295. The verified witness for index nine is used below. The proofs of the order bounds reuse the squarefree cyclotomic argument of @wtho704. The support and its incoming-edge constraints come from the parent reductions.
-/

namespace OMA.TwoRootBalance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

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


/-- The three-adic valuation of an odd primary seed is controlled by its exponent. -/
theorem odd_seed_valuation {a : ℕ} (ha : Odd a) :
    padicValNat 3 (2^a+1) = 1+padicValNat 3 a := by
  simpa [padicValNat.self (by decide : 1<3)] using
    (padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) ha)

theorem even_seed_valuation {a : ℕ} (ha : Even a) : padicValNat 3 (2^a+1)=0 := by
  obtain ⟨u,rfl⟩ := ha
  have h := (show Nat.ModEq 3 (2^2) 1 by decide).pow u
  rw [one_pow, ← pow_mul,two_mul] at h
  change 2^(u+u)%3=1 at h
  exact padicValNat.eq_zero_of_not_dvd (by omega)

/-- Away from the exceptional factor 3, simplicity from balance gives a squarefree seed. -/
theorem squarefree_of_low_valuation {a : ℕ} (pos : 0<a) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a))
    (low : padicValNat 3 (2^a+1) ≤ 1) : Squarefree (2^a+1) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases p2 : p=2
  · subst p; exact odd_seed pos ((dvd_mul_right 2 2).trans hd)
  by_cases p3 : p=3
  · subst p
    have h := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^a+1≠0)).mp
      (show (3:ℕ)^2 ∣ 2^a+1 by simpa [pow_two] using hd)
    omega
  · exact simple_of_balance bal p hp (by have := hp.two_le; omega) hd

theorem two_seed_factors {a : ℕ} (pos : 0<a) (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a).card=2) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a)) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ 3<u ∧ 3<v ∧ u≠v ∧
      2^a+1=3^(padicValNat 3 (2^a+1))*u*v := by
  let x := 2^a+1
  obtain ⟨u,v,ne,pair⟩ := Finset.card_eq_two.mp two
  have U : u ∈ (fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a := by rw [pair]; simp
  have V : v ∈ (fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a := by rw [pair]; simp
  obtain ⟨um,ub⟩ := Finset.mem_filter.mp U
  obtain ⟨vm,vb⟩ := Finset.mem_filter.mp V
  have up := Nat.prime_of_mem_primeFactors um
  have vp := Nat.prime_of_mem_primeFactors vm
  refine ⟨u,v,up,vp,ub,vb,ne,?_⟩
  have nz : x≠0 := by dsimp [x]; positivity
  have one {p : ℕ} (hp : p.Prime) (hb : 3<p) (hm : p∈x.primeFactors) : x.factorization p=1 := by
    have hpos := hp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hm)
    have low : ¬2 ≤ x.factorization p := fun h => simple_of_balance bal p hp hb
      (by simpa [pow_two] using (hp.pow_dvd_iff_le_factorization nz).mpr h)
    omega
  have sub : x.primeFactors ⊆ ({3,u,v}:Finset ℕ) := by
    intro p hp
    by_cases big : 3<p
    · have hm : p∈(fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a := Finset.mem_filter.mpr ⟨hp,big⟩
      rw [pair] at hm
      exact Finset.mem_insert_of_mem hm
    · have h2 : p≠2 := by rintro rfl; exact odd_seed pos (Nat.dvd_of_mem_primeFactors hp)
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      simp [show p=3 by omega]
  change x = 3^(padicValNat 3 x)*u*v
  calc
    x = ∏ p ∈ x.primeFactors, p^x.factorization p := Nat.prod_primeFactors_pow_factorization nz
    _ = ∏ p ∈ ({3,u,v}: Finset ℕ), p^x.factorization p := by
      apply Finset.prod_subset sub
      intro p _ miss
      have h : x.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using miss)
      simp [h]
    _ = _ := by
      rw [Finset.prod_insert (by simp; omega : 3 ∉ ({u,v}:Finset ℕ)), Finset.prod_pair ne,
        Nat.factorization_def x Nat.prime_three, one up ub um,one vp vb vm,pow_one,pow_one,mul_assoc]


theorem at_most_three_divisors {a : ℕ} (ha : Odd a) (three : ¬3∣a)
    (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a).card=2) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a)) : a.divisors.card≤3 := by
  have low : padicValNat 3 (2^a+1)≤1 := by rw [odd_seed_valuation ha,padicValNat.eq_zero_of_not_dvd three]
  have sf := squarefree_of_low_valuation ha.pos bal low
  have h := divisor_count_le_seed_primes (D:=1) (by decide) ha (by simpa using sf)
  simp only [one_mul] at h
  have sub : (2^a+1).primeFactors ⊆ insert 3 ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a) := by
    intro p hp
    by_cases big : 3<p
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp,big⟩)
    · have hn : p≠2 := by rintro rfl; exact odd_seed ha.pos (Nat.dvd_of_mem_primeFactors hp)
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      rw [show p=3 by omega]; exact Finset.mem_insert_self ..
  have cap := Finset.card_le_card sub
  have b := Finset.card_insert_le 3 ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)
  omega

/-- Four visibly distinct divisors occur in any nonsquare composite. -/
theorem prime_or_prime_square {a : ℕ} (ha : 1<a) (lim : a.divisors.card≤3) :
    a.Prime ∨ ∃ p : ℕ, p.Prime ∧ a=p*p := by
  by_cases prime : a.Prime
  · exact Or.inl prime
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd a
  have q2 : 2≤q := by
    by_contra! small
    interval_cases q
    · simp only [Nat.mul_zero] at hq; omega
    · simp only [Nat.mul_one] at hq; exact prime (hq ▸ pp)
  by_cases eq : p=q
  · exact Or.inr ⟨p,pp,by simpa [←eq] using hq⟩
  have p2 := pp.two_le
  have pa : p<a := by rw [hq]; nlinarith
  have qa : q<a := by rw [hq]; nlinarith
  have sub : ({1,p,q,a}:Finset ℕ) ⊆ a.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    rcases hd with rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact ⟨q,hq⟩
    · exact ⟨p,by simpa [Nat.mul_comm] using hq⟩
    · exact dvd_refl _
  have four : ({1,p,q,a}:Finset ℕ).card=4 := by
    simp [Finset.card_insert_of_notMem,ne_of_lt pa,ne_of_lt qa,eq,show 1≠p by omega,show 1≠q by omega,show 1≠a by omega]
  have := Finset.card_le_card sub
  omega

/-- If three divides a large odd exponent, its quotient by three must already be prime. -/
theorem odd_multiple_three {a : ℕ} (ha : Odd a) (large : 27<a) (three : 3∣a)
    (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a).card=2) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a)) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ a=p*3 := by
  obtain ⟨u,hu⟩ := three
  have u9 : 9<u := by omega
  have uodd : Odd u := (Nat.odd_mul.mp (hu ▸ ha)).2
  have no9 : ¬3∣u := by
    rintro ⟨d,hd⟩
    have d3 : 3<d := by omega
    have eq : a=d*3*3 := by omega
    have impossible := three_roots_of_split (d:=d) (r:=3) (s:=3) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (simple_of_balance (eq ▸ bal))
    rw [←eq] at impossible
    omega
  have prime : u.Prime := by
    by_contra notprime
    let p := u.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨v,hv⟩ := Nat.minFac_dvd u
    have odds : Odd p ∧ Odd v := Nat.odd_mul.mp (hv ▸ uodd)
    have p2 := pp.two_le
    have p3 : p≠3 := fun h => no9 (h ▸ (show p∣u from ⟨v,hv⟩))
    have v3 : 3≤v := by
      have vo := Nat.odd_iff.mp odds.2
      by_contra! small
      have : v=1 := by omega
      have eq : u=p := by simpa [this] using hv
      exact notprime (eq ▸ pp)
    have eq : a=p*v*3 := by rw [hu,hv];ring
    have impossible := three_roots_of_split (d:=p) (r:=v) (s:=3) p2 p3 odds.2
      (by decide) v3 (by decide) (simple_of_balance (eq ▸ bal))
    rw [←eq] at impossible
    omega
  exact ⟨u,prime,by omega,by omega⟩

private theorem r17_k9_witnesses :    (2 : Nat)^9 % 7 = 1 ∧ (2 : Nat)^7 % 43 = 42 ∧
    (2 : Nat)^9 % 73 = 1 ∧ (2 : Nat)^73 % 1753 = 1752 ∧
    Nat.Prime 43 ∧ Nat.Prime 1753 ∧ Nat.Prime 877 ∧ Nat.Prime 439 ∧ Nat.Prime 11 ∧
    11 ∣ 43 + 1 ∧ 877 ∣ 1753 + 1 ∧ 439 ∣ 877 + 1 ∧ 11 ∣ 439 + 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide, by decide, by decide, by decide⟩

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
private theorem prime_61 : Nat.Prime 61 := by decide +kernel
private theorem prime_67 : Nat.Prime 67 := by decide +kernel
private theorem prime_71 : Nat.Prime 71 := by decide +kernel
private theorem prime_73 : Nat.Prime 73 := by decide +kernel
private theorem prime_79 : Nat.Prime 79 := by decide +kernel
private theorem prime_83 : Nat.Prime 83 := by decide +kernel
private theorem prime_89 : Nat.Prime 89 := by decide +kernel
private theorem prime_97 : Nat.Prime 97 := by decide +kernel
private theorem prime_103 : Nat.Prime 103 := by decide +kernel
private theorem prime_107 : Nat.Prime 107 := by decide +kernel
private theorem prime_113 : Nat.Prime 113 := by decide +kernel
private theorem prime_127 : Nat.Prime 127 := by decide +kernel
private theorem prime_131 : Nat.Prime 131 := by decide +kernel
private theorem prime_137 : Nat.Prime 137 := by decide +kernel
private theorem prime_139 : Nat.Prime 139 := by decide +kernel
private theorem prime_149 : Nat.Prime 149 := by decide +kernel
private theorem prime_151 : Nat.Prime 151 := by decide +kernel
private theorem prime_163 : Nat.Prime 163 := by decide +kernel
private theorem prime_167 : Nat.Prime 167 := by decide +kernel
private theorem prime_173 : Nat.Prime 173 := by decide +kernel
private theorem prime_179 : Nat.Prime 179 := by decide +kernel
private theorem prime_181 : Nat.Prime 181 := by decide +kernel
private theorem prime_199 : Nat.Prime 199 := by decide +kernel
private theorem prime_211 : Nat.Prime 211 := by decide +kernel
private theorem prime_229 : Nat.Prime 229 := by decide +kernel
private theorem prime_233 : Nat.Prime 233 := by decide +kernel
private theorem prime_241 : Nat.Prime 241 := by decide +kernel
private theorem prime_251 : Nat.Prime 251 := by decide +kernel
private theorem prime_263 : Nat.Prime 263 := by decide +kernel
private theorem prime_271 : Nat.Prime 271 := by decide +kernel
private theorem prime_283 : Nat.Prime 283 := by decide +kernel
private theorem prime_293 : Nat.Prime 293 := by decide +kernel
private theorem prime_307 : Nat.Prime 307 := by decide +kernel
private theorem prime_331 : Nat.Prime 331 := by decide +kernel
private theorem prime_337 : Nat.Prime 337 := by decide +kernel
private theorem prime_349 : Nat.Prime 349 := by decide +kernel
private theorem prime_367 : Nat.Prime 367 := by decide +kernel
private theorem prime_373 : Nat.Prime 373 := by decide +kernel
private theorem prime_379 : Nat.Prime 379 := by decide +kernel
private theorem prime_397 : Nat.Prime 397 := by decide +kernel
private theorem prime_419 : Nat.Prime 419 := by decide +kernel
private theorem prime_421 : Nat.Prime 421 := by decide +kernel
private theorem prime_431 : Nat.Prime 431 := by decide +kernel
private theorem prime_439 : Nat.Prime 439 := by decide +kernel
private theorem prime_443 : Nat.Prime 443 := by decide +kernel
private theorem prime_461 : Nat.Prime 461 := by decide +kernel
private theorem prime_467 : Nat.Prime 467 := by decide +kernel
private theorem prime_479 : Nat.Prime 479 := by decide +kernel
private theorem prime_487 : Nat.Prime 487 := by decide +kernel
private theorem prime_491 : Nat.Prime 491 := by decide +kernel
private theorem prime_499 : Nat.Prime 499 := by decide +kernel
private theorem prime_503 : Nat.Prime 503 := by decide +kernel
private theorem prime_557 : Nat.Prime 557 := by decide +kernel
private theorem prime_571 : Nat.Prime 571 := by decide +kernel
private theorem prime_587 : Nat.Prime 587 := by decide +kernel
private theorem prime_607 : Nat.Prime 607 := by decide +kernel
private theorem prime_617 : Nat.Prime 617 := by decide +kernel
private theorem prime_643 : Nat.Prime 643 := by decide +kernel
private theorem prime_647 : Nat.Prime 647 := by decide +kernel
private theorem prime_659 : Nat.Prime 659 := by decide +kernel
private theorem prime_661 : Nat.Prime 661 := by decide +kernel
private theorem prime_673 : Nat.Prime 673 := by decide +kernel
private theorem prime_677 : Nat.Prime 677 := by decide +kernel
private theorem prime_683 : Nat.Prime 683 := by decide +kernel
private theorem prime_719 : Nat.Prime 719 := by decide +kernel
private theorem prime_743 : Nat.Prime 743 := by decide +kernel
private theorem prime_829 : Nat.Prime 829 := by decide +kernel
private theorem prime_839 : Nat.Prime 839 := by decide +kernel
private theorem prime_877 : Nat.Prime 877 := by decide +kernel
private theorem prime_883 : Nat.Prime 883 := by decide +kernel
private theorem prime_887 : Nat.Prime 887 := by decide +kernel
private theorem prime_911 : Nat.Prime 911 := by decide +kernel
private theorem prime_929 : Nat.Prime 929 := by decide +kernel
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

private theorem prime_1039 : Nat.Prime 1039 := by
  apply lucas_primality 1039 (3:ZMod 1039)
  · change (3:ZMod 1039)^1038=1
    reduce_mod_char
  intro r hr hd
  rw [show 1039-1=(2^1)*(3^1)*(173^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1039)^519≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1039)^346≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_173).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1039)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1049 : Nat.Prime 1049 := by
  apply lucas_primality 1049 (3:ZMod 1049)
  · change (3:ZMod 1049)^1048=1
    reduce_mod_char
  intro r hr hd
  rw [show 1049-1=(2^3)*(131^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1049)^524≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_131).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1049)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1093 : Nat.Prime 1093 := by
  apply lucas_primality 1093 (5:ZMod 1093)
  · change (5:ZMod 1093)^1092=1
    reduce_mod_char
  intro r hr hd
  rw [show 1093-1=(2^2)*(3^1)*(7^1)*(13^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1093)^546≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1093)^364≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1093)^156≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1093)^84≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1097 : Nat.Prime 1097 := by
  apply lucas_primality 1097 (3:ZMod 1097)
  · change (3:ZMod 1097)^1096=1
    reduce_mod_char
  intro r hr hd
  rw [show 1097-1=(2^3)*(137^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1097)^548≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_137).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1097)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1193 : Nat.Prime 1193 := by
  apply lucas_primality 1193 (3:ZMod 1193)
  · change (3:ZMod 1193)^1192=1
    reduce_mod_char
  intro r hr hd
  rw [show 1193-1=(2^3)*(149^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1193)^596≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_149).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1193)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1327 : Nat.Prime 1327 := by
  apply lucas_primality 1327 (3:ZMod 1327)
  · change (3:ZMod 1327)^1326=1
    reduce_mod_char
  intro r hr hd
  rw [show 1327-1=(2^1)*(3^1)*(13^1)*(17^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1327)^663≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1327)^442≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1327)^102≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1327)^78≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1399 : Nat.Prime 1399 := by
  apply lucas_primality 1399 (13:ZMod 1399)
  · change (13:ZMod 1399)^1398=1
    reduce_mod_char
  intro r hr hd
  rw [show 1399-1=(2^1)*(3^1)*(233^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 1399)^699≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 1399)^466≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_233).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 1399)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1499 : Nat.Prime 1499 := by
  apply lucas_primality 1499 (2:ZMod 1499)
  · change (2:ZMod 1499)^1498=1
    reduce_mod_char
  intro r hr hd
  rw [show 1499-1=(2^1)*(7^1)*(107^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1499)^749≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1499)^214≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_107).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1499)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1511 : Nat.Prime 1511 := by
  apply lucas_primality 1511 (11:ZMod 1511)
  · change (11:ZMod 1511)^1510=1
    reduce_mod_char
  intro r hr hd
  rw [show 1511-1=(2^1)*(5^1)*(151^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1511)^755≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1511)^302≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_151).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 1511)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1553 : Nat.Prime 1553 := by
  apply lucas_primality 1553 (3:ZMod 1553)
  · change (3:ZMod 1553)^1552=1
    reduce_mod_char
  intro r hr hd
  rw [show 1553-1=(2^4)*(97^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1553)^776≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_97).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1553)^16≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1559 : Nat.Prime 1559 := by
  apply lucas_primality 1559 (19:ZMod 1559)
  · change (19:ZMod 1559)^1558=1
    reduce_mod_char
  intro r hr hd
  rw [show 1559-1=(2^1)*(19^1)*(41^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 1559)^779≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 1559)^82≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_41).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 1559)^38≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1567 : Nat.Prime 1567 := by
  apply lucas_primality 1567 (3:ZMod 1567)
  · change (3:ZMod 1567)^1566=1
    reduce_mod_char
  intro r hr hd
  rw [show 1567-1=(2^1)*(3^3)*(29^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1567)^783≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1567)^522≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1567)^54≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1579 : Nat.Prime 1579 := by
  apply lucas_primality 1579 (3:ZMod 1579)
  · change (3:ZMod 1579)^1578=1
    reduce_mod_char
  intro r hr hd
  rw [show 1579-1=(2^1)*(3^1)*(263^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1579)^789≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1579)^526≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_263).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1579)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1699 : Nat.Prime 1699 := by
  apply lucas_primality 1699 (3:ZMod 1699)
  · change (3:ZMod 1699)^1698=1
    reduce_mod_char
  intro r hr hd
  rw [show 1699-1=(2^1)*(3^1)*(283^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1699)^849≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1699)^566≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_283).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 1699)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1753 : Nat.Prime 1753 := by
  obtain ⟨_,_,_,_,_,known,_⟩ := r17_k9_witnesses
  exact known

private theorem prime_1759 : Nat.Prime 1759 := by
  apply lucas_primality 1759 (6:ZMod 1759)
  · change (6:ZMod 1759)^1758=1
    reduce_mod_char
  intro r hr hd
  rw [show 1759-1=(2^1)*(3^1)*(293^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1759)^879≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1759)^586≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_293).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1759)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1777 : Nat.Prime 1777 := by
  apply lucas_primality 1777 (5:ZMod 1777)
  · change (5:ZMod 1777)^1776=1
    reduce_mod_char
  intro r hr hd
  rw [show 1777-1=(2^4)*(3^1)*(37^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1777)^888≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1777)^592≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1777)^48≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1811 : Nat.Prime 1811 := by
  apply lucas_primality 1811 (6:ZMod 1811)
  · change (6:ZMod 1811)^1810=1
    reduce_mod_char
  intro r hr hd
  rw [show 1811-1=(2^1)*(5^1)*(181^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1811)^905≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1811)^362≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_181).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 1811)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1823 : Nat.Prime 1823 := by
  apply lucas_primality 1823 (5:ZMod 1823)
  · change (5:ZMod 1823)^1822=1
    reduce_mod_char
  intro r hr hd
  rw [show 1823-1=(2^1)*(911^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1823)^911≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_911).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 1823)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_1949 : Nat.Prime 1949 := by
  apply lucas_primality 1949 (2:ZMod 1949)
  · change (2:ZMod 1949)^1948=1
    reduce_mod_char
  intro r hr hd
  rw [show 1949-1=(2^2)*(487^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1949)^974≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_487).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 1949)^4≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2003 : Nat.Prime 2003 := by
  apply lucas_primality 2003 (5:ZMod 2003)
  · change (5:ZMod 2003)^2002=1
    reduce_mod_char
  intro r hr hd
  rw [show 2003-1=(2^1)*(7^1)*(11^1)*(13^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2003)^1001≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2003)^286≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2003)^182≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2003)^154≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2011 : Nat.Prime 2011 := by
  apply lucas_primality 2011 (3:ZMod 2011)
  · change (3:ZMod 2011)^2010=1
    reduce_mod_char
  intro r hr hd
  rw [show 2011-1=(2^1)*(3^1)*(5^1)*(67^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2011)^1005≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2011)^670≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2011)^402≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_67).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2011)^30≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2129 : Nat.Prime 2129 := by
  apply lucas_primality 2129 (3:ZMod 2129)
  · change (3:ZMod 2129)^2128=1
    reduce_mod_char
  intro r hr hd
  rw [show 2129-1=(2^4)*(7^1)*(19^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2129)^1064≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2129)^304≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2129)^112≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2179 : Nat.Prime 2179 := by
  apply lucas_primality 2179 (7:ZMod 2179)
  · change (7:ZMod 2179)^2178=1
    reduce_mod_char
  intro r hr hd
  rw [show 2179-1=(2^1)*(3^2)*(11^2) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2179)^1089≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2179)^726≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2179)^198≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2203 : Nat.Prime 2203 := by
  apply lucas_primality 2203 (5:ZMod 2203)
  · change (5:ZMod 2203)^2202=1
    reduce_mod_char
  intro r hr hd
  rw [show 2203-1=(2^1)*(3^1)*(367^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2203)^1101≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2203)^734≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_367).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2203)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2239 : Nat.Prime 2239 := by
  apply lucas_primality 2239 (3:ZMod 2239)
  · change (3:ZMod 2239)^2238=1
    reduce_mod_char
  intro r hr hd
  rw [show 2239-1=(2^1)*(3^1)*(373^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2239)^1119≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2239)^746≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_373).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2239)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2281 : Nat.Prime 2281 := by
  apply lucas_primality 2281 (7:ZMod 2281)
  · change (7:ZMod 2281)^2280=1
    reduce_mod_char
  intro r hr hd
  rw [show 2281-1=(2^3)*(3^1)*(5^1)*(19^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2281)^1140≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2281)^760≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2281)^456≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 2281)^120≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2287 : Nat.Prime 2287 := by
  apply lucas_primality 2287 (19:ZMod 2287)
  · change (19:ZMod 2287)^2286=1
    reduce_mod_char
  intro r hr hd
  rw [show 2287-1=(2^1)*(3^2)*(127^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 2287)^1143≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 2287)^762≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_127).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 2287)^18≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2347 : Nat.Prime 2347 := by
  apply lucas_primality 2347 (3:ZMod 2347)
  · change (3:ZMod 2347)^2346=1
    reduce_mod_char
  intro r hr hd
  rw [show 2347-1=(2^1)*(3^1)*(17^1)*(23^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2347)^1173≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2347)^782≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2347)^138≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2347)^102≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2383 : Nat.Prime 2383 := by
  apply lucas_primality 2383 (5:ZMod 2383)
  · change (5:ZMod 2383)^2382=1
    reduce_mod_char
  intro r hr hd
  rw [show 2383-1=(2^1)*(3^1)*(397^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2383)^1191≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2383)^794≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_397).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2383)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2393 : Nat.Prime 2393 := by
  apply lucas_primality 2393 (3:ZMod 2393)
  · change (3:ZMod 2393)^2392=1
    reduce_mod_char
  intro r hr hd
  rw [show 2393-1=(2^3)*(13^1)*(23^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2393)^1196≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2393)^184≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2393)^104≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2411 : Nat.Prime 2411 := by
  apply lucas_primality 2411 (6:ZMod 2411)
  · change (6:ZMod 2411)^2410=1
    reduce_mod_char
  intro r hr hd
  rw [show 2411-1=(2^1)*(5^1)*(241^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 2411)^1205≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 2411)^482≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_241).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 2411)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2687 : Nat.Prime 2687 := by
  apply lucas_primality 2687 (5:ZMod 2687)
  · change (5:ZMod 2687)^2686=1
    reduce_mod_char
  intro r hr hd
  rw [show 2687-1=(2^1)*(17^1)*(79^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2687)^1343≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2687)^158≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_79).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2687)^34≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2731 : Nat.Prime 2731 := by
  apply lucas_primality 2731 (3:ZMod 2731)
  · change (3:ZMod 2731)^2730=1
    reduce_mod_char
  intro r hr hd
  rw [show 2731-1=(2^1)*(3^1)*(5^1)*(7^1)*(13^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2731)^1365≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2731)^910≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2731)^546≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2731)^390≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2731)^210≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2767 : Nat.Prime 2767 := by
  apply lucas_primality 2767 (3:ZMod 2767)
  · change (3:ZMod 2767)^2766=1
    reduce_mod_char
  intro r hr hd
  rw [show 2767-1=(2^1)*(3^1)*(461^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2767)^1383≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2767)^922≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_461).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2767)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2833 : Nat.Prime 2833 := by
  apply lucas_primality 2833 (5:ZMod 2833)
  · change (5:ZMod 2833)^2832=1
    reduce_mod_char
  intro r hr hd
  rw [show 2833-1=(2^4)*(3^1)*(59^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2833)^1416≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2833)^944≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_59).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2833)^48≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2969 : Nat.Prime 2969 := by
  apply lucas_primality 2969 (3:ZMod 2969)
  · change (3:ZMod 2969)^2968=1
    reduce_mod_char
  intro r hr hd
  rw [show 2969-1=(2^3)*(7^1)*(53^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2969)^1484≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2969)^424≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_53).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 2969)^56≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3019 : Nat.Prime 3019 := by
  apply lucas_primality 3019 (2:ZMod 3019)
  · change (2:ZMod 3019)^3018=1
    reduce_mod_char
  intro r hr hd
  rw [show 3019-1=(2^1)*(3^1)*(503^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 3019)^1509≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 3019)^1006≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_503).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 3019)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3049 : Nat.Prime 3049 := by
  apply lucas_primality 3049 (11:ZMod 3049)
  · change (11:ZMod 3049)^3048=1
    reduce_mod_char
  intro r hr hd
  rw [show 3049-1=(2^3)*(3^1)*(127^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 3049)^1524≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 3049)^1016≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_127).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 3049)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3119 : Nat.Prime 3119 := by
  apply lucas_primality 3119 (7:ZMod 3119)
  · change (7:ZMod 3119)^3118=1
    reduce_mod_char
  intro r hr hd
  rw [show 3119-1=(2^1)*(1559^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3119)^1559≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1559).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3119)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3163 : Nat.Prime 3163 := by
  apply lucas_primality 3163 (3:ZMod 3163)
  · change (3:ZMod 3163)^3162=1
    reduce_mod_char
  intro r hr hd
  rw [show 3163-1=(2^1)*(3^1)*(17^1)*(31^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3163)^1581≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3163)^1054≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3163)^186≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_31).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3163)^102≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3343 : Nat.Prime 3343 := by
  apply lucas_primality 3343 (5:ZMod 3343)
  · change (5:ZMod 3343)^3342=1
    reduce_mod_char
  intro r hr hd
  rw [show 3343-1=(2^1)*(3^1)*(557^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 3343)^1671≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 3343)^1114≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_557).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 3343)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3449 : Nat.Prime 3449 := by
  apply lucas_primality 3449 (3:ZMod 3449)
  · change (3:ZMod 3449)^3448=1
    reduce_mod_char
  intro r hr hd
  rw [show 3449-1=(2^3)*(431^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3449)^1724≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_431).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3449)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3491 : Nat.Prime 3491 := by
  apply lucas_primality 3491 (2:ZMod 3491)
  · change (2:ZMod 3491)^3490=1
    reduce_mod_char
  intro r hr hd
  rw [show 3491-1=(2^1)*(5^1)*(349^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 3491)^1745≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 3491)^698≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_349).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 3491)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3739 : Nat.Prime 3739 := by
  apply lucas_primality 3739 (7:ZMod 3739)
  · change (7:ZMod 3739)^3738=1
    reduce_mod_char
  intro r hr hd
  rw [show 3739-1=(2^1)*(3^1)*(7^1)*(89^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3739)^1869≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3739)^1246≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3739)^534≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_89).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3739)^42≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3833 : Nat.Prime 3833 := by
  apply lucas_primality 3833 (3:ZMod 3833)
  · change (3:ZMod 3833)^3832=1
    reduce_mod_char
  intro r hr hd
  rw [show 3833-1=(2^3)*(479^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3833)^1916≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_479).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 3833)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4153 : Nat.Prime 4153 := by
  apply lucas_primality 4153 (5:ZMod 4153)
  · change (5:ZMod 4153)^4152=1
    reduce_mod_char
  intro r hr hd
  rw [show 4153-1=(2^3)*(3^1)*(173^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4153)^2076≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4153)^1384≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_173).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4153)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4211 : Nat.Prime 4211 := by
  apply lucas_primality 4211 (6:ZMod 4211)
  · change (6:ZMod 4211)^4210=1
    reduce_mod_char
  intro r hr hd
  rw [show 4211-1=(2^1)*(5^1)*(421^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 4211)^2105≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 4211)^842≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_421).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 4211)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4447 : Nat.Prime 4447 := by
  apply lucas_primality 4447 (3:ZMod 4447)
  · change (3:ZMod 4447)^4446=1
    reduce_mod_char
  intro r hr hd
  rw [show 4447-1=(2^1)*(3^2)*(13^1)*(19^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4447)^2223≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4447)^1482≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4447)^342≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 4447)^234≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4513 : Nat.Prime 4513 := by
  apply lucas_primality 4513 (7:ZMod 4513)
  · change (7:ZMod 4513)^4512=1
    reduce_mod_char
  intro r hr hd
  rw [show 4513-1=(2^5)*(3^1)*(47^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 4513)^2256≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 4513)^1504≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_47).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 4513)^96≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4523 : Nat.Prime 4523 := by
  apply lucas_primality 4523 (5:ZMod 4523)
  · change (5:ZMod 4523)^4522=1
    reduce_mod_char
  intro r hr hd
  rw [show 4523-1=(2^1)*(7^1)*(17^1)*(19^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4523)^2261≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4523)^646≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4523)^266≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4523)^238≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4643 : Nat.Prime 4643 := by
  apply lucas_primality 4643 (5:ZMod 4643)
  · change (5:ZMod 4643)^4642=1
    reduce_mod_char
  intro r hr hd
  rw [show 4643-1=(2^1)*(11^1)*(211^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4643)^2321≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4643)^422≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_211).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 4643)^22≠1
    reduce_mod_char
    all_goals decide

private theorem prime_4787 : Nat.Prime 4787 := by
  apply lucas_primality 4787 (2:ZMod 4787)
  · change (2:ZMod 4787)^4786=1
    reduce_mod_char
  intro r hr hd
  rw [show 4787-1=(2^1)*(2393^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 4787)^2393≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2393).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 4787)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5297 : Nat.Prime 5297 := by
  apply lucas_primality 5297 (3:ZMod 5297)
  · change (3:ZMod 5297)^5296=1
    reduce_mod_char
  intro r hr hd
  rw [show 5297-1=(2^4)*(331^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5297)^2648≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_331).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5297)^16≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5323 : Nat.Prime 5323 := by
  apply lucas_primality 5323 (5:ZMod 5323)
  · change (5:ZMod 5323)^5322=1
    reduce_mod_char
  intro r hr hd
  rw [show 5323-1=(2^1)*(3^1)*(887^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 5323)^2661≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 5323)^1774≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_887).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 5323)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5417 : Nat.Prime 5417 := by
  apply lucas_primality 5417 (3:ZMod 5417)
  · change (3:ZMod 5417)^5416=1
    reduce_mod_char
  intro r hr hd
  rw [show 5417-1=(2^3)*(677^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5417)^2708≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_677).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5417)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5419 : Nat.Prime 5419 := by
  apply lucas_primality 5419 (3:ZMod 5419)
  · change (3:ZMod 5419)^5418=1
    reduce_mod_char
  intro r hr hd
  rw [show 5419-1=(2^1)*(3^2)*(7^1)*(43^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5419)^2709≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5419)^1806≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5419)^774≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_43).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 5419)^126≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5531 : Nat.Prime 5531 := by
  apply lucas_primality 5531 (10:ZMod 5531)
  · change (10:ZMod 5531)^5530=1
    reduce_mod_char
  intro r hr hd
  rw [show 5531-1=(2^1)*(5^1)*(7^1)*(79^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 5531)^2765≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 5531)^1106≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 5531)^790≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_79).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 5531)^70≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5573 : Nat.Prime 5573 := by
  apply lucas_primality 5573 (2:ZMod 5573)
  · change (2:ZMod 5573)^5572=1
    reduce_mod_char
  intro r hr hd
  rw [show 5573-1=(2^2)*(7^1)*(199^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5573)^2786≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5573)^796≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_199).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5573)^28≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5711 : Nat.Prime 5711 := by
  apply lucas_primality 5711 (19:ZMod 5711)
  · change (19:ZMod 5711)^5710=1
    reduce_mod_char
  intro r hr hd
  rw [show 5711-1=(2^1)*(5^1)*(571^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 5711)^2855≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 5711)^1142≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_571).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (19:ZMod 5711)^10≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5867 : Nat.Prime 5867 := by
  apply lucas_primality 5867 (5:ZMod 5867)
  · change (5:ZMod 5867)^5866=1
    reduce_mod_char
  intro r hr hd
  rw [show 5867-1=(2^1)*(7^1)*(419^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 5867)^2933≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 5867)^838≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_419).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 5867)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_5939 : Nat.Prime 5939 := by
  apply lucas_primality 5939 (2:ZMod 5939)
  · change (2:ZMod 5939)^5938=1
    reduce_mod_char
  intro r hr hd
  rw [show 5939-1=(2^1)*(2969^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5939)^2969≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2969).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 5939)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_6043 : Nat.Prime 6043 := by
  apply lucas_primality 6043 (5:ZMod 6043)
  · change (5:ZMod 6043)^6042=1
    reduce_mod_char
  intro r hr hd
  rw [show 6043-1=(2^1)*(3^1)*(19^1)*(53^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 6043)^3021≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 6043)^2014≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 6043)^318≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_53).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 6043)^114≠1
    reduce_mod_char
    all_goals decide

private theorem prime_6079 : Nat.Prime 6079 := by
  apply lucas_primality 6079 (17:ZMod 6079)
  · change (17:ZMod 6079)^6078=1
    reduce_mod_char
  intro r hr hd
  rw [show 6079-1=(2^1)*(3^1)*(1013^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 6079)^3039≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 6079)^2026≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1013).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 6079)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_6449 : Nat.Prime 6449 := by
  apply lucas_primality 6449 (3:ZMod 6449)
  · change (3:ZMod 6449)^6448=1
    reduce_mod_char
  intro r hr hd
  rw [show 6449-1=(2^4)*(13^1)*(31^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6449)^3224≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6449)^496≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_31).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6449)^208≠1
    reduce_mod_char
    all_goals decide

private theorem prime_6871 : Nat.Prime 6871 := by
  apply lucas_primality 6871 (3:ZMod 6871)
  · change (3:ZMod 6871)^6870=1
    reduce_mod_char
  intro r hr hd
  rw [show 6871-1=(2^1)*(3^1)*(5^1)*(229^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6871)^3435≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6871)^2290≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6871)^1374≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_229).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 6871)^30≠1
    reduce_mod_char
    all_goals decide

private theorem prime_6899 : Nat.Prime 6899 := by
  apply lucas_primality 6899 (2:ZMod 6899)
  · change (2:ZMod 6899)^6898=1
    reduce_mod_char
  intro r hr hd
  rw [show 6899-1=(2^1)*(3449^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 6899)^3449≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3449).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 6899)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_7043 : Nat.Prime 7043 := by
  apply lucas_primality 7043 (2:ZMod 7043)
  · change (2:ZMod 7043)^7042=1
    reduce_mod_char
  intro r hr hd
  rw [show 7043-1=(2^1)*(7^1)*(503^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 7043)^3521≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 7043)^1006≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_503).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 7043)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_7963 : Nat.Prime 7963 := by
  apply lucas_primality 7963 (5:ZMod 7963)
  · change (5:ZMod 7963)^7962=1
    reduce_mod_char
  intro r hr hd
  rw [show 7963-1=(2^1)*(3^1)*(1327^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 7963)^3981≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 7963)^2654≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1327).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 7963)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_8969 : Nat.Prime 8969 := by
  apply lucas_primality 8969 (3:ZMod 8969)
  · change (3:ZMod 8969)^8968=1
    reduce_mod_char
  intro r hr hd
  rw [show 8969-1=(2^3)*(19^1)*(59^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 8969)^4484≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 8969)^472≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_59).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 8969)^152≠1
    reduce_mod_char
    all_goals decide

private theorem prime_9059 : Nat.Prime 9059 := by
  apply lucas_primality 9059 (2:ZMod 9059)
  · change (2:ZMod 9059)^9058=1
    reduce_mod_char
  intro r hr hd
  rw [show 9059-1=(2^1)*(7^1)*(647^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9059)^4529≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9059)^1294≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_647).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 9059)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_9719 : Nat.Prime 9719 := by
  apply lucas_primality 9719 (17:ZMod 9719)
  · change (17:ZMod 9719)^9718=1
    reduce_mod_char
  intro r hr hd
  rw [show 9719-1=(2^1)*(43^1)*(113^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 9719)^4859≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_43).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 9719)^226≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_113).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (17:ZMod 9719)^86≠1
    reduce_mod_char
    all_goals decide

private theorem prime_10067 : Nat.Prime 10067 := by
  apply lucas_primality 10067 (2:ZMod 10067)
  · change (2:ZMod 10067)^10066=1
    reduce_mod_char
  intro r hr hd
  rw [show 10067-1=(2^1)*(7^1)*(719^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10067)^5033≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10067)^1438≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_719).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10067)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_10867 : Nat.Prime 10867 := by
  apply lucas_primality 10867 (2:ZMod 10867)
  · change (2:ZMod 10867)^10866=1
    reduce_mod_char
  intro r hr hd
  rw [show 10867-1=(2^1)*(3^1)*(1811^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10867)^5433≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10867)^3622≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1811).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 10867)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_11447 : Nat.Prime 11447 := by
  apply lucas_primality 11447 (5:ZMod 11447)
  · change (5:ZMod 11447)^11446=1
    reduce_mod_char
  intro r hr hd
  rw [show 11447-1=(2^1)*(59^1)*(97^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 11447)^5723≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_59).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 11447)^194≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_97).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 11447)^118≠1
    reduce_mod_char
    all_goals decide

private theorem prime_11939 : Nat.Prime 11939 := by
  apply lucas_primality 11939 (2:ZMod 11939)
  · change (2:ZMod 11939)^11938=1
    reduce_mod_char
  intro r hr hd
  rw [show 11939-1=(2^1)*(47^1)*(127^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 11939)^5969≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_47).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 11939)^254≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_127).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 11939)^94≠1
    reduce_mod_char
    all_goals decide

private theorem prime_12473 : Nat.Prime 12473 := by
  apply lucas_primality 12473 (3:ZMod 12473)
  · change (3:ZMod 12473)^12472=1
    reduce_mod_char
  intro r hr hd
  rw [show 12473-1=(2^3)*(1559^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 12473)^6236≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1559).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 12473)^8≠1
    reduce_mod_char
    all_goals decide

private theorem prime_12899 : Nat.Prime 12899 := by
  apply lucas_primality 12899 (2:ZMod 12899)
  · change (2:ZMod 12899)^12898=1
    reduce_mod_char
  intro r hr hd
  rw [show 12899-1=(2^1)*(6449^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 12899)^6449≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_6449).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 12899)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_13171 : Nat.Prime 13171 := by
  apply lucas_primality 13171 (11:ZMod 13171)
  · change (11:ZMod 13171)^13170=1
    reduce_mod_char
  intro r hr hd
  rw [show 13171-1=(2^1)*(3^1)*(5^1)*(439^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 13171)^6585≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 13171)^4390≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 13171)^2634≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_439).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 13171)^30≠1
    reduce_mod_char
    all_goals decide

private theorem prime_13219 : Nat.Prime 13219 := by
  apply lucas_primality 13219 (3:ZMod 13219)
  · change (3:ZMod 13219)^13218=1
    reduce_mod_char
  intro r hr hd
  rw [show 13219-1=(2^1)*(3^1)*(2203^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13219)^6609≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13219)^4406≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2203).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13219)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_13367 : Nat.Prime 13367 := by
  apply lucas_primality 13367 (5:ZMod 13367)
  · change (5:ZMod 13367)^13366=1
    reduce_mod_char
  intro r hr hd
  rw [show 13367-1=(2^1)*(41^1)*(163^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 13367)^6683≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_41).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 13367)^326≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_163).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 13367)^82≠1
    reduce_mod_char
    all_goals decide

private theorem prime_13963 : Nat.Prime 13963 := by
  apply lucas_primality 13963 (3:ZMod 13963)
  · change (3:ZMod 13963)^13962=1
    reduce_mod_char
  intro r hr hd
  rw [show 13963-1=(2^1)*(3^1)*(13^1)*(179^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13963)^6981≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13963)^4654≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13963)^1074≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_179).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 13963)^78≠1
    reduce_mod_char
    all_goals decide

private theorem prime_14083 : Nat.Prime 14083 := by
  apply lucas_primality 14083 (3:ZMod 14083)
  · change (3:ZMod 14083)^14082=1
    reduce_mod_char
  intro r hr hd
  rw [show 14083-1=(2^1)*(3^1)*(2347^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 14083)^7041≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 14083)^4694≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2347).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 14083)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_16603 : Nat.Prime 16603 := by
  apply lucas_primality 16603 (2:ZMod 16603)
  · change (2:ZMod 16603)^16602=1
    reduce_mod_char
  intro r hr hd
  rw [show 16603-1=(2^1)*(3^1)*(2767^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 16603)^8301≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 16603)^5534≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2767).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 16603)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_17939 : Nat.Prime 17939 := by
  apply lucas_primality 17939 (2:ZMod 17939)
  · change (2:ZMod 17939)^17938=1
    reduce_mod_char
  intro r hr hd
  rw [show 17939-1=(2^1)*(8969^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 17939)^8969≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_8969).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 17939)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_17987 : Nat.Prime 17987 := by
  apply lucas_primality 17987 (5:ZMod 17987)
  · change (5:ZMod 17987)^17986=1
    reduce_mod_char
  intro r hr hd
  rw [show 17987-1=(2^1)*(17^1)*(23^2) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 17987)^8993≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 17987)^1058≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 17987)^782≠1
    reduce_mod_char
    all_goals decide

private theorem prime_18979 : Nat.Prime 18979 := by
  apply lucas_primality 18979 (2:ZMod 18979)
  · change (2:ZMod 18979)^18978=1
    reduce_mod_char
  intro r hr hd
  rw [show 18979-1=(2^1)*(3^1)*(3163^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 18979)^9489≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 18979)^6326≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3163).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 18979)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_21569 : Nat.Prime 21569 := by
  apply lucas_primality 21569 (3:ZMod 21569)
  · change (3:ZMod 21569)^21568=1
    reduce_mod_char
  intro r hr hd
  rw [show 21569-1=(2^6)*(337^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 21569)^10784≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_337).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 21569)^64≠1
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

private theorem prime_22111 : Nat.Prime 22111 := by
  apply lucas_primality 22111 (6:ZMod 22111)
  · change (6:ZMod 22111)^22110=1
    reduce_mod_char
  intro r hr hd
  rw [show 22111-1=(2^1)*(3^1)*(5^1)*(11^1)*(67^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 22111)^11055≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 22111)^7370≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 22111)^4422≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 22111)^2010≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_67).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 22111)^330≠1
    reduce_mod_char
    all_goals decide

private theorem prime_22291 : Nat.Prime 22291 := by
  apply lucas_primality 22291 (3:ZMod 22291)
  · change (3:ZMod 22291)^22290=1
    reduce_mod_char
  intro r hr hd
  rw [show 22291-1=(2^1)*(3^1)*(5^1)*(743^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 22291)^11145≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 22291)^7430≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 22291)^4458≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_743).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 22291)^30≠1
    reduce_mod_char
    all_goals decide

private theorem prime_25073 : Nat.Prime 25073 := by
  apply lucas_primality 25073 (3:ZMod 25073)
  · change (3:ZMod 25073)^25072=1
    reduce_mod_char
  intro r hr hd
  rw [show 25073-1=(2^4)*(1567^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 25073)^12536≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1567).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 25073)^16≠1
    reduce_mod_char
    all_goals decide

private theorem prime_26371 : Nat.Prime 26371 := by
  apply lucas_primality 26371 (3:ZMod 26371)
  · change (3:ZMod 26371)^26370=1
    reduce_mod_char
  intro r hr hd
  rw [show 26371-1=(2^1)*(3^2)*(5^1)*(293^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26371)^13185≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26371)^8790≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26371)^5274≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_293).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26371)^90≠1
    reduce_mod_char
    all_goals decide

private theorem prime_26849 : Nat.Prime 26849 := by
  apply lucas_primality 26849 (3:ZMod 26849)
  · change (3:ZMod 26849)^26848=1
    reduce_mod_char
  intro r hr hd
  rw [show 26849-1=(2^5)*(839^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26849)^13424≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_839).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26849)^32≠1
    reduce_mod_char
    all_goals decide

private theorem prime_26981 : Nat.Prime 26981 := by
  apply lucas_primality 26981 (3:ZMod 26981)
  · change (3:ZMod 26981)^26980=1
    reduce_mod_char
  intro r hr hd
  rw [show 26981-1=(2^2)*(5^1)*(19^1)*(71^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26981)^13490≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26981)^5396≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26981)^1420≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_71).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 26981)^380≠1
    reduce_mod_char
    all_goals decide

private theorem prime_28597 : Nat.Prime 28597 := by
  apply lucas_primality 28597 (2:ZMod 28597)
  · change (2:ZMod 28597)^28596=1
    reduce_mod_char
  intro r hr hd
  rw [show 28597-1=(2^2)*(3^1)*(2383^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 28597)^14298≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 28597)^9532≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2383).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 28597)^12≠1
    reduce_mod_char
    all_goals decide

private theorem prime_31649 : Nat.Prime 31649 := by
  apply lucas_primality 31649 (3:ZMod 31649)
  · change (3:ZMod 31649)^31648=1
    reduce_mod_char
  intro r hr hd
  rw [show 31649-1=(2^5)*(23^1)*(43^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 31649)^15824≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 31649)^1376≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_43).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 31649)^736≠1
    reduce_mod_char
    all_goals decide

private theorem prime_31721 : Nat.Prime 31721 := by
  apply lucas_primality 31721 (11:ZMod 31721)
  · change (11:ZMod 31721)^31720=1
    reduce_mod_char
  intro r hr hd
  rw [show 31721-1=(2^3)*(5^1)*(13^1)*(61^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 31721)^15860≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 31721)^6344≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 31721)^2440≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_61).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (11:ZMod 31721)^520≠1
    reduce_mod_char
    all_goals decide

private theorem prime_33569 : Nat.Prime 33569 := by
  apply lucas_primality 33569 (3:ZMod 33569)
  · change (3:ZMod 33569)^33568=1
    reduce_mod_char
  intro r hr hd
  rw [show 33569-1=(2^5)*(1049^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 33569)^16784≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1049).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 33569)^32≠1
    reduce_mod_char
    all_goals decide

private theorem prime_33577 : Nat.Prime 33577 := by
  apply lucas_primality 33577 (5:ZMod 33577)
  · change (5:ZMod 33577)^33576=1
    reduce_mod_char
  intro r hr hd
  rw [show 33577-1=(2^3)*(3^1)*(1399^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 33577)^16788≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 33577)^11192≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1399).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 33577)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_34267 : Nat.Prime 34267 := by
  apply lucas_primality 34267 (2:ZMod 34267)
  · change (2:ZMod 34267)^34266=1
    reduce_mod_char
  intro r hr hd
  rw [show 34267-1=(2^1)*(3^1)*(5711^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 34267)^17133≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 34267)^11422≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5711).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 34267)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_35081 : Nat.Prime 35081 := by
  apply lucas_primality 35081 (3:ZMod 35081)
  · change (3:ZMod 35081)^35080=1
    reduce_mod_char
  intro r hr hd
  rw [show 35081-1=(2^3)*(5^1)*(877^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35081)^17540≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35081)^7016≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_877).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 35081)^40≠1
    reduce_mod_char
    all_goals decide

private theorem prime_37619 : Nat.Prime 37619 := by
  apply lucas_primality 37619 (2:ZMod 37619)
  · change (2:ZMod 37619)^37618=1
    reduce_mod_char
  intro r hr hd
  rw [show 37619-1=(2^1)*(7^1)*(2687^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 37619)^18809≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 37619)^5374≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2687).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 37619)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_37897 : Nat.Prime 37897 := by
  apply lucas_primality 37897 (5:ZMod 37897)
  · change (5:ZMod 37897)^37896=1
    reduce_mod_char
  intro r hr hd
  rw [show 37897-1=(2^3)*(3^1)*(1579^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 37897)^18948≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 37897)^12632≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1579).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 37897)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_38321 : Nat.Prime 38321 := by
  apply lucas_primality 38321 (3:ZMod 38321)
  · change (3:ZMod 38321)^38320=1
    reduce_mod_char
  intro r hr hd
  rw [show 38321-1=(2^4)*(5^1)*(479^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 38321)^19160≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 38321)^7664≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_479).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 38321)^80≠1
    reduce_mod_char
    all_goals decide

private theorem prime_43721 : Nat.Prime 43721 := by
  apply lucas_primality 43721 (3:ZMod 43721)
  · change (3:ZMod 43721)^43720=1
    reduce_mod_char
  intro r hr hd
  rw [show 43721-1=(2^3)*(5^1)*(1093^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 43721)^21860≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 43721)^8744≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1093).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 43721)^40≠1
    reduce_mod_char
    all_goals decide

private theorem prime_43753 : Nat.Prime 43753 := by
  apply lucas_primality 43753 (7:ZMod 43753)
  · change (7:ZMod 43753)^43752=1
    reduce_mod_char
  intro r hr hd
  rw [show 43753-1=(2^3)*(3^1)*(1823^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 43753)^21876≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 43753)^14584≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1823).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 43753)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_43963 : Nat.Prime 43963 := by
  apply lucas_primality 43963 (12:ZMod 43963)
  · change (12:ZMod 43963)^43962=1
    reduce_mod_char
  intro r hr hd
  rw [show 43963-1=(2^1)*(3^1)*(17^1)*(431^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (12:ZMod 43963)^21981≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (12:ZMod 43963)^14654≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (12:ZMod 43963)^2586≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_431).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (12:ZMod 43963)^102≠1
    reduce_mod_char
    all_goals decide

private theorem prime_53699 : Nat.Prime 53699 := by
  apply lucas_primality 53699 (2:ZMod 53699)
  · change (2:ZMod 53699)^53698=1
    reduce_mod_char
  intro r hr hd
  rw [show 53699-1=(2^1)*(26849^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 53699)^26849≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_26849).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 53699)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_57193 : Nat.Prime 57193 := by
  apply lucas_primality 57193 (5:ZMod 57193)
  · change (5:ZMod 57193)^57192=1
    reduce_mod_char
  intro r hr hd
  rw [show 57193-1=(2^3)*(3^1)*(2383^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 57193)^28596≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 57193)^19064≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2383).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 57193)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_63299 : Nat.Prime 63299 := by
  apply lucas_primality 63299 (2:ZMod 63299)
  · change (2:ZMod 63299)^63298=1
    reduce_mod_char
  intro r hr hd
  rw [show 63299-1=(2^1)*(31649^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 63299)^31649≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_31649).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 63299)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_63443 : Nat.Prime 63443 := by
  apply lucas_primality 63443 (2:ZMod 63443)
  · change (2:ZMod 63443)^63442=1
    reduce_mod_char
  intro r hr hd
  rw [show 63443-1=(2^1)*(31721^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 63443)^31721≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_31721).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 63443)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_64489 : Nat.Prime 64489 := by
  apply lucas_primality 64489 (7:ZMod 64489)
  · change (7:ZMod 64489)^64488=1
    reduce_mod_char
  intro r hr hd
  rw [show 64489-1=(2^3)*(3^1)*(2687^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 64489)^32244≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 64489)^21496≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2687).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 64489)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_65003 : Nat.Prime 65003 := by
  apply lucas_primality 65003 (5:ZMod 65003)
  · change (5:ZMod 65003)^65002=1
    reduce_mod_char
  intro r hr hd
  rw [show 65003-1=(2^1)*(7^1)*(4643^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 65003)^32501≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 65003)^9286≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_4643).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 65003)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_67139 : Nat.Prime 67139 := by
  apply lucas_primality 67139 (2:ZMod 67139)
  · change (2:ZMod 67139)^67138=1
    reduce_mod_char
  intro r hr hd
  rw [show 67139-1=(2^1)*(33569^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 67139)^33569≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_33569).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 67139)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_68683 : Nat.Prime 68683 := by
  apply lucas_primality 68683 (2:ZMod 68683)
  · change (2:ZMod 68683)^68682=1
    reduce_mod_char
  intro r hr hd
  rw [show 68683-1=(2^1)*(3^1)*(11447^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 68683)^34341≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 68683)^22894≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11447).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 68683)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_70163 : Nat.Prime 70163 := by
  apply lucas_primality 70163 (2:ZMod 70163)
  · change (2:ZMod 70163)^70162=1
    reduce_mod_char
  intro r hr hd
  rw [show 70163-1=(2^1)*(35081^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 70163)^35081≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_35081).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 70163)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_72949 : Nat.Prime 72949 := by
  apply lucas_primality 72949 (2:ZMod 72949)
  · change (2:ZMod 72949)^72948=1
    reduce_mod_char
  intro r hr hd
  rw [show 72949-1=(2^2)*(3^1)*(6079^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 72949)^36474≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 72949)^24316≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_6079).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 72949)^12≠1
    reduce_mod_char
    all_goals decide

private theorem prime_82139 : Nat.Prime 82139 := by
  apply lucas_primality 82139 (6:ZMod 82139)
  · change (6:ZMod 82139)^82138=1
    reduce_mod_char
  intro r hr hd
  rw [show 82139-1=(2^1)*(7^1)*(5867^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 82139)^41069≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 82139)^11734≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5867).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 82139)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_87211 : Nat.Prime 87211 := by
  apply lucas_primality 87211 (13:ZMod 87211)
  · change (13:ZMod 87211)^87210=1
    reduce_mod_char
  intro r hr hd
  rw [show 87211-1=(2^1)*(3^3)*(5^1)*(17^1)*(19^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 87211)^43605≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 87211)^29070≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 87211)^17442≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 87211)^5130≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (13:ZMod 87211)^4590≠1
    reduce_mod_char
    all_goals decide

private theorem prime_87443 : Nat.Prime 87443 := by
  apply lucas_primality 87443 (2:ZMod 87443)
  · change (2:ZMod 87443)^87442=1
    reduce_mod_char
  intro r hr hd
  rw [show 87443-1=(2^1)*(43721^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 87443)^43721≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_43721).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 87443)^2≠1
    reduce_mod_char
    all_goals decide

private theorem prime_100291 : Nat.Prime 100291 := by
  apply lucas_primality 100291 (3:ZMod 100291)
  · change (3:ZMod 100291)^100290=1
    reduce_mod_char
  intro r hr hd
  rw [show 100291-1=(2^1)*(3^1)*(5^1)*(3343^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 100291)^50145≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 100291)^33430≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 100291)^20058≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3343).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 100291)^30≠1
    reduce_mod_char
    all_goals decide

private theorem prime_107473 : Nat.Prime 107473 := by
  apply lucas_primality 107473 (5:ZMod 107473)
  · change (5:ZMod 107473)^107472=1
    reduce_mod_char
  intro r hr hd
  rw [show 107473-1=(2^4)*(3^1)*(2239^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 107473)^53736≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 107473)^35824≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2239).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 107473)^48≠1
    reduce_mod_char
    all_goals decide

private theorem prime_107923 : Nat.Prime 107923 := by
  apply lucas_primality 107923 (2:ZMod 107923)
  · change (2:ZMod 107923)^107922=1
    reduce_mod_char
  intro r hr hd
  rw [show 107923-1=(2^1)*(3^1)*(17987^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 107923)^53961≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 107923)^35974≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17987).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 107923)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_109937 : Nat.Prime 109937 := by
  apply lucas_primality 109937 (3:ZMod 109937)
  · change (3:ZMod 109937)^109936=1
    reduce_mod_char
  intro r hr hd
  rw [show 109937-1=(2^4)*(6871^1) by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 109937)^54968≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_6871).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 109937)^16≠1
    reduce_mod_char
    all_goals decide

private theorem prime_115331 : Nat.Prime 115331 := by
  apply lucas_primality 115331 (6:ZMod 115331)
  · change (6:ZMod 115331)^115330=1
    reduce_mod_char
  intro r hr hd
  rw [show 115331-1=(2^1)*(5^1)*(19^1)*(607^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 115331)^57665≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 115331)^23066≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_19).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 115331)^6070≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_607).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 115331)^190≠1
    reduce_mod_char
    all_goals decide

private theorem prime_118931 : Nat.Prime 118931 := by
  apply lucas_primality 118931 (6:ZMod 118931)
  · change (6:ZMod 118931)^118930=1
    reduce_mod_char
  intro r hr hd
  rw [show 118931-1=(2^1)*(5^1)*(7^1)*(1699^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 118931)^59465≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 118931)^23786≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 118931)^16990≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1699).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (6:ZMod 118931)^70≠1
    reduce_mod_char
    all_goals decide

private theorem prime_131641 : Nat.Prime 131641 := by
  apply lucas_primality 131641 (7:ZMod 131641)
  · change (7:ZMod 131641)^131640=1
    reduce_mod_char
  intro r hr hd
  rw [show 131641-1=(2^3)*(3^1)*(5^1)*(1097^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 131641)^65820≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 131641)^43880≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 131641)^26328≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1097).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 131641)^120≠1
    reduce_mod_char
    all_goals decide

private theorem prime_132667 : Nat.Prime 132667 := by
  apply lucas_primality 132667 (5:ZMod 132667)
  · change (5:ZMod 132667)^132666=1
    reduce_mod_char
  intro r hr hd
  rw [show 132667-1=(2^1)*(3^1)*(22111^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 132667)^66333≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 132667)^44222≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_22111).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 132667)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_133283 : Nat.Prime 133283 := by
  apply lucas_primality 133283 (2:ZMod 133283)
  · change (2:ZMod 133283)^133282=1
    reduce_mod_char
  intro r hr hd
  rw [show 133283-1=(2^1)*(103^1)*(647^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 133283)^66641≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_103).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 133283)^1294≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_647).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 133283)^206≠1
    reduce_mod_char
    all_goals decide

private theorem prime_136067 : Nat.Prime 136067 := by
  apply lucas_primality 136067 (2:ZMod 136067)
  · change (2:ZMod 136067)^136066=1
    reduce_mod_char
  intro r hr hd
  rw [show 136067-1=(2^1)*(7^1)*(9719^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 136067)^68033≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 136067)^19438≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_9719).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 136067)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_145897 : Nat.Prime 145897 := by
  apply lucas_primality 145897 (5:ZMod 145897)
  · change (5:ZMod 145897)^145896=1
    reduce_mod_char
  intro r hr hd
  rw [show 145897-1=(2^3)*(3^1)*(6079^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 145897)^72948≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 145897)^48632≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_6079).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 145897)^24≠1
    reduce_mod_char
    all_goals decide

private theorem prime_153443 : Nat.Prime 153443 := by
  apply lucas_primality 153443 (5:ZMod 153443)
  · change (5:ZMod 153443)^153442=1
    reduce_mod_char
  intro r hr hd
  rw [show 153443-1=(2^1)*(17^1)*(4513^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 153443)^76721≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 153443)^9026≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_4513).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 153443)^34≠1
    reduce_mod_char
    all_goals decide

private theorem prime_155851 : Nat.Prime 155851 := by
  apply lucas_primality 155851 (10:ZMod 155851)
  · change (10:ZMod 155851)^155850=1
    reduce_mod_char
  intro r hr hd
  rw [show 155851-1=(2^1)*(3^1)*(5^2)*(1039^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 155851)^77925≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 155851)^51950≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 155851)^31170≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1039).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (10:ZMod 155851)^150≠1
    reduce_mod_char
    all_goals decide

private theorem prime_158227 : Nat.Prime 158227 := by
  apply lucas_primality 158227 (3:ZMod 158227)
  · change (3:ZMod 158227)^158226=1
    reduce_mod_char
  intro r hr hd
  rw [show 158227-1=(2^1)*(3^1)*(26371^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 158227)^79113≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 158227)^52742≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_26371).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 158227)^6≠1
    reduce_mod_char
    all_goals decide

private theorem prime_160091 : Nat.Prime 160091 := by
  apply lucas_primality 160091 (7:ZMod 160091)
  · change (7:ZMod 160091)^160090=1
    reduce_mod_char
  intro r hr hd
  rw [show 160091-1=(2^1)*(5^1)*(7^1)*(2287^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 160091)^80045≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 160091)^32018≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 160091)^22870≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2287).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 160091)^70≠1
    reduce_mod_char
    all_goals decide

private theorem prime_163673 : Nat.Prime 163673 := by
  apply lucas_primality 163673 (3:ZMod 163673)
  · change (3:ZMod 163673)^163672=1
    reduce_mod_char
  intro r hr hd
  rw [show 163673-1=(2^3)*(41^1)*(499^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 163673)^81836≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_41).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 163673)^3992≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_499).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 163673)^328≠1
    reduce_mod_char
    all_goals decide

private theorem prime_187139 : Nat.Prime 187139 := by
  apply lucas_primality 187139 (2:ZMod 187139)
  · change (2:ZMod 187139)^187138=1
    reduce_mod_char
  intro r hr hd
  rw [show 187139-1=(2^1)*(7^1)*(13367^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 187139)^93569≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 187139)^26734≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13367).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (2:ZMod 187139)^14≠1
    reduce_mod_char
    all_goals decide

private theorem prime_197009 : Nat.Prime 197009 := by
  apply lucas_primality 197009 (3:ZMod 197009)
  · change (3:ZMod 197009)^197008=1
    reduce_mod_char
  intro r hr hd
  rw [show 197009-1=(2^4)*(7^1)*(1759^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 197009)^98504≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 197009)^28144≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1759).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (3:ZMod 197009)^112≠1
    reduce_mod_char
    all_goals decide

private theorem prime_2796203 : Nat.Prime 2796203 := by
  apply lucas_primality 2796203 (5:ZMod 2796203)
  · change (5:ZMod 2796203)^2796202=1
    reduce_mod_char
  intro r hr hd
  rw [show 2796203-1=(2^1)*(23^1)*(89^1)*(683^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2796203)^1398101≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_23).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2796203)^121574≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_89).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2796203)^31418≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_683).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 2796203)^4094≠1
    reduce_mod_char
    all_goals decide

private theorem prime_3033169 : Nat.Prime 3033169 := by
  apply lucas_primality 3033169 (7:ZMod 3033169)
  · change (7:ZMod 3033169)^3033168=1
    reduce_mod_char
  intro r hr hd
  rw [show 3033169-1=(2^4)*(3^1)*(29^1)*(2179^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3033169)^1516584≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3033169)^1011056≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_29).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3033169)^104592≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2179).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (7:ZMod 3033169)^1392≠1
    reduce_mod_char
    all_goals decide

private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply lucas_primality 715827883 (5:ZMod 715827883)
  · change (5:ZMod 715827883)^715827882=1
    reduce_mod_char
  intro r hr hd
  rw [show 715827883-1=(2^1)*(3^1)*(7^1)*(11^1)*(31^1)*(151^1)*(331^1) by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^357913941≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^238609294≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^102261126≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^65075262≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_31).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^23091222≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_151).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^4740582≠1
    reduce_mod_char
    all_goals decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_331).mp (hr.dvd_of_dvd_pow h)
    subst r
    change (5:ZMod 715827883)^2162622≠1
    reduce_mod_char
    all_goals decide


/-- A forbidden descendant, a square in a successor, or two incoming edges at
the same prime obstructs each index in this finite list. Any odd multiple
inherits the witness because 2^j+1 divides 2^n+1 for odd n/j. -/
theorem obstruction_indices {a n : ℕ} {Q : Finset ℕ}
    (primes : ∀ p ∈ Q, p.Prime ∧ 3<p) (dis : Disjoint Q ({7,17,67,83,331,661} : Finset ℕ))
    (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a Q) (odd : Odd n)
    (starts : ∀ p : ℕ, p.Prime → 3<p → p∣2^n+1 → p∈Q) :
    ∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣n := by
  have hP := fun p hp => And.intro (primes p hp).1 (show p≠2 by have := (primes p hp).2; omega)
  obtain ⟨follow,_,unique,_,_,square,_⟩ := facts hP (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  have edge {p t : ℕ} (hp : p∈Q) (ht : t.Prime) (hb : 3<t) (hd : t∣p+1) : t∈Q :=
    follow t ht (by omega) (by simp; omega) p hp hd
  have dup {t p v : ℕ} (ht : t.Prime) (hb : 3<t) (hp : p∈Q) (hv : v∈Q)
      (dp : t∣p+1) (dv : t∣v+1) (ne : p≠v) : False :=
    ne (unique t ht (by omega) (by simp; omega) p hp v hv dp dv)
  have sq {t p : ℕ} (ht : t.Prime) (hb : 3<t) (hp : p∈Q) (d : t*t∣p+1) : False :=
    square t ht (by omega) (by simp; omega) p hp d
  intro j mem div
  obtain ⟨v,eqn⟩ := div
  have vo : Odd v := (Nat.odd_mul.mp (eqn ▸ odd)).2
  have beginAt {t : ℕ} (ht : t.Prime) (hb : 3<t) (hd : t∣2^j+1) : t∈Q :=
    starts t ht hb (hd.trans (eqn ▸ old_seed vo))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Finset.disjoint_left.mp dis (beginAt prime_331 (by decide) (power_seed (by change (2:ZMod 331)^15+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_5419 (by decide) (power_seed (by change (2:ZMod 5419)^21+1=0; reduce_mod_char))) prime_271 (by decide) (by decide)) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_2796203 (by decide) (power_seed (by change (2:ZMod 2796203)^23+1=0; reduce_mod_char))) prime_5419 (by decide) (by decide)) prime_271 (by decide) (by decide)) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_251 (by decide) (power_seed (by change (2:ZMod 251)^25+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (edge (edge (beginAt prime_87211 (by decide) (power_seed (by change (2:ZMod 87211)^27+1=0; reduce_mod_char))) prime_21803 (by decide) (by decide)) prime_79 (by decide) (by decide)) (beginAt prime_19 (by decide) (power_seed (by change (2:ZMod 19)^27+1=0; reduce_mod_char))) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_715827883 (by decide) (power_seed (by change (2:ZMod 715827883)^31+1=0; reduce_mod_char))) prime_3033169 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (beginAt prime_67 (by decide) (power_seed (by change (2:ZMod 67)^33+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_1777 (by decide) (power_seed (by change (2:ZMod 1777)^37+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (beginAt prime_83 (by decide) (power_seed (by change (2:ZMod 83)^41+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_307 (by decide) (power_seed (by change (2:ZMod 307)^51+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_571 (by decide) (power_seed (by change (2:ZMod 571)^57+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_2833 (by decide) (power_seed (by change (2:ZMod 2833)^59+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_617 (by decide) (power_seed (by change (2:ZMod 617)^77+1=0; reduce_mod_char))) prime_103 (by decide) (by decide)) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (beginAt prime_499 (by decide) (power_seed (by change (2:ZMod 499)^83+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_2281 (by decide) (power_seed (by change (2:ZMod 2281)^95+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_1553 (by decide) (power_seed (by change (2:ZMod 1553)^97+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_643 (by decide) (power_seed (by change (2:ZMod 643)^107+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_1049 (by decide) (power_seed (by change (2:ZMod 1049)^131+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_4523 (by decide) (power_seed (by change (2:ZMod 4523)^133+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_2003 (by decide) (power_seed (by change (2:ZMod 2003)^143+1=0; reduce_mod_char))) prime_167 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (edge (beginAt prime_1193 (by decide) (power_seed (by change (2:ZMod 1193)^149+1=0; reduce_mod_char))) prime_199 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_6043 (by decide) (power_seed (by change (2:ZMod 6043)^159+1=0; reduce_mod_char))) prime_1511 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_4153 (by decide) (power_seed (by change (2:ZMod 4153)^173+1=0; reduce_mod_char))) prime_67 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_2011 (by decide) (power_seed (by change (2:ZMod 2011)^201+1=0; reduce_mod_char))) prime_503 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_419 (by decide) (power_seed (by change (2:ZMod 419)^209+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_19 (by decide) (edge (beginAt prime_2731 (by decide) (power_seed (by change (2:ZMod 2731)^221+1=0; reduce_mod_char))) prime_683 (by decide) (by decide)) (edge (beginAt prime_443 (by decide) (power_seed (by change (2:ZMod 443)^221+1=0; reduce_mod_char))) prime_37 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_467 (by decide) (power_seed (by change (2:ZMod 467)^233+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_2411 (by decide) (power_seed (by change (2:ZMod 2411)^241+1=0; reduce_mod_char))) prime_67 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_491 (by decide) (power_seed (by change (2:ZMod 491)^245+1=0; reduce_mod_char))) prime_41 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_59 (by decide) (power_seed (by change (2:ZMod 59)^261+1=0; reduce_mod_char))) (beginAt prime_19 (by decide) (power_seed (by change (2:ZMod 19)^261+1=0; reduce_mod_char))) (by decide) (by decide) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_1579 (by decide) (power_seed (by change (2:ZMod 1579)^263+1=0; reduce_mod_char))) (edge (beginAt prime_1579 (by decide) (power_seed (by change (2:ZMod 1579)^263+1=0; reduce_mod_char))) prime_79 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_3739 (by decide) (power_seed (by change (2:ZMod 3739)^267+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_1699 (by decide) (power_seed (by change (2:ZMod 1699)^283+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_587 (by decide) (power_seed (by change (2:ZMod 587)^293+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_59 (by decide) (power_seed (by change (2:ZMod 59)^319+1=0; reduce_mod_char))) (edge (beginAt prime_683 (by decide) (power_seed (by change (2:ZMod 683)^319+1=0; reduce_mod_char))) prime_19 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact dup prime_11 (by decide) (beginAt prime_659 (by decide) (power_seed (by change (2:ZMod 659)^329+1=0; reduce_mod_char))) (beginAt prime_43 (by decide) (power_seed (by change (2:ZMod 43)^329+1=0; reduce_mod_char))) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_5297 (by decide) (power_seed (by change (2:ZMod 5297)^331+1=0; reduce_mod_char))) prime_883 (by decide) (by decide)) prime_17 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_21569 (by decide) (power_seed (by change (2:ZMod 21569)^337+1=0; reduce_mod_char))) (edge (beginAt prime_21569 (by decide) (power_seed (by change (2:ZMod 21569)^337+1=0; reduce_mod_char))) prime_719 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact dup prime_5 (by decide) (edge (beginAt prime_2203 (by decide) (power_seed (by change (2:ZMod 2203)^367+1=0; reduce_mod_char))) prime_29 (by decide) (by decide)) (edge (beginAt prime_2203 (by decide) (power_seed (by change (2:ZMod 2203)^367+1=0; reduce_mod_char))) prime_19 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_59 (by decide) (power_seed (by change (2:ZMod 59)^377+1=0; reduce_mod_char))) (edge (edge (beginAt prime_2731 (by decide) (power_seed (by change (2:ZMod 2731)^377+1=0; reduce_mod_char))) prime_683 (by decide) (by decide)) prime_19 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact sq prime_5 (by decide) (beginAt prime_3049 (by decide) (power_seed (by change (2:ZMod 3049)^381+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_5531 (by decide) (power_seed (by change (2:ZMod 5531)^395+1=0; reduce_mod_char))) prime_461 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_5867 (by decide) (power_seed (by change (2:ZMod 5867)^419+1=0; reduce_mod_char))) prime_163 (by decide) (by decide)) prime_41 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_4211 (by decide) (power_seed (by change (2:ZMod 4211)^421+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_11 (by decide) (beginAt prime_131 (by decide) (power_seed (by change (2:ZMod 131)^455+1=0; reduce_mod_char))) (beginAt prime_43 (by decide) (power_seed (by change (2:ZMod 43)^455+1=0; reduce_mod_char))) (by decide) (by decide) (by decide)
  · exact dup prime_71 (by decide) (beginAt prime_3833 (by decide) (power_seed (by change (2:ZMod 3833)^479+1=0; reduce_mod_char))) (edge (beginAt prime_38321 (by decide) (power_seed (by change (2:ZMod 38321)^479+1=0; reduce_mod_char))) prime_2129 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_163673 (by decide) (power_seed (by change (2:ZMod 163673)^499+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_11 (by decide) (beginAt prime_43 (by decide) ((power_seed (by change (2:ZMod 43)^7+1=0; reduce_mod_char)).trans (old_seed (d:=7) (r:=73) (by decide)))) (edge (edge (beginAt prime_1753 (by decide) ((power_seed (by change (2:ZMod 1753)^73+1=0; reduce_mod_char)).trans (old_seed (d:=73) (r:=7) (by decide)))) prime_877 (by decide) (by decide)) prime_439 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_13963 (by decide) (power_seed (by change (2:ZMod 13963)^537+1=0; reduce_mod_char))) prime_3491 (by decide) (by decide)) prime_97 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_115331 (by decide) (power_seed (by change (2:ZMod 115331)^607+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_11 (by decide) (beginAt prime_5323 (by decide) (power_seed (by change (2:ZMod 5323)^887+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_155851 (by decide) (power_seed (by change (2:ZMod 155851)^1039+1=0; reduce_mod_char))) prime_829 (by decide) (by decide)) prime_83 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (edge (beginAt prime_43963 (by decide) (power_seed (by change (2:ZMod 43963)^1293+1=0; reduce_mod_char))) prime_29 (by decide) (by decide)) (edge (beginAt prime_43963 (by decide) (power_seed (by change (2:ZMod 43963)^1293+1=0; reduce_mod_char))) prime_379 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact dup prime_5 (by decide) (edge (beginAt prime_13171 (by decide) (power_seed (by change (2:ZMod 13171)^1317+1=0; reduce_mod_char))) prime_89 (by decide) (by decide)) (edge (edge (beginAt prime_13171 (by decide) (power_seed (by change (2:ZMod 13171)^1317+1=0; reduce_mod_char))) prime_37 (by decide) (by decide)) prime_19 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_7963 (by decide) (power_seed (by change (2:ZMod 7963)^1327+1=0; reduce_mod_char))) prime_181 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_33577 (by decide) (power_seed (by change (2:ZMod 33577)^1399+1=0; reduce_mod_char))) prime_103 (by decide) (by decide)) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_3019 (by decide) (power_seed (by change (2:ZMod 3019)^1509+1=0; reduce_mod_char))) (edge (edge (beginAt prime_3019 (by decide) (power_seed (by change (2:ZMod 3019)^1509+1=0; reduce_mod_char))) prime_151 (by decide) (by decide)) prime_19 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_12473 (by decide) (power_seed (by change (2:ZMod 12473)^1559+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_118931 (by decide) (power_seed (by change (2:ZMod 118931)^1699+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_43753 (by decide) (power_seed (by change (2:ZMod 43753)^1823+1=0; reduce_mod_char))) prime_167 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_13219 (by decide) (power_seed (by change (2:ZMod 13219)^2203+1=0; reduce_mod_char))) prime_661 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_107473 (by decide) (power_seed (by change (2:ZMod 107473)^2239+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_14083 (by decide) (power_seed (by change (2:ZMod 14083)^2347+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_57193 (by decide) (power_seed (by change (2:ZMod 57193)^2383+1=0; reduce_mod_char))) prime_28597 (by decide) (by decide)) prime_181 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_4787 (by decide) (power_seed (by change (2:ZMod 4787)^2393+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_131641 (by decide) (power_seed (by change (2:ZMod 131641)^3291+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (beginAt prime_6899 (by decide) (power_seed (by change (2:ZMod 6899)^3449+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_7043 (by decide) (power_seed (by change (2:ZMod 7043)^3521+1=0; reduce_mod_char))) prime_587 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_13 (by decide) (edge (edge (beginAt prime_153443 (by decide) (power_seed (by change (2:ZMod 153443)^4513+1=0; reduce_mod_char))) prime_673 (by decide) (by decide)) prime_337 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_65003 (by decide) (power_seed (by change (2:ZMod 65003)^4643+1=0; reduce_mod_char))) prime_5417 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_37897 (by decide) (power_seed (by change (2:ZMod 37897)^4737+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_10067 (by decide) (power_seed (by change (2:ZMod 10067)^5033+1=0; reduce_mod_char))) prime_839 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_10867 (by decide) (power_seed (by change (2:ZMod 10867)^5433+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_37 (by decide) (beginAt prime_82139 (by decide) (power_seed (by change (2:ZMod 82139)^5867+1=0; reduce_mod_char))) (by decide)
  · exact sq prime_5 (by decide) (edge (beginAt prime_11939 (by decide) (power_seed (by change (2:ZMod 11939)^5969+1=0; reduce_mod_char))) prime_199 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (edge (beginAt prime_145897 (by decide) (power_seed (by change (2:ZMod 145897)^6079+1=0; reduce_mod_char))) prime_72949 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (beginAt prime_12899 (by decide) (power_seed (by change (2:ZMod 12899)^6449+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_109937 (by decide) (power_seed (by change (2:ZMod 109937)^6871+1=0; reduce_mod_char))) prime_251 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (edge (beginAt prime_64489 (by decide) (power_seed (by change (2:ZMod 64489)^8061+1=0; reduce_mod_char))) prime_6449 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_16603 (by decide) (power_seed (by change (2:ZMod 16603)^8301+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_17939 (by decide) (power_seed (by change (2:ZMod 17939)^8969+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_18979 (by decide) (power_seed (by change (2:ZMod 18979)^9489+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_100291 (by decide) (power_seed (by change (2:ZMod 100291)^10029+1=0; reduce_mod_char))) prime_25073 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (edge (beginAt prime_197009 (by decide) (power_seed (by change (2:ZMod 197009)^12313+1=0; reduce_mod_char))) prime_199 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_160091 (by decide) (power_seed (by change (2:ZMod 160091)^16009+1=0; reduce_mod_char))) prime_4447 (by decide) (by decide)) prime_139 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_34267 (by decide) (power_seed (by change (2:ZMod 34267)^17133+1=0; reduce_mod_char))) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_11 (by decide) (beginAt prime_43 (by decide) ((power_seed (by change (2:ZMod 43)^7+1=0; reduce_mod_char)).trans (old_seed (d:=7) (r:=2687) (by decide)))) (beginAt prime_37619 (by decide) (power_seed (by change (2:ZMod 37619)^18809+1=0; reduce_mod_char))) (by decide) (by decide) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_132667 (by decide) (power_seed (by change (2:ZMod 132667)^22111+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_158227 (by decide) (power_seed (by change (2:ZMod 158227)^26371+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (beginAt prime_53699 (by decide) (power_seed (by change (2:ZMod 53699)^26849+1=0; reduce_mod_char))) (by decide)
  · exact sq prime_5 (by decide) (beginAt prime_63299 (by decide) (power_seed (by change (2:ZMod 63299)^31649+1=0; reduce_mod_char))) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_63443 (by decide) (power_seed (by change (2:ZMod 63443)^31721+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (beginAt prime_67139 (by decide) (power_seed (by change (2:ZMod 67139)^33569+1=0; reduce_mod_char))) prime_373 (by decide) (by decide)) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_68683 (by decide) (power_seed (by change (2:ZMod 68683)^34341+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (edge (beginAt prime_70163 (by decide) (power_seed (by change (2:ZMod 70163)^35081+1=0; reduce_mod_char))) prime_1949 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_87443 (by decide) (power_seed (by change (2:ZMod 87443)^43721+1=0; reduce_mod_char))) prime_7 (by decide) (by decide)) (by decide)
  · exact sq prime_5 (by decide) (edge (edge (beginAt prime_107923 (by decide) (power_seed (by change (2:ZMod 107923)^53961+1=0; reduce_mod_char))) prime_26981 (by decide) (by decide)) prime_1499 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (beginAt prime_136067 (by decide) (power_seed (by change (2:ZMod 136067)^68033+1=0; reduce_mod_char))) prime_17 (by decide) (by decide)) (by decide)
  · exact Finset.disjoint_left.mp dis (edge (edge (edge (beginAt prime_187139 (by decide) (power_seed (by change (2:ZMod 187139)^93569+1=0; reduce_mod_char))) prime_3119 (by decide) (by decide)) prime_13 (by decide) (by decide)) prime_7 (by decide) (by decide)) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_9059 (by decide) ((power_seed (by change (2:ZMod 9059)^4529+1=0; reduce_mod_char)).trans (old_seed (d:=4529) (r:=103) (by decide)))) (edge (beginAt prime_133283 (by decide) ((power_seed (by change (2:ZMod 133283)^66641+1=0; reduce_mod_char)).trans (old_seed (d:=66641) (r:=7) (by decide)))) prime_29 (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact dup prime_5 (by decide) (beginAt prime_5939 (by decide) ((power_seed (by change (2:ZMod 5939)^2969+1=0; reduce_mod_char)).trans (old_seed (d:=2969) (r:=743) (by decide)))) (edge (edge (beginAt prime_22291 (by decide) ((power_seed (by change (2:ZMod 22291)^743+1=0; reduce_mod_char)).trans (old_seed (d:=743) (r:=2969) (by decide)))) prime_5573 (by decide) (by decide)) prime_929 (by decide) (by decide)) (by decide) (by decide) (by decide)

/-- Translate the successor restrictions at a Fermat root to divisibility
conditions on the two-adic index k. -/
theorem fermat_index_sieve {k : ℕ} (kp : 0<k)
    (special : ¬249∣k) (avoid : ∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣2^k-1) :
    ∀ m ∈ ([4,5,6,9,11,14,21,29,47,69,82,86,106,123,129,131,146,158,161,166,178,183,194,201,221,233,237,239,249,274,303,362,371,381,397,422,431,443,502,519,526,566,586,598,687,734,753,779,782,793,806,838,839,877,879,911,922,969,989,1013,1049,1054,1058,1077,1093,1114,1119,1121,1142] : List ℕ), ¬m∣k := by
  have period {m j : ℕ} (entry : j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ))
      (one : Nat.ModEq j (2^m) 1) (div : m∣k) : False := by
    obtain ⟨t,et⟩ := div
    have h := one.pow t
    rw [←pow_mul,←et,one_pow] at h
    have nonzero : 1≤2^k := Nat.one_le_pow k 2 (by decide)
    exact avoid j entry ((Nat.modEq_iff_dvd' nonzero).mp h.symm)
  intro m hm dv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact period (j:=15) (by decide) (by decide +kernel) dv
  · exact period (j:=31) (by decide) (by decide +kernel) dv
  · exact period (j:=21) (by decide) (by decide +kernel) dv
  · exact period (j:=511) (by decide) (by decide +kernel) dv
  · exact period (j:=23) (by decide) (by decide +kernel) dv
  · exact period (j:=381) (by decide) (by decide +kernel) dv
  · exact period (j:=337) (by decide) (by decide +kernel) dv
  · exact period (j:=233) (by decide) (by decide +kernel) dv
  · exact period (j:=4513) (by decide) (by decide +kernel) dv
  · exact period (j:=329) (by decide) (by decide +kernel) dv
  · exact period (j:=83) (by decide) (by decide +kernel) dv
  · exact period (j:=1293) (by decide) (by decide +kernel) dv
  · exact period (j:=107) (by decide) (by decide +kernel) dv
  · exact period (j:=93569) (by decide) (by decide +kernel) dv
  · exact period (j:=68033) (by decide) (by decide +kernel) dv
  · exact period (j:=263) (by decide) (by decide +kernel) dv
  · exact period (j:=1317) (by decide) (by decide +kernel) dv
  · exact period (j:=8061) (by decide) (by decide +kernel) dv
  · exact period (j:=5969) (by decide) (by decide +kernel) dv
  · exact period (j:=499) (by decide) (by decide +kernel) dv
  · exact period (j:=537) (by decide) (by decide +kernel) dv
  · exact period (j:=367) (by decide) (by decide +kernel) dv
  · exact period (j:=34341) (by decide) (by decide +kernel) dv
  · exact period (j:=22111) (by decide) (by decide +kernel) dv
  · exact period (j:=1327) (by decide) (by decide +kernel) dv
  · exact period (j:=1399) (by decide) (by decide +kernel) dv
  · exact period (j:=18809) (by decide) (by decide +kernel) dv
  · exact period (j:=479) (by decide) (by decide +kernel) dv
  · exact special dv
  · exact period (j:=3291) (by decide) (by decide +kernel) dv
  · exact period (j:=607) (by decide) (by decide +kernel) dv
  · exact period (j:=5433) (by decide) (by decide +kernel) dv
  · exact period (j:=2205967) (by decide) (by decide +kernel) dv
  · exact period (j:=16009) (by decide) (by decide +kernel) dv
  · exact period (j:=2383) (by decide) (by decide +kernel) dv
  · exact period (j:=4643) (by decide) (by decide +kernel) dv
  · exact period (j:=3449) (by decide) (by decide +kernel) dv
  · exact period (j:=887) (by decide) (by decide +kernel) dv
  · exact period (j:=1509) (by decide) (by decide +kernel) dv
  · exact period (j:=1039) (by decide) (by decide +kernel) dv
  · exact period (j:=4737) (by decide) (by decide +kernel) dv
  · exact period (j:=1699) (by decide) (by decide +kernel) dv
  · exact period (j:=26371) (by decide) (by decide +kernel) dv
  · exact period (j:=2393) (by decide) (by decide +kernel) dv
  · exact period (j:=6871) (by decide) (by decide +kernel) dv
  · exact period (j:=2203) (by decide) (by decide +kernel) dv
  · exact period (j:=3521) (by decide) (by decide +kernel) dv
  · exact period (j:=1559) (by decide) (by decide +kernel) dv
  · exact period (j:=2347) (by decide) (by decide +kernel) dv
  · exact period (j:=31721) (by decide) (by decide +kernel) dv
  · exact period (j:=6449) (by decide) (by decide +kernel) dv
  · exact period (j:=5867) (by decide) (by decide +kernel) dv
  · exact period (j:=26849) (by decide) (by decide +kernel) dv
  · exact period (j:=35081) (by decide) (by decide +kernel) dv
  · exact period (j:=12313) (by decide) (by decide +kernel) dv
  · exact period (j:=1823) (by decide) (by decide +kernel) dv
  · exact period (j:=8301) (by decide) (by decide +kernel) dv
  · exact period (j:=466487) (by decide) (by decide +kernel) dv
  · exact period (j:=31649) (by decide) (by decide +kernel) dv
  · exact period (j:=6079) (by decide) (by decide +kernel) dv
  · exact period (j:=33569) (by decide) (by decide +kernel) dv
  · exact period (j:=9489) (by decide) (by decide +kernel) dv
  · exact period (j:=53961) (by decide) (by decide +kernel) dv
  · exact period (j:=5033) (by decide) (by decide +kernel) dv
  · exact period (j:=43721) (by decide) (by decide +kernel) dv
  · exact period (j:=10029) (by decide) (by decide +kernel) dv
  · exact period (j:=2239) (by decide) (by decide +kernel) dv
  · exact period (j:=8969) (by decide) (by decide +kernel) dv
  · exact period (j:=17133) (by decide) (by decide +kernel) dv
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



/-- In an odd composite case the smaller seed has residue three modulo eight.
The larger prime has residue three for exponents 3p and one for p squared. -/
theorem odd_companion {p h : ℕ} (pp : p.Prime) (pb : 5≤p) (kind : h=3 ∨ h=p)
    (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) (p*h)).card=2) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) (p*h) ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (p*h)))
    (qp : ((2^p+1)/3).Prime) (qform : 2^p+1=3*((2^p+1)/3)) :
    let q := (2^p+1)/3
    ∃ s : ℕ, s.Prime ∧ 3<s ∧ q≠s ∧ q%8=3 ∧ s%8=(if h=3 then 3 else 1) ∧
      2^(p*h)+1=(if h=3 then 9 else 3)*q*s := by
  intro q
  have po := pp.odd_of_ne_two (by omega)
  have ho : Odd h := kind.elim (fun e => e ▸ (by decide : Odd 3)) (fun e => e ▸ po)
  have phpos : 0<p*h := Nat.mul_pos pp.pos ho.pos
  have p3 : ¬3∣p := fun d => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  have valp := padicValNat.eq_zero_of_not_dvd p3
  have val : 3^padicValNat 3 (2^(p*h)+1)=(if h=3 then 9 else 3) := by
    rw [odd_seed_valuation (po.mul ho),padicValNat.mul pp.ne_zero ho.pos.ne',valp]
    rcases kind with e|e
    · rw [e,padicValNat.self (by decide : 1<3)]; decide
    · rw [e,valp,if_neg (by omega : p≠3)]; decide
  obtain ⟨u,v,up,vp,ub,vb,ne,form⟩ := two_seed_factors phpos two bal
  rw [val] at form
  have qd : q∣2^(p*h)+1 := (show q∣2^p+1 by rw [qform]; exact dvd_mul_left ..).trans (old_seed ho)
  have div8 {m : ℕ} (hm : 3 ≤ m) : 8 ∣ 2^m := (pow_dvd_pow 2 hm : 2^3∣2^m)
  have d8 := div8 (m:=p) (by omega)
  have qm : q%8=3 := by change 2^p+1=3*q at qform; omega
  have qbig : 3<q := by
    have huge := Nat.pow_le_pow_right (by decide : 0<2) pb
    change 2^p+1=3*q at qform
    omega
  have no3 : ¬q∣3 := fun hd => by have := Nat.le_of_dvd (by decide : 0<3) hd; omega
  have nc : ¬q∣(if h=3 then 9 else 3) := by
    split
    · exact fun d => no3 (qp.dvd_of_dvd_pow (n:=2) d)
    · exact no3
  change Nat.Prime q at qp
  rw [form] at qd
  have splitpair : q∣u ∨ q∣v := by simpa only [qp.dvd_mul,nc,false_or] using qd
  obtain ⟨s,sp,sb,qs,ff⟩ : ∃ s : ℕ, s.Prime ∧ 3<s ∧ q≠s ∧
      2^(p*h)+1=(if h=3 then 9 else 3)*q*s := by
    rcases splitpair with d|d
    · have e : q=u := (Nat.prime_dvd_prime_iff_eq qp up).mp d
      exact ⟨v,vp,vb,e ▸ ne,e ▸ form⟩
    · have e : q=v := (Nat.prime_dvd_prime_iff_eq qp vp).mp d
      exact ⟨u,up,ub,e ▸ ne.symm,by rw [e]; simpa only [mul_right_comm] using form⟩
  refine ⟨s,sp,sb,qs,qm,?_,ff⟩
  have dm := div8 (m:=p*h) (by have := Nat.mul_le_mul pb ho.pos; omega)
  have one : (2^(p*h)+1)%8=1 := by omega
  rw [ff,Nat.mul_mod,Nat.mul_mod _ q,qm] at one
  by_cases eh : h=3
  · simp only [if_pos eh] at one ⊢
    exact (by decide : ∀ i : Fin 8, (9%8*3%8*i.val)%8=1 → i.val=3) ⟨s%8,Nat.mod_lt _ (by decide)⟩ one
  · simp only [if_neg eh] at one ⊢
    exact (by decide : ∀ i : Fin 8, (3%8*3%8*i.val)%8=1 → i.val=1) ⟨s%8,Nat.mod_lt _ (by decide)⟩ one

/-- An odd exponent makes -2 a square at every odd prime divisor of its seed. -/
theorem odd_root_mod_eight {a q : ℕ} (odd : Odd a) (qp : q.Prime) (big : 3<q) (hd : q∣2^a+1) :
    q%8=1 ∨ q%8=3 := by
  let _ : Fact q.Prime := ⟨qp⟩
  obtain ⟨t,et⟩ := odd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have flip : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  apply (ZMod.exists_sq_eq_neg_two_iff (by omega : q≠2)).mp
  refine ⟨(2:ZMod q)^(t+1),?_⟩
  rw [←pow_add,show t+1+(t+1)=a+1 by omega,pow_succ,flip]
  ring

/-- The two roots at an odd prime exponent have opposite residues among
one and three modulo eight. -/
theorem prime_seed_residues {p u v : ℕ} (odd : Odd p) (pb : 5≤p)
    (up : u.Prime) (vp : v.Prime) (ub : 3<u) (vb : 3<v) (form : 2^p+1=3*u*v) :
    (u%8=1 ∧ v%8=3) ∨ (u%8=3 ∧ v%8=1) := by
  have du : u∣2^p+1 := form ▸ ((dvd_mul_left u 3).mul_right v)
  have dv : v∣2^p+1 := form ▸ dvd_mul_left v _
  have hu := odd_root_mod_eight odd up ub du
  have hv := odd_root_mod_eight odd vp vb dv
  have de : 8∣2^p := (pow_dvd_pow 2 (by omega : 3≤p) : 2^3∣2^p)
  have m : (2^p+1)%8=1 := by omega
  rw [form,Nat.mul_mod,Nat.mul_mod 3 u] at m
  rcases hu with h|h <;> rcases hv with g|g <;> simp only [h,g] at m ⊢ <;> norm_num at *

/-- Odd multiples carry every obstruction already present in the initial seed. -/
theorem odd_seed_sieve {a : ℕ} (odd : Odd a) (dis : Disjoint ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a) ({7,17,67,83,331,661} : Finset ℕ))
    (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a)) : ∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣a := by
  have P := primes_in_support a
  have hP := fun p hp => And.intro (P p hp).1 (show p≠2 by have := (P p hp).2; omega)
  obtain ⟨_,start,_⟩ := facts hP (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  exact obstruction_indices P dis bal odd fun p pp pb pd => start p pp (by omega) (by simp; omega) pd

/-- Every odd seed prime p used as the base of an odd composite exponent
must give a prime q=(2^p+1)/3. The prime factors of 2^(p-2)+1 above three
are then forced successors of q. -/
theorem odd_double_seed {p h : ℕ} (pp : p.Prime) (pb : 5≤p) (oh : Odd h) (hb : 3≤h)
    (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) (p*h)).card=2) (dis : Disjoint ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (p*h)) ({7,17,67,83,331,661} : Finset ℕ))
    (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) (p*h) ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (p*h))) :
    ((2^p+1)/3).Prime ∧ 2^p+1=3*((2^p+1)/3) ∧
    ∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣p-2 := by
  have po := pp.odd_of_ne_two (by omega)
  have sq := simple_of_balance bal
  have small := inherit_simple sq (old_seed oh)
  have grow := new_root (by omega : 0<p) oh hb (Or.inl (by omega)) sq
  have pos := roots_pos (by omega : 2≤p) (by omega) small
  have one : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) p).card=1 := by omega
  obtain ⟨q,onlyq⟩ := Finset.card_eq_one.mp one
  have qm : q∈(fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) p := by rw [onlyq]; exact Finset.mem_singleton_self _
  obtain ⟨mem,qb⟩ := Finset.mem_filter.mp qm
  have qp := Nat.prime_of_mem_primeFactors mem
  have p3 : ¬3∣p := fun dv => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv)
  have form := seed_singleton_form ((Even.pow_of_ne_zero (by decide : Even 2) (by omega : p≠0)).add_one)
    onlyq (by simpa [pow_two] using small q qp qb)
  rw [odd_seed_valuation po,padicValNat.eq_zero_of_not_dvd p3] at form
  simp only [Nat.add_zero,pow_one] at form
  have eq : (2^p+1)/3=q := by omega
  rw [eq]
  refine ⟨qp,form,?_⟩
  have P := primes_in_support (p*h)
  have hP := fun t ht => And.intro (P t ht).1 (show t≠2 by have := (P t ht).2; omega)
  obtain ⟨follow,start,_⟩ := facts hP (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  have qin := start q qp (by omega) (by simp; omega)
    ((Nat.dvd_of_mem_primeFactors mem).trans (old_seed oh))
  have oe : Odd (p-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp po; omega)
  apply obstruction_indices P dis bal oe
  intro t tp tb dt
  have power : 2^(p-2)*4=2^p := by
    calc
      _ = 2^(p-2)*2^2 := by norm_num
      _ = _ := by rw [←pow_add,show p-2+2=p by omega]
  have identity : (2^(p-2)+1)*4=3*(q+1) := by omega
  have dv := dt.mul_right 4
  rw [identity] at dv
  have not3 : ¬t∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega
  exact follow t tp (by omega) (by simp; omega) q qin ((tp.dvd_mul.mp dv).resolve_left not3)

/-- A mixed even exponent has a Fermat prime in its support. Its successor
picks up the prime factors of 2^(2^k-1)+1, giving the index sieve. -/
theorem mixed_index {k r : ℕ} (kp : 0<k) (odd : Odd r)
    (fp : (2^(2^k)+1).Prime) (dis : Disjoint ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (2^k*r)) ({7,17,67,83,331,661} : Finset ℕ))
    (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) (2^k*r) ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (2^k*r))) :
    ∀ m ∈ ([4,5,6,9,11,14,21,29,47,69,82,86,106,123,129,131,146,158,161,166,178,183,194,201,221,233,237,239,249,274,303,362,371,381,397,422,431,443,502,519,526,566,586,598,687,734,753,779,782,793,806,838,839,877,879,911,922,969,989,1013,1049,1054,1058,1077,1093,1114,1119,1121,1142] : List ℕ), ¬m∣k := by
  let F := 2^(2^k)+1
  have d2 : 2≤2^k := Nat.le_self_pow kp.ne' _
  have fb : 3<F := by dsimp [F]; have := Nat.pow_le_pow_right (by decide : 0<2) d2; omega
  have P := primes_in_support (2^k*r)
  have hP := fun p hp => And.intro (P p hp).1 (show p≠2 by have := (P p hp).2; omega)
  obtain ⟨follow,start,_⟩ := facts hP (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  have fm := start F fp (by omega) (by simp; omega) (old_seed odd)
  have de := Nat.even_iff.mp (Even.pow_of_ne_zero (by decide : Even 2) kp.ne')
  have oe : Odd (2^k-1) := Nat.odd_iff.mpr (by omega)
  have power : 2^(2^k-1)*2=2^(2^k) := by
    rw [←pow_succ,show 2^k-1+1=2^k by omega]
  have iden : (2^(2^k-1)+1)*2=F+1 := by dsimp [F]; omega
  have divides {q : ℕ} (hd : q∣2^(2^k-1)+1) : q∣F+1 := iden ▸ hd.mul_right 2
  have special : ¬249∣k := by
    intro dv
    have step {d q : ℕ} (mod : Nat.ModEq d (2^249) 1) (qd : q∣2^d+1) : q∣F+1 := by
      obtain ⟨z,ez⟩ := dv
      have hm := mod.pow z
      rw [←pow_mul,←ez,one_pow] at hm
      have dd := (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mp hm.symm
      obtain ⟨t,et⟩ := dd
      have oddT : Odd t := (Nat.odd_mul.mp (et ▸ oe)).2
      exact divides (qd.trans (et ▸ old_seed oddT))
    have d43 := step (d:=7) (q:=43) (by decide +kernel) (by decide +kernel)
    have d37409 := step (d:=1169) (q:=37409) (by decide +kernel) (by decide +kernel)
    have p37409 : Nat.Prime 37409 := by norm_num
    have m37409 := follow 37409 p37409 (by decide) (by decide) F fm d37409
    obtain ⟨_,_,uniq,_⟩ := facts hP (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
    have same := uniq 43 (by decide) (by decide) (by decide) F fm 37409 m37409 d43 (by decide)
    have five : 5≤k := (by decide : 5≤249).trans (Nat.le_of_dvd kp dv)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_right (by decide : 0<2) five)
    change 4294967296≤2^(2^k) at big
    dsimp [F] at same; omega
  apply fermat_index_sieve kp special (obstruction_indices P dis bal oe ?_)
  intro p pp pb pd
  exact follow p pp (by omega) (by simp; omega) F fm (divides pd)

/-- The second prime in a mixed even seed is its explicit cyclotomic quotient. -/
theorem fermat_cofactor {k r : ℕ} (kp : 0<k) (odd : Odd r) (fp : (2^(2^k)+1).Prime)
    (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) (2^k*r)).card=2) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) (2^k*r) ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (2^k*r))) :
    let F := 2^(2^k)+1
    let G := (2^(2^k*r)+1)/F
    G.Prime ∧ 3<G ∧ F≠G ∧ 2^(2^k*r)+1=F*G := by
  intro F G
  have ap : 0<2^k*r := Nat.mul_pos (by positivity) odd.pos
  have ev : Even (2^k*r) := (Even.pow_of_ne_zero (by decide : Even 2) kp.ne').mul_right _
  obtain ⟨u,v,up,vp,ub,vb,ne,form⟩ := two_seed_factors ap two bal
  rw [even_seed_valuation ev,pow_zero,one_mul] at form
  have fd : F∣u*v := form ▸ old_seed odd
  rcases fp.dvd_mul.mp fd with d | d
  · have e : F=u := (Nat.prime_dvd_prime_iff_eq fp up).mp d
    have g : G=v := by dsimp [G]; rw [form,←e,Nat.mul_div_cancel_left _ fp.pos]
    exact ⟨g ▸ vp,g ▸ vb,by rwa [e,g],by rwa [e,g]⟩
  · have e : F=v := (Nat.prime_dvd_prime_iff_eq fp vp).mp d
    have g : G=u := by dsimp [G]; rw [form,←e,Nat.mul_div_cancel _ fp.pos]
    exact ⟨g ▸ up,g ▸ ub,by rw [e,g];exact ne.symm,by rw [e,g,Nat.mul_comm v u]; exact form⟩

/-- The complementary prime in a mixed even exponent has order twice the
entire exponent. The Fermat prime has the smaller, power-of-two order. -/
theorem mixed_cofactor_order {k r : ℕ} (kp : 0<k) (ro : Odd r) (rp : r.Prime)
    (fp : (2^(2^k)+1).Prime) {G : ℕ} (gp : G.Prime) (_ne : 2^(2^k)+1≠G)
    (form : 2^(2^k*r)+1=(2^(2^k)+1)*G) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) (2^k*r) ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) (2^k*r))) :
    orderOf (2:ZMod G)=2*(2^k*r) ∧ 2*(2^k*r)∣G-1 := by
  let a := 2^k*r
  have ap : 0<a := Nat.mul_pos (by positivity) ro.pos
  have ev : Even a := (Even.pow_of_ne_zero (by decide : Even 2) kp.ne').mul_right _
  have sf := squarefree_of_low_valuation ap bal (by rw [even_seed_valuation ev]; decide)
  obtain ⟨q,qp,qd,ord,factor⟩ := prime_of_odd_layer (a:=a) (s:=a) (v:=1) ap (by decide) (by simp) sf
  rw [form] at qd
  rcases qp.dvd_mul.mp qd with small|big
  · have eq := (Nat.prime_dvd_prime_iff_eq qp fp).mp small
    subst q
    have sm := (fermat_prime_order fp (dvd_refl _)).1
    rw [sm,pow_succ] at ord
    change 2^k*2=(2^k*r)*2 at ord
    have ep : (0:ℕ)<2^k := by positivity
    have er : r=1 := by nlinarith [rp.two_le,Nat.mul_le_mul_left (2^k) rp.two_le]
    exact (rp.ne_one er).elim
  · have eq := (Nat.prime_dvd_prime_iff_eq qp gp).mp big
    subst q
    simpa only [a,Nat.mul_comm 2 (2^k*r)] using And.intro ord factor

/-- Every odd exponent in the two-root branch has one of three prime shapes.
The collision at index 27 and the small root counts remove the finite exceptions. -/
theorem odd_exponent_shapes {a : ℕ} (odd : Odd a) (two : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a).card=2)
    (dis : Disjoint ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a) ({7,17,67,83,331,661} : Finset ℕ)) (bal : (fun (a : ℕ) (Q : Finset ℕ) => (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)) a ((fun a : ℕ => (fun s : Finset ℕ => s ∪ Finset.biUnion s (fun p => Finset.filter (3 < ·) (Nat.primeFactors (p+1))))^[a+1] ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) a)) a)) :
    (a.Prime ∧ 5≤a) ∨ ∃ p : ℕ, p.Prime ∧ 5≤p ∧ (a=p*3 ∨ a=p*p) := by
  have avoid := odd_seed_sieve odd dis bal
  have one : a≠1 := by rintro rfl; exact (by decide +kernel : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) 1).card≠2) two
  have three : a≠3 := by rintro rfl; exact (by decide +kernel : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) 3).card≠2) two
  have nine : a≠9 := by rintro rfl; exact (by decide +kernel : ((fun a : ℕ => Finset.filter (3 < ·) (Nat.primeFactors (2^a+1))) 9).card≠2) two
  have sm3 := avoid 15 (by decide)
  have sm7 := avoid 21 (by decide)
  have sm9 := avoid 27 (by decide)
  have oa := Nat.odd_iff.mp odd
  have large : 5≤a := by omega
  by_cases d3 : 3∣a
  · have hi : 27<a := by
      by_contra! small
      have tab : ∀ i : Fin 28, Odd i.val → 3∣i.val →
          i.val=3 ∨ i.val=9 ∨ 15∣i.val ∨ 21∣i.val ∨ 27∣i.val := by decide +kernel
      rcases tab ⟨a,by omega⟩ odd d3 with h|h|h|h|h
      · exact three h
      · exact nine h
      · exact sm3 h
      · exact sm7 h
      · exact sm9 h
    obtain ⟨p,pp,pb,eq⟩ := odd_multiple_three odd hi d3 two bal
    exact Or.inr ⟨p,pp,pb,Or.inl eq⟩
  · rcases prime_or_prime_square (by omega : 1<a) (at_most_three_divisors odd d3 two bal) with h|⟨p,pp,eq⟩
    · exact Or.inl ⟨h,large⟩
    · have po := pp.two_le
      have pb : 5≤p := by by_contra! h; interval_cases p <;> omega
      exact Or.inr ⟨p,pp,pb,Or.inr eq⟩

end OMA.TwoRootBalance

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H1_R1

open Finset OMA.TwoRootBalance

/-- Bound an odd prime exponent when its seed is three times two distinct primes. -/
def H1 : Prop := ∃ B : ℕ, ∀ (p u v : ℕ) (Q : Finset ℕ),
    p.Prime → 5≤p → u.Prime → v.Prime → 3<u → 3<v → u≠v → 2^p+1=3*u*v →
    ((u%8=1 ∧ v%8=3) ∨ (u%8=3 ∧ v%8=1)) →
    (∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣p) →
    (∀ x ∈ Q, Nat.Prime x ∧ 3<x) → Disjoint Q ({7,17,67,83,331,661} : Finset ℕ) →
    (2^(p)+1)*8192*(∏ x ∈ Q, (x+1)) = 2^((p)+1)*6561*(∏ x ∈ Q, x) → p≤B

/-- Bound the prime p in the two odd composite families. The first seed is
explicit and the residue of the other prime separates the two families. -/
def H2 : Prop := ∃ B : ℕ, ∀ (p h s : ℕ) (Q : Finset ℕ),
    let q := (2^p+1)/3
    p.Prime → 5≤p → (h=3 ∨ h=p) → q.Prime → s.Prime → 3<s → q≠s →
    2^p+1=3*q → q%8=3 → s%8=(if h=3 then 3 else 1) →
    2^(p*h)+1=(if h=3 then 9 else 3)*q*s →
    (∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣p*h) →
    (∀ j ∈ ([15,21,23,25,27,31,33,37,41,51,57,59,77,83,95,97,107,131,133,143,149,159,173,201,209,221,233,241,245,261,263,267,283,293,319,329,331,337,367,377,381,395,419,421,455,479,499,511,537,607,887,1039,1293,1317,1327,1399,1509,1559,1699,1823,2203,2239,2347,2383,2393,3291,3449,3521,4513,4643,4737,5033,5433,5867,5969,6079,6449,6871,8061,8301,8969,9489,10029,12313,16009,17133,18809,22111,26371,26849,31649,31721,33569,34341,35081,43721,53961,68033,93569,466487,2205967] : List ℕ), ¬j∣p-2) →
    (∀ x ∈ Q, Nat.Prime x ∧ 3<x) → Disjoint Q ({7,17,67,83,331,661} : Finset ℕ) →
    (2^(p*h)+1)*8192*(∏ x ∈ Q, (x+1)) = 2^((p*h)+1)*6561*(∏ x ∈ Q, x) → p≤B

/-- Bound the index of a Fermat number with precisely two distinct prime factors,
each of the full Fermat order. -/
def H3 : Prop := ∃ B : ℕ, ∀ (k u v : ℕ) (Q : Finset ℕ),
    0<k → u.Prime → v.Prime → 3<u → 3<v → u≠v → 2^(2^k)+1=u*v →
    orderOf (2:ZMod u)=2^(k+1) → 2^(k+1)∣u-1 →
    orderOf (2:ZMod v)=2^(k+1) → 2^(k+1)∣v-1 →
    (∀ x ∈ Q, Nat.Prime x ∧ 3<x) → Disjoint Q ({7,17,67,83,331,661} : Finset ℕ) →
    (2^(2^k)+1)*8192*(∏ x ∈ Q, (x+1)) = 2^((2^k)+1)*6561*(∏ x ∈ Q, x) → k≤B

/-- Bound a mixed even exponent when both its Fermat factor and complementary
cyclotomic factor are prime and the index passes the successor sieve. -/
def H4 : Prop := ∃ B : ℕ, ∀ (k r : ℕ) (Q : Finset ℕ),
    let F := 2^(2^k)+1
    let G := (2^(2^k*r)+1)/F
    0<k → Odd r → r.Prime → F.Prime → G.Prime → 3<G → F≠G → 2^(2^k*r)+1=F*G →
    orderOf (2:ZMod G)=2*(2^k*r) → 2*(2^k*r)∣G-1 →
    (∀ m ∈ ([4,5,6,9,11,14,21,29,47,69,82,86,106,123,129,131,146,158,161,166,178,183,194,201,221,233,237,239,249,274,303,362,371,381,397,422,431,443,502,519,526,566,586,598,687,734,753,779,782,793,806,838,839,877,879,911,922,969,989,1013,1049,1054,1058,1077,1093,1114,1119,1121,1142] : List ℕ), ¬m∣k) →
    (∀ x ∈ Q, Nat.Prime x ∧ 3<x) → Disjoint Q ({7,17,67,83,331,661} : Finset ℕ) →
    (2^(2^k*r)+1)*8192*(∏ x ∈ Q, (x+1)) = 2^((2^k*r)+1)*6561*(∏ x ∈ Q, x) → k≤B ∧ r≤B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  rintro ⟨B1,b1⟩ ⟨B2,b2⟩ ⟨B3,b3⟩ ⟨B4,b4⟩
  let M := 27+B1+B2+B3+B4
  have m1 : B1≤M := by dsimp [M]; omega
  have m2 : B2≤M := by dsimp [M]; omega
  have m3 : B3≤M := by dsimp [M]; omega
  have m4 : B4≤M := by dsimp [M]; omega
  have m27 : 27≤M := by dsimp [M]; omega
  refine ⟨M+M*M+2^M*M,?_⟩
  intro a
  dsimp only
  intro two dis bal shape
  by_cases little : a≤27
  · omega
  have large : 27<a := by omega
  have P := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.primes_in_support a
  rcases Nat.even_or_odd a with ev | odd
  · obtain ⟨k,r,ro,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
    have kp : 0<k := by
      by_contra! z
      have : k=0 := by omega
      rw [this,pow_zero,one_mul] at eq
      exact (Nat.not_odd_iff_even.mpr (eq ▸ ev)) ro
    rcases shape k r kp ro eq with one|⟨rp,fp,_⟩
    · subst r
      rw [mul_one] at eq
      subst a
      obtain ⟨u,v,up,vp,ub,vb,ne,ff⟩ := two_seed_factors (by positivity) two bal
      rw [even_seed_valuation ev,pow_zero,one_mul] at ff
      have du := fermat_prime_order up (ff ▸ dvd_mul_right u v)
      have dv := fermat_prime_order vp (ff ▸ dvd_mul_left v u)
      have kb := b3 k u v _ kp up vp ub vb ne ff du.1 du.2 dv.1 dv.2 P dis bal
      have pow := Nat.pow_le_pow_right (by decide : 0<2) (kb.trans m3)
      have oneM : 1≤M := by omega
      have le := Nat.mul_le_mul_left (2^M) oneM
      simp only [Nat.mul_one] at le
      omega
    · subst a
      obtain ⟨gp,gb,ne,form⟩ := fermat_cofactor kp ro fp two bal
      have sieve := mixed_index kp ro fp dis bal
      have leg := mixed_cofactor_order kp ro rp fp gp ne form bal
      obtain ⟨kl,rl⟩ := b4 k r _ kp ro rp fp gp gb ne form leg.1 leg.2 sieve P dis bal
      have pow := Nat.pow_le_pow_right (by decide : 0<2) (kl.trans m4)
      have le := Nat.mul_le_mul pow (rl.trans m4)
      omega
  · have sieve := odd_seed_sieve odd dis bal
    have composite (p h : ℕ) (pp : p.Prime) (pb : 5≤p) (kind : h=3 ∨ h=p) (eq : a=p*h) :
        a≤M+M*M+2^M*M := by
      subst a
      have oh := kind.elim (fun e => e ▸ (by decide : Odd 3)) (fun e => e ▸ pp.odd_of_ne_two (by omega))
      have hb : 3≤h := by rcases kind with e|e <;> omega
      obtain ⟨qp,qform,shift⟩ := odd_double_seed pp pb oh hb two dis bal
      obtain ⟨s,sp,sb,ne,qmod,smod,form⟩ := odd_companion pp pb kind two bal qp qform
      have bound := b2 p h s _ pp pb kind qp sp sb ne qform qmod smod form sieve shift P dis bal
      have hh : h≤M := by rcases kind with e|e <;> omega
      have mx := Nat.mul_le_mul (bound.trans m2) hh
      omega
    rcases odd_exponent_shapes odd two dis bal with ⟨prime,pb⟩|⟨p,pp,pb,kind⟩
    · obtain ⟨u,v,up,vp,ub,vb,ne,form⟩ := two_seed_factors odd.pos two bal
      have three : ¬3∣a := fun dv => (show 3≠a by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv)
      rw [odd_seed_valuation odd,padicValNat.eq_zero_of_not_dvd three] at form
      simp only [Nat.add_zero,pow_one] at form
      have residues := prime_seed_residues odd pb up vp ub vb form
      have bound := b1 a u v _ prime pb up vp ub vb ne form residues sieve P dis bal
      omega
    · rcases kind with eq|eq
      · exact composite p 3 pp pb (Or.inl rfl) eq
      · exact composite p p pp pb (Or.inr rfl) eq

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H1_R1
