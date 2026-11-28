import OMAReductions.R_oeis_a397683_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.GRewrite

-- uses note #151292
/-!
# A reciprocal-pair sieve for OEIS A397683

This uses the parametrization of adjacent squares in AlfredMelson's desk
note #151292. For b=a+1, there is a second consecutive pair a⁻¹,b/a.
At one distinguished prime dividing the desired order it is enough to
exclude a from the proper subgroup. If b belongs to this subgroup, b/a
cannot belong to it. Only the other prime divisors require both tests.
-/

namespace A397683Reciprocal

open Polynomial Finset

lemma parameter {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (S : Finset ℕ) (e : ℕ → ℕ) (r : ℕ) (he : ∀ j ∈ S, e j ≠ 0)
    (small : 3 + (∑ j ∈ S, 2*e j) + (∑ j ∈ S.erase r, 4*e j) < p) :
    ∃ t : ZMod p, t ≠ 0 ∧ t^2-1 ≠ 0 ∧ t^2+1 ≠ 0 ∧
      (∀ j ∈ S, (t^2-1)^(e j) ≠ (2*t)^(e j)) ∧
      ∀ j ∈ S.erase r, (t^2+1)^(e j) ≠ (2*t)^(e j) ∧
        (t^2+1)^(e j) ≠ (t^2-1)^(e j) := by
  classical
  let A : (ZMod p)[X] := X^2-1
  let B : (ZMod p)[X] := X^2+1
  let D : (ZMod p)[X] := 2*X
  let F (j : ℕ) := A^e j-D^e j
  let G (j : ℕ) := (B^e j-D^e j)*(B^e j-A^e j)
  let P := X*A*(∏ j ∈ S, F j)*(∏ j ∈ S.erase r, G j)
  have two : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast fun z => h ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  have a0 : A.eval 0 = -1 := by simp [A]
  have b0 : B.eval 0 = 1 := by simp [B]
  have d0 : D.eval 0 = 0 := by simp [D]
  have a1 : A.eval 1 = 0 := by simp [A]
  have b1 : B.eval 1 = 2 := by norm_num [B]
  have na : A ≠ 0 := by intro h; simp [h] at a0
  have nf (j) (hj : j ∈ S) : F j ≠ 0 := by
    intro h
    have z := congrArg (Polynomial.eval (0 : ZMod p)) h
    simp [F,a0,d0,zero_pow (he j hj)] at z
  have ng (j) (hj : j ∈ S.erase r) : G j ≠ 0 := by
    have hpos := he j (Finset.mem_of_mem_erase hj)
    apply mul_ne_zero
    · intro h
      have z := congrArg (Polynomial.eval (0 : ZMod p)) h
      simp [b0,d0,zero_pow hpos] at z
    · intro h
      have z := congrArg (Polynomial.eval (1 : ZMod p)) h
      simp [b1,a1,zero_pow hpos,pow_ne_zero _ two] at z
  have np : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero na)
    (Finset.prod_ne_zero_iff.mpr nf)) (Finset.prod_ne_zero_iff.mpr ng)
  have da : A.natDegree ≤ 2 := by dsimp [A]; compute_degree
  have db : B.natDegree ≤ 2 := by dsimp [B]; compute_degree
  have dd : D.natDegree ≤ 2 := by dsimp [D]; compute_degree; decide
  have bound {U V : (ZMod p)[X]} (u : U.natDegree ≤ 2) (v : V.natDegree ≤ 2) (d : ℕ) :
      (U^d-V^d).natDegree ≤ 2*d := by
    apply (natDegree_sub_le _ _).trans
    apply max_le <;> apply natDegree_pow_le.trans
    · nlinarith [Nat.mul_le_mul_right d u]
    · nlinarith [Nat.mul_le_mul_right d v]
  have dg (j) : (G j).natDegree ≤ 4*e j := by
    apply natDegree_mul_le.trans
    linarith [bound db dd (e j),bound db da (e j)]
  have deg : P.natDegree ≤ 3 + (∑ j ∈ S, 2*e j) + (∑ j ∈ S.erase r, 4*e j) := by
    dsimp only [P]
    grw [natDegree_mul_le,natDegree_mul_le,natDegree_mul_le,natDegree_X,da,
      natDegree_prod_le,Finset.sum_le_sum (fun j _ => bound da dd (e j)),
      natDegree_prod_le,Finset.sum_le_sum (fun j _ => dg j)]
  obtain ⟨t,ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card P np
    (by simpa [Cardinal.mk_fintype] using deg.trans_lt small)
  have plus : t^2+1 ≠ 0 := by
    intro h
    have sq : IsSquare (-1 : ZMod p) := ⟨t,by linear_combination -h⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) hp4
  simp [P,F,G,A,B,D,sub_ne_zero,Polynomial.eval_prod,Finset.prod_ne_zero_iff] at ht
  refine ⟨t,?_,?_,plus,?_,?_⟩ <;> simp_all [sub_ne_zero]

theorem order_pair {p N : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hN : p-1 = 2*N) (r : ℕ)
    (small : 3 + (∑ j ∈ N.primeFactors, 2*(2*(N/j))) +
      (∑ j ∈ N.primeFactors.erase r, 4*(2*(N/j))) < p) :
    ∃ a : ZMod p, a ≠ 0 ∧ a+1 ≠ 0 ∧ orderOf a = N ∧ orderOf (a+1) = N := by
  have pn : 0 < N := by omega
  have pos (j : ℕ) (hj : j ∈ N.primeFactors) : 2*(N/j) ≠ 0 := by
    have h := Nat.div_pos (Nat.le_of_dvd pn (Nat.dvd_of_mem_primeFactors hj))
      (Nat.prime_of_mem_primeFactors hj).pos
    omega
  obtain ⟨t,ht,ha,hb,hA,hBC⟩ := parameter hp4 N.primeFactors _ r pos small
  have two : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast fun z => h ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  let den := 2*t
  have hd : den ≠ 0 := mul_ne_zero two ht
  let x := (t^2-1)/den
  let y := (t^2+1)/den
  let a := x^2
  let b := y^2
  have hx : x ≠ 0 := div_ne_zero ha hd
  have hy : y ≠ 0 := div_ne_zero hb hd
  have an : a ≠ 0 := pow_ne_zero _ hx
  have bn : b ≠ 0 := pow_ne_zero _ hy
  have shift : a+1=b := by dsimp [a,b,x,y,den]; field_simp; ring
  have full (w : ZMod p) (hw : w ≠ 0) : (w^2)^N = 1 := by
    rw [← pow_mul,← hN]; exact ZMod.pow_card_sub_one_eq_one hw
  have test (w : ZMod p) (d : ℕ) (ne : w^d ≠ den^d) : (w/den)^d ≠ 1 := by
    rw [div_pow]; intro h
    exact ne ((div_eq_one_iff_eq (pow_ne_zero _ hd)).mp h)
  have goodA (j : ℕ) (hj : j ∈ N.primeFactors) : a^(N/j) ≠ 1 := by
    change (x^2)^(N/j) ≠ 1
    rw [← pow_mul]
    exact test _ _ (hA j hj)
  have ord (w : ZMod p) (hw : w^N=1) (hb' : ∀ j ∈ N.primeFactors, w^(N/j) ≠ 1) :
      orderOf w = N := by
    apply orderOf_eq_of_pow_and_pow_div_prime pn hw
    intro j hj hdiv
    exact hb' j (Nat.mem_primeFactors.mpr ⟨hj,hdiv,pn.ne'⟩)
  have oa : orderOf a = N := ord a (full x hx) goodA
  by_cases br : b^(N/r) ≠ 1
  · refine ⟨a,an,shift ▸ bn,oa,?_⟩
    rw [shift]
    apply ord b (full y hy)
    intro j hj
    by_cases eq : j = r
    · simpa [eq] using br
    · change (y^2)^(N/j) ≠ 1
      rw [← pow_mul]
      exact test _ _ (hBC j (Finset.mem_erase.mpr ⟨eq,hj⟩)).1
  · replace br := not_ne_iff.mp br
    have cs : a⁻¹+1 = b/a := by rw [← shift]; field_simp; ring
    refine ⟨a⁻¹,inv_ne_zero an,cs ▸ div_ne_zero bn an,?_,?_⟩
    · let u := Units.mk0 a an
      change orderOf (↑u⁻¹ : ZMod p) = N
      rw [orderOf_units,orderOf_inv,← orderOf_units]
      exact oa
    · rw [cs]
      apply ord (b/a) (by rw [div_pow,full y hy,full x hx,div_one])
      intro j hj eq
      have eq' : b^(N/j) = a^(N/j) :=
        (div_eq_one_iff_eq (pow_ne_zero _ an)).mp (div_pow b a (N/j) ▸ eq)
      by_cases jr : j = r
      · subst j
        exact goodA r hj (eq'.symm.trans br)
      · have ne := (hBC j (Finset.mem_erase.mpr ⟨jr,hj⟩)).2
        change (y^2)^(N/j) = (x^2)^(N/j) at eq'
        simp only [← pow_mul] at eq'
        change ((t^2+1)/den)^(2*(N/j)) = ((t^2-1)/den)^(2*(N/j)) at eq'
        rw [div_pow,div_pow] at eq'
        exact ne ((div_left_inj' (pow_ne_zero _ hd)).mp eq')

lemma negate_odd_pair {p N : ℕ} [Fact p.Prime] (hp4 : p%4 = 3) (hN : p-1 = 2*N)
    (h : ∃ a : ZMod p, a ≠ 0 ∧ a+1 ≠ 0 ∧ orderOf a = N ∧ orderOf (a+1) = N) :
    ∃ z : ZMod p, IsUnit z ∧ IsUnit (z+1) ∧
      orderOf z = p-1 ∧ orderOf (z+1) = p-1 := by
  obtain ⟨a,ha,hb,hda,hdb⟩ := h
  have oddN : Odd N := ⟨N/2,by omega⟩
  have neg (x : ZMod p) (hx : orderOf x = N) : orderOf (-x) = p-1 := by
    have e : orderOf (-1 : ZMod p) = 2 := by
      rw [orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg (by omega)]
    have co : (orderOf (-1 : ZMod p)).Coprime (orderOf x) := by
      rw [e,hx]; exact oddN.coprime_two_left
    rw [← neg_one_mul x,(Commute.all (-1 : ZMod p) x).orderOf_mul_eq_mul_orderOf_of_coprime co,
      e,hx,hN]
  have sh : -(a+1)+1 = -a := by ring
  exact ⟨-(a+1),(isUnit_iff_ne_zero.mpr hb).neg,sh ▸ (isUnit_iff_ne_zero.mpr ha).neg,
    neg _ hdb,sh ▸ neg _ hda⟩

/-- All odd prime powers as half-orders, including powers of three. -/
theorem prime_power_half_order {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q)
    (hp7 : 7 < p) (hpq : p = 2*q^(k+1)+1) :
    ∃ z : ZMod p, IsUnit z ∧ IsUnit (z+1) ∧ orderOf z = p-1 ∧ orderOf (z+1) = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have oddN : Odd (q^(k+1)) := ho.pow
  have h4 : p%4=3 := by obtain ⟨w,hw⟩ := oddN; omega
  have hpN : p-1=2*q^(k+1) := by omega
  apply negate_odd_pair h4 hpN
  apply order_pair h4 hpN q
  have div : q^(k+1)/q = q^k := by rw [pow_succ,Nat.mul_div_cancel _ hq.pos]
  rw [Nat.primeFactors_prime_pow (by omega : k+1 ≠ 0) hq]
  simp only [Finset.sum_singleton,Finset.erase_singleton,Finset.sum_empty,
    Nat.add_zero,div]
  have q3 : 3 ≤ q := hq.odd_iff.mp ho
  have pos : 0 < q^k := pow_pos hq.pos _
  rw [pow_succ] at hpq
  by_cases e : q^k = 1
  · omega
  · have ge : 3 * q^k ≤ q * q^k := Nat.mul_le_mul_right _ q3
    nlinarith

/-- Half-orders with prime support 3 and one prime at least 19 also meet
the sieve once the half-order exceeds 57. -/
theorem three_and_large_prime {p N ℓ : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hN : p-1=2*N)
    (large : 57 < N) (hl : 19 ≤ ℓ) (support : N.primeFactors = {3,ℓ}) :
    ∃ z : ZMod p, IsUnit z ∧ IsUnit (z+1) ∧ orderOf z = p-1 ∧ orderOf (z+1) = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply negate_odd_pair hp4 hN
  apply order_pair hp4 hN 3
  have ne : 3 ≠ ℓ := by omega
  simp [support,ne]
  have l3 := Nat.div_mul_le_self N 3
  have ll : N/ℓ * 19 ≤ N :=
    (Nat.mul_le_mul_left (N/ℓ) hl).trans (Nat.div_mul_le_self N ℓ)
  omega

end A397683Reciprocal

/-!
# Exact A397683 counts at safe primes

The map a ↦ (a+1)/a identifies consecutive nonzero residues having
the same quadratic character with the nonidentity squares. At a safe
prime the exceptional starting residues are precisely 1 and -2 when
2 is a square, since all other elements of a given character have the
same multiplicative order.
-/

namespace A397683Counts

open Finset OMA.S_oeis_a397683

lemma field_count {p : ℕ} [Fact p.Prime] :
    f p = (univ.filter (fun a : ZMod p => a ≠ 0 ∧ a+1 ≠ 0 ∧
      orderOf a = orderOf (a+1))).card := by
  classical
  have hp : p.Prime := Fact.out
  rw [f,if_neg hp.ne_one]
  apply Finset.card_nbij' (fun x : ℕ => (x : ZMod p)) ZMod.val
  · intro x hx
    obtain ⟨_,c,d,e⟩ := (Finset.mem_filter.mp hx)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime ..).mpr c),?_,?_⟩
    · simpa using isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime ..).mpr d)
    · simpa using e
  · intro x hx
    obtain ⟨_,n,n',e⟩ := Finset.mem_filter.mp hx
    have v := ZMod.natCast_zmod_val x
    have hv := (ZMod.val_eq_zero x).not.mpr n
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega,ZMod.val_lt x⟩,?_,?_,?_⟩
    · exact (ZMod.isUnit_iff_coprime ..).mp (by rw [v]; exact isUnit_iff_ne_zero.mpr n)
    · exact (ZMod.isUnit_iff_coprime ..).mp (by rw [Nat.cast_add_one,v]; exact isUnit_iff_ne_zero.mpr n')
    · simpa only [Nat.cast_add_one,v] using e
  · intro a ha
    exact (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2)
  · intro a _; exact ZMod.natCast_zmod_val a

lemma half_roots {p N : ℕ} [Fact p.Prime] (hp4 : p%4=3) (hN : p=2*N+1) :
    (univ.filter (fun x : ZMod p => x^N=1)).card = N := by
  classical
  let S := univ.filter (fun x : ZMod p => x^N=1)
  let T := univ.filter (fun x : ZMod p => x^N=-1)
  have on : Odd N := ⟨N/2,by omega⟩
  have n0 : N ≠ 0 := by omega
  let : Fact (2 < p) := ⟨by omega⟩
  have no : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  have e : S.card = T.card := by
    apply Finset.card_nbij' Neg.neg Neg.neg
    · intro x hx
      simp only [S,Finset.mem_coe,mem_filter,mem_univ,true_and] at hx
      simp [T,on.neg_pow x,hx]
    · intro x hx
      simp only [T,Finset.mem_coe,mem_filter,mem_univ,true_and] at hx
      simp [S,on.neg_pow x,hx]
    · intro x _; exact neg_neg x
    · intro x _; exact neg_neg x
  have split : S ∪ T = univ.erase 0 := by
    ext x
    simp only [S,T,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
    constructor
    · rintro (h|h) rfl <;> simp [zero_pow n0] at h
    · intro nx
      simpa only [show p/2=N by omega] using ZMod.pow_div_two_eq_neg_one_or_one p nx
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact no ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp ha).2)
  have cards := congrArg Finset.card split
  rw [Finset.card_union_of_disjoint dis,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card] at cards
  change S.card = N
  omega

lemma ratio_count {p N : ℕ} [Fact p.Prime] (hp4 : p%4=3) (hN : p=2*N+1) :
    (univ.filter (fun a : ZMod p => a ≠ 0 ∧ a+1 ≠ 0 ∧ a^N=(a+1)^N)).card = N-1 := by
  classical
  let D := univ.filter (fun a : ZMod p => a ≠ 0 ∧ a+1 ≠ 0 ∧ a^N=(a+1)^N)
  let S := univ.filter (fun x : ZMod p => x^N=1)
  have rev (t : ZMod p) (ht : t ≠ 1) : (t-1)⁻¹+1 = t/(t-1) := by
    field_simp [sub_ne_zero.mpr ht]; ring
  have e : D.card = (S.erase 1).card := by
    apply Finset.card_nbij' (fun a : ZMod p => (a+1)/a) (fun t => (t-1)⁻¹)
    · intro a ha
      obtain ⟨_,an,bn,h⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        have bad := (div_eq_one_iff_eq an).mp he
        simp at bad
      · apply mem_filter.mpr
        exact ⟨mem_univ _,by rw [div_pow,h,div_self (pow_ne_zero _ bn)]⟩
    · intro t ht
      obtain ⟨t1,st⟩ := Finset.mem_erase.mp ht
      have powt := (Finset.mem_filter.mp st).2
      have nz : t ≠ 0 := by
        intro he
        simp [he,zero_pow (by omega : N≠0)] at powt
      have dn := sub_ne_zero.mpr t1
      refine mem_filter.mpr ⟨mem_univ _,inv_ne_zero dn,?_,?_⟩
      · rw [rev t t1]; exact div_ne_zero nz dn
      · rw [rev t t1,div_pow,inv_pow,powt,one_div]
    · intro a ha
      have an := (Finset.mem_filter.mp ha).2.1
      have he : (a+1)/a-1 = a⁻¹ := by field_simp [an]; ring
      change ((a+1)/a-1)⁻¹ = a
      rw [he,inv_inv]
    · intro t ht
      have t1 := (Finset.mem_erase.mp ht).1
      change ((t-1)⁻¹+1)/(t-1)⁻¹=t
      rw [rev t t1]
      field_simp [sub_ne_zero.mpr t1]
  have one : (1 : ZMod p) ∈ S := by simp [S]
  exact e.trans ((card_erase_of_mem one).trans (congrArg (fun n : ℕ => n-1) (half_roots hp4 hN)))

lemma safe_order {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hq : Odd q) (hpq : p=2*q+1)
    (x : ZMod p) (nz : x ≠ 0) (one : x ≠ 1) (minus : x ≠ -1) :
    orderOf x = if x^q=1 then q else 2*q := by
  have qp : q.Prime := Fact.out
  have hbig := qp.two_le
  split_ifs with h
  · exact orderOf_eq_prime h one
  · have negpow : x^q=-1 := by
      have s := ZMod.pow_div_two_eq_neg_one_or_one p nz
      rw [show p/2=q by omega] at s
      exact s.resolve_left h
    have ne : -x ≠ 1 := by
      intro e
      exact minus (by linear_combination -e)
    have eq : orderOf (-x)=q := orderOf_eq_prime (by rw [hq.neg_pow,negpow,neg_neg]) ne
    have en : orderOf (-1 : ZMod p)=2 := by
      rw [orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg (by omega)]
    have co : (orderOf (-1 : ZMod p)).Coprime (orderOf (-x)) := by
      rw [en,eq]; exact hq.coprime_two_left
    have ho := (Commute.all (-1 : ZMod p) (-x)).orderOf_mul_eq_mul_orderOf_of_coprime co
    simpa only [neg_one_mul,neg_neg,en,eq] using ho

/-- The safe-prime formula also includes p=7, where the count is zero. -/
theorem safe_prime_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqodd : Odd q)
    (hpq : p=2*q+1) :
    f p + (if p%8=7 then 2 else 0) = q-1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have q3 := hq.odd_iff.mp hqodd
  have hp4 : p%4=3 := by obtain ⟨j,hj⟩ := hqodd; omega
  have pn : p ≠ 2 := by omega
  have two : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast fun z => h ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  have three : (3 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast fun z => h ((ZMod.natCast_eq_zero_iff 3 p).mp z)
  have distinct : (-2 : ZMod p) ≠ 1 := fun h => three (by linear_combination -h)
  let D := univ.filter (fun a : ZMod p => a ≠ 0 ∧ a+1 ≠ 0 ∧ a^q=(a+1)^q)
  let G := univ.filter (fun a : ZMod p => a ≠ 0 ∧ a+1 ≠ 0 ∧ orderOf a=orderOf (a+1))
  have dc : D.card = q-1 := ratio_count hp4 hpq
  have powers (a : ZMod p) (ha : a≠0) : a^q=1 ∨ a^q=-1 := by
    simpa only [show p/2=q by omega] using ZMod.pow_div_two_eq_neg_one_or_one p ha
  have en : orderOf (-1 : ZMod p)=2 := by rw [orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg pn]
  have good : G=(D.erase 1).erase (-2) := by
    ext a
    simp only [G,D,mem_filter,mem_univ,true_and,mem_erase]
    constructor
    · rintro ⟨an,bn,e⟩
      have a1 : a ≠ 1 := by
        rintro rfl
        have he := orderOf_eq_one_iff.mp (e.symm.trans orderOf_one)
        exact one_ne_zero (by linear_combination he)
      have a2 : a ≠ -2 := by
        intro h
        have b1 : a+1=-1 := by linear_combination h
        have he : orderOf a=2 := by rw [e,b1,en]
        have eq := (CharP.orderOf_eq_two_iff p pn).mp he
        exact bn (by rw [eq]; simp)
      refine ⟨a2,a1,an,bn,?_⟩
      have iff : a^q=1 ↔ (a+1)^q=1 := by
        rw [← orderOf_dvd_iff_pow_eq_one,← orderOf_dvd_iff_pow_eq_one,e]
      rcases powers a an with ha|ha
      · exact ha.trans (iff.mp ha).symm
      · rcases powers (a+1) bn with hb|hb
        · exact (iff.mpr hb).trans hb.symm
        · exact ha.trans hb.symm
    · rintro ⟨a2,a1,an,bn,e⟩
      have am : a ≠ -1 := fun h => bn (by rw [h]; simp)
      have b1 : a+1 ≠ 1 := fun h => an (by linear_combination h)
      have bm : a+1 ≠ -1 := fun h => a2 (by linear_combination h)
      refine ⟨an,bn,?_⟩
      rw [safe_order hqodd hpq a an a1 am,safe_order hqodd hpq (a+1) bn b1 bm,e]
  have test : (2 : ZMod p)^q=1 ↔ p%8=7 := by
    rw [← show p/2=q by omega,← ZMod.euler_criterion p two,ZMod.exists_sq_eq_two_iff pn]
    omega
  have first : (1 : ZMod p) ∈ D ↔ p%8=7 := by
    constructor
    · intro h
      apply test.mp
      simpa only [one_pow,one_add_one_eq_two] using (mem_filter.mp h).2.2.2.symm
    · intro h
      apply mem_filter.mpr
      refine ⟨mem_univ _,one_ne_zero,by simpa only [one_add_one_eq_two] using two,?_⟩
      simpa only [one_pow,one_add_one_eq_two] using (test.mpr h).symm
  have last : (-2 : ZMod p) ∈ D ↔ p%8=7 := by
    have step : (-2 : ZMod p)+1=-1 := by ring
    have eq : (-2 : ZMod p)^q = (-2+1 : ZMod p)^q ↔ (2 : ZMod p)^q = 1 := by
      rw [step,hqodd.neg_pow,hqodd.neg_one_pow,neg_inj]
    exact ⟨fun h => test.mp (eq.mp (mem_filter.mp h).2.2.2),
      fun h => mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr two,
        by rw [step]; exact neg_ne_zero.mpr one_ne_zero,eq.mpr (test.mpr h)⟩⟩
  rw [field_count]
  change G.card + _ = _
  rw [good]
  by_cases h : p%8=7
  · rw [if_pos h,card_erase_of_mem (mem_erase.mpr ⟨distinct,last.mpr h⟩),
      card_erase_of_mem (first.mpr h),dc]
    omega
  · rw [if_neg h,erase_eq_of_notMem (by
      intro e
      exact h (last.mp (mem_erase.mp e).2)),erase_eq_of_notMem (first.not.mpr h),dc,Nat.add_zero]

lemma count_five : f 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have o2 : orderOf (2 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have o3 : orderOf (3 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have o4 : orderOf (4 : ZMod 5) = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [field_count]
  have values : ∀ a : ZMod 5, (a ≠ 0 ∧ a+1 ≠ 0 ∧ orderOf a=orderOf (a+1)) ↔ a=2 := by
    intro a
    have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by revert a; decide
    rcases cases with h|h|h|h|h <;> subst a
    · simp; decide
    · rw [one_add_one_eq_two,orderOf_one,o2]; decide
    · rw [show (2 : ZMod 5)+1=3 by decide,o2,o3]; decide
    · rw [show (3 : ZMod 5)+1=4 by decide,o3,o4]; decide
    · rw [show (4 : ZMod 5)+1=0 by decide]; simp; decide
  simp only [values,Finset.filter_eq',Finset.mem_univ,if_true,Finset.card_singleton]

/-- Unified formula for every safe prime, including 5 and 7. -/
theorem all_safe_prime_counts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p=2*q+1) :
    f p + (if p%8=7 then 2 else 0) = q-1 := by
  by_cases small : q=2
  · subst q
    have eq : p=5 := by omega
    subst p
    simpa using count_five
  · exact safe_prime_count hp hq (hq.odd_of_ne_two small) hpq

end A397683Counts

-- uses note #138165
-- The quarter-order construction below is PanPapag's theorem pair from merged PR #30020.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/30020
namespace A397683QuarterPair

theorem pair {p : ℕ} (hp : p.Prime) (hr : p % 4 = 1) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ 4 ∣ orderOf x ∧ orderOf x = orderOf (x+1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))
  have hm : (-1 : ZMod p) ≠ 1 := by intro h; apply ht; linear_combination -h
  by_cases hd : 4 ∣ orderOf (2 : ZMod p)
  · let v : ZMod p := 2⁻¹
    have hv : -v+1 = v := by dsimp [v]; field_simp; ring
    refine ⟨-v, neg_ne_zero.mpr (inv_ne_zero ht), by rw [hv]; exact inv_ne_zero ht, ?_⟩
    rw [hv]
    have hvd : 4 ∣ orderOf v := by
      let u := Units.mk0 (2 : ZMod p) ht
      change 4 ∣ orderOf (↑u⁻¹ : ZMod p)
      rw [orderOf_units, orderOf_inv, ← orderOf_units]
      exact hd
    have hdiv : orderOf v ∣ 2 * orderOf (-v) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, show v^2 = (-v)^2 by ring, ← pow_mul, Nat.mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow]
    have h := hvd.trans hdiv
    have e : Even (orderOf (-v)) := ⟨orderOf (-v)/2, by omega⟩
    have e' : Even (orderOf v) := ⟨orderOf v/2, by omega⟩
    have eq : orderOf (-v) = orderOf v := by
      apply Nat.dvd_antisymm
      · apply orderOf_dvd_of_pow_eq_one
        rw [e'.neg_pow, pow_orderOf_eq_one]
      · apply orderOf_dvd_of_pow_eq_one
        simpa only [e.neg_pow] using pow_orderOf_eq_one (-v)
    exact ⟨by rwa [eq], eq⟩
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3))
  have hi' : i^2 = -1 := by simpa [pow_two] using hi.symm
  let x := (i-1)/2
  let y := (i+1)/2
  have he : x+1 = y := by dsimp [x,y]; field_simp; ring
  have fourth (z : ZMod p) (hz : z = x ∨ z = y) : z^4*4 = -1 := by
    rcases hz with rfl|rfl
    · dsimp [x]; field_simp; linear_combination (4*i^2-16*i+20)*hi'
    · dsimp [y]; field_simp; linear_combination (4*i^2+16*i+20)*hi'
  let d := orderOf (2 : ZMod p)
  obtain ⟨k,hk,hdk⟩ : ∃ k : ℕ, Odd k ∧ d ∣ 2*k := by
    change ¬4 ∣ d at hd
    by_cases hh : 2 ∣ d
    · exact ⟨d/2, ⟨d/4, by omega⟩, by simpa only [Nat.mul_div_cancel' hh] using (dvd_refl d)⟩
    · exact ⟨d, ⟨d/2, by omega⟩, dvd_mul_left _ _⟩
  have h4 : (4 : ZMod p)^k = 1 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num, ← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hdk
  have ord (z : ZMod p) (hz : z = x ∨ z = y) : 4 ∣ orderOf z := by
    have hh := congrArg (fun v : ZMod p => v^k) (fourth z hz)
    simp only [mul_pow, h4, mul_one, hk.neg_one_pow] at hh
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hh
    have eight : orderOf (z^k) = 2^(2+1) := by
      apply orderOf_eq_prime_pow (p := 2) (n := 2)
      · change (z^k)^4 ≠ 1; rw [hh]; exact hm
      · change (z^k)^8 = 1
        rw [show 8 = 4*2 by decide, pow_mul, hh]; norm_num
    exact (show 4 ∣ 8 by decide).trans (by rw [← show orderOf (z^k) = 8 from eight]; exact orderOf_pow_dvd k)
  have nx (z : ZMod p) (hz : z = x ∨ z = y) : z ≠ 0 := by
    intro h
    simpa [h] using fourth z hz
  refine ⟨x,nx x (.inl rfl), by rw [he]; exact nx y (.inr rfl), ord x (.inl rfl), ?_⟩
  rw [he]
  have hxy : x^4 = y^4 := by
    apply mul_right_cancel₀ (show (4 : ZMod p) ≠ 0 by convert mul_ne_zero ht ht using 1 <;> norm_num)
    rw [fourth x (.inl rfl), fourth y (.inr rfl)]
  have eq := congrArg orderOf hxy
  rw [orderOf_pow_of_dvd (by decide) (ord x (.inl rfl)), orderOf_pow_of_dvd (by decide) (ord y (.inr rfl))] at eq
  have := ord x (.inl rfl)
  have := ord y (.inr rfl)
  omega
end A397683QuarterPair

/-!
# Two elementary constructions for the prime-field hypothesis of A397683

A square root of five gives a consecutive inverse pair. Reflecting both
residues if necessary makes their common order even. If the prime is five
modulo eight, the two midpoints are both quadratic nonresidues. At a safe
prime greater than seven, minus four and minus three are both primitive.
The reciprocal sieve and the quarter-order construction below remove further cases.
-/

namespace OMA.R_oeis_a397683_R2_H1_R1

open OMA.R_oeis_a397683_R2

lemma inverse_orders {M : Type*} [CommMonoid M] {a b : M} (h : a*b = 1) :
    orderOf a = orderOf b := by
  have divides {x y : M} (e : x*y = 1) : orderOf x ∣ orderOf y := by
    apply orderOf_dvd_of_pow_eq_one
    have v := congrArg (fun z : M => z ^ orderOf y) e
    simpa only [mul_pow, pow_orderOf_eq_one, mul_one, one_pow] using v
  exact Nat.dvd_antisymm (divides h) (divides (mul_comm b a ▸ h))

lemma even_or_even_neg {m : ℕ} (hm : 2 < m) (a : ZMod m) :
    Even (orderOf a) ∨ Even (orderOf (-a)) := by
  by_contra! h
  have ho := (Nat.not_even_iff_odd.mp h.1).mul (Nat.not_even_iff_odd.mp h.2)
  have pos : a ^ (orderOf a * orderOf (-a)) = 1 := by
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have neg : (-a) ^ (orderOf a * orderOf (-a)) = 1 := by
    rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [ho.neg_pow a, pos] at neg
  let : Fact (2 < m) := ⟨hm⟩
  exact ZMod.neg_one_ne_one neg

lemma square_five_pair {m : ℕ} (hm : Odd m) (hm2 : 2 < m) (hs : IsSquare (5 : ZMod m)) :
    ∃ a : ZMod m, IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a = orderOf (a+1) ∧ Even (orderOf a) := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨u,_,hu⟩ := midpoint hm
  let a := (s-1)*u
  have ha : a+1 = (s+1)*u := by dsimp [a]; linear_combination -hu
  have pair : a*(a+1) = 1 := by
    rw [ha]
    calc
      a*((s+1)*u) = (s*s-1)*(u*u) := by dsimp [a]; ring
      _ = (2*u)^2 := by rw [← hs]; ring
      _ = 1 := by rw [hu,one_pow]
  have ua := isUnit_iff_exists_inv.mpr ⟨a+1,pair⟩
  have ub := isUnit_iff_exists_inv'.mpr ⟨a,pair⟩
  rcases even_or_even_neg hm2 a with h | h
  · exact ⟨a,ua,ub,inverse_orders pair,h⟩
  · have next : -(a+1)+1 = -a := by ring
    have e : (-(a+1))*(-a) = 1 := by rw [neg_mul_neg,mul_comm]; exact pair
    have he := inverse_orders e
    refine ⟨-(a+1),ub.neg,?_,?_,he ▸ h⟩
    · rw [next]
      exact ua.neg
    · rwa [next]

lemma even_of_nonsquare_inverse {M : Type*} [CommMonoid M] {a b : M}
    (h : a*b = 1) (hn : ¬IsSquare a) : Even (orderOf b) := by
  by_contra hodd
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hodd
  let s := b ^ (k+1)
  have hs : s*s = b := by
    rw [show s*s = b^(k+1+(k+1)) by rw [pow_add]]
    rw [show k+1+(k+1) = orderOf b+1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  apply hn
  refine ⟨a*s,?_⟩
  calc
    a = a*(a*b) := by rw [h,mul_one]
    _ = (a*s)*(a*s) := by rw [← hs]; ac_rfl

lemma square_of_odd_power {M : Type*} [CommMonoid M] {a : M} {n : ℕ}
    (hu : IsUnit a) (hn : Odd n) (hs : IsSquare (a^n)) : IsSquare a := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨r,hr⟩ := hs
  refine ⟨r*b^k,?_⟩
  calc
    a = a*(a*b)^k*(a*b)^k := by rw [hb,one_pow,mul_one,mul_one]
    _ = a^(2*k+1)*(b^k*b^k) := by
      rw [mul_pow,pow_succ,show 2*k=k+k by omega,pow_add]
      ac_rfl
    _ = (r*b^k)*(r*b^k) := by rw [← hk,hr]; ac_rfl

/-- A square unit modulo an odd p remains a square at every power of p. -/
lemma lift_square_unit {p x : ℕ} (hp : Odd p) (hc : x.Coprime p)
    (hs : IsSquare (x : ZMod p)) (k : ℕ) : IsSquare (x : ZMod (p^(k+1))) := by
  have : NeZero p := ⟨by obtain ⟨j,hj⟩ := hp; omega⟩
  obtain ⟨s,hs⟩ := hs
  have hd : (p : ℤ) ∣ (x : ℤ)-(s.val : ℤ)*(s.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val,hs,sub_self]
  have d := dvd_sub_pow_of_dvd_sub hd k
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
    ((x : ℤ)^(p^k)-((s.val : ℤ)*(s.val : ℤ))^(p^k)) (p^(k+1))).mpr (by exact_mod_cast d)
  push_cast at h
  apply square_of_odd_power ((ZMod.isUnit_iff_coprime ..).mpr (hc.pow_right _)) hp.pow
  rw [sub_eq_zero.mp h]
  exact ⟨_,mul_pow ..⟩

lemma square_five_of_residue {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : p % 5 = 1 ∨ p % 5 = 4) : IsSquare (5 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp5 : IsSquare (p : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases hr with h | h
    · rw [h]; exact ⟨1,by decide⟩
    · rw [h]; exact ⟨2,by decide⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
    (by decide) (by omega)).mp hp5

lemma nonsquare_midpoints {m : ℕ} (hm : Odd m) (hpos : ¬IsSquare (2 : ZMod m))
    (hneg : ¬IsSquare (-2 : ZMod m)) :
    ∃ a : ZMod m, IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a = orderOf (a+1) ∧ Even (orderOf a) := by
  obtain ⟨u,hu,h⟩ := midpoint hm
  have evenPos := even_of_nonsquare_inverse h hpos
  have nh : (-2 : ZMod m)*(-u) = 1 := by simpa only [neg_mul_neg] using h
  have evenNeg := even_of_nonsquare_inverse nh hneg
  have next : -u+1 = u := by linear_combination -h
  refine ⟨-u,hu.neg,?_,?_,evenNeg⟩
  · rwa [next]
  · rw [next]
    exact order_of_even_pair u evenPos evenNeg

lemma pair_of_five_mod_eight_factor {m p : ℕ} (hm : Odd m) (hp : p.Prime)
    (hpm : p ∣ m) (hr : p % 8 = 5) :
    ∃ a : ZMod m, IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a = orderOf (a+1) ∧ Even (orderOf a) := by
  let : Fact p.Prime := ⟨hp⟩
  let g := ZMod.castHom hpm (ZMod p)
  have pull {a : ZMod m} (h : ¬IsSquare (g a)) : ¬IsSquare a :=
    fun ⟨s,hs⟩ => h ⟨g s, by rw [hs,map_mul]⟩
  apply nonsquare_midpoints hm
  · apply pull
    rw [map_ofNat,ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  · apply pull
    rw [map_neg,map_ofNat,ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)]
    omega

lemma positive_of_power_pairs {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hpm : p ∣ m)
    (pairs : ∀ k : ℕ, ∃ a : ZMod (p^(k+1)), IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a = orderOf (a+1) ∧ Even (orderOf a)) : 0 < OMA.S_oeis_a397683.f m := by
  have hm0 : m ≠ 0 := by obtain ⟨j,hj⟩ := hm; omega
  have hm1 := hp.one_lt.trans_le (Nat.le_of_dvd (by omega : 0 < m) hpm)
  let n := m.factorization p
  have hn : 0 < n := hp.factorization_pos_of_dvd hm0 hpm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,ua,ub,e,ev⟩ := pairs k
  let r := m / p^n
  have prod : p^n*r = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have cop : (p^n).Coprime r := (Nat.coprime_ordCompl hp hm0).pow_left n
  have ro : Odd r := hm.of_dvd_nat (prod ▸ dvd_mul_left r (p^n))
  rw [hk] at prod cop
  obtain ⟨x,hx,hy,he⟩ := crt_extend cop ro ua ub e ev
  rw [← prod] at hm1 ⊢
  exact counted_pair hm1 hx hy he

/-- One prime factor in the specified classes suffices, regardless of the
other factors or the multiplicity of the prime. -/
theorem positive_of_prime_factor {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hpm : p ∣ m)
    (hclass : (p % 5 = 1 ∨ p % 5 = 4) ∨ p % 8 = 5) : 0 < OMA.S_oeis_a397683.f m := by
  obtain hsplit | hmid := hclass
  · apply positive_of_power_pairs hm hp hpm
    intro k
    have po := hm.of_dvd_nat hpm
    have hp2 : 2 < p := hp.odd_iff.mp po
    have hp5 : p ≠ 5 := by omega
    have hc : (5 : ℕ).Coprime p := (Nat.prime_five.coprime_iff_not_dvd.mpr (by
      intro h
      obtain h | h := (Nat.dvd_prime hp).mp h <;> omega))
    have hs := lift_square_unit po hc (square_five_of_residue hp hp2 hsplit) k
    have qp : 2 < p^(k+1) := hp2.trans_le (Nat.le_self_pow (by omega) p)
    exact square_five_pair po.pow qp hs
  · obtain ⟨a,ua,ub,e,_⟩ := pair_of_five_mod_eight_factor hm hp hpm hmid
    have hm0 : m ≠ 0 := by obtain ⟨j,hj⟩ := hm; omega
    have hm1 := hp.one_lt.trans_le (Nat.le_of_dvd (by omega : 0 < m) hpm)
    exact counted_pair hm1 ua ub e

/-- Explicit consecutive primitive roots at every safe prime above seven. -/
theorem safe_prime_orders {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7 < p) (hpq : p = 2*q+1) :
    orderOf (-4 : ZMod p) = p-1 ∧ orderOf (-3 : ZMod p) = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have qo := hq.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := qo
  have nq : q % 3 ≠ 0 := by
    intro hz
    have d := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hz : 3 ∣ q)
    omega
  have np : p % 3 ≠ 0 := by
    intro hz
    have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz : 3 ∣ p)
    omega
  have sq3 : IsSquare (3 : ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
      (by omega) (by decide) (by omega)).mpr
    rw [← ZMod.natCast_mod p 3,show p%3=2 by omega]
    decide
  have ord {a : ℕ} (ha : 1 < a) (hap : a < p) (hs : IsSquare (a : ZMod p)) :
      orderOf (-(a : ZMod p)) = p-1 := by
    have val : (a : ZMod p).val = a := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hap]
    have nz : (a : ZMod p) ≠ 0 := by
      intro h
      rw [h,ZMod.val_zero] at val
      omega
    have no : (a : ZMod p) ≠ 1 := by
      intro h
      rw [h,ZMod.val_one] at val
      omega
    have half : p / 2 = q := by omega
    have aq : orderOf (a : ZMod p) = q :=
      orderOf_eq_prime (half ▸ (ZMod.euler_criterion p nz).mp hs) no
    have neg : orderOf (-1 : ZMod p) = 2 := by
      rw [orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg (by omega)]
    have cop : (orderOf (-1 : ZMod p)).Coprime (orderOf (a : ZMod p)) := by
      rw [neg,aq]
      exact (hq.odd_of_ne_two (by omega)).coprime_two_left
    rw [← neg_one_mul,
      (Commute.all (-1 : ZMod p) (a : ZMod p)).orderOf_mul_eq_mul_orderOf_of_coprime cop,neg,aq]
    omega
  exact ⟨ord (a := 4) (by omega) (by omega) ⟨2,by norm_num⟩,
    ord (a := 3) (by omega) (by omega) sq3⟩

lemma safe_prime_pair {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hsafe : (p/2).Prime) :
    ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a = orderOf (a+1) ∧ Even (orderOf a) := by
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨h4,h3⟩ := safe_prime_orders hp hsafe hp7 (by omega)
  have u {a : ZMod p} (h : orderOf a = p-1) : IsUnit a :=
    (orderOf_pos_iff.mp (by rw [h]; omega)).isUnit
  have next : (-4 : ZMod p)+1 = -3 := by ring
  refine ⟨-4,u h4,?_,?_,?_⟩
  · rw [next]; exact u h3
  · rw [next,h3,h4]
  · rw [h4]; exact hp.even_sub_one (by omega)

/-- The prime-power lifting step extends the safe-prime witness to odd multiples. -/
lemma positive_of_safe_factor (liftPair : OMA.R_oeis_a397683_R2.H2) {m p : ℕ}
    (hm : Odd m) (hp : p.Prime) (hpm : p ∣ m) (hp7 : 7 < p) (hsafe : (p/2).Prime) :
    0 < OMA.S_oeis_a397683.f m := by
  have witness := safe_prime_pair hp hp7 hsafe
  apply positive_of_power_pairs hm hp hpm
  rintro (_|k)
  · rw [show p^(0+1) = p from pow_one p]
    exact witness
  · exact liftPair p (k+1+1) hp (by omega) (by omega) witness

lemma remaining_classes_iff {p : ℕ} (hp : Odd p) :
    ((p%5 = 2 ∨ p%5 = 3) ∧ p%8 ≠ 5) ↔
      p%40 = 3 ∨ p%40 = 7 ∨ p%40 = 17 ∨ p%40 = 23 ∨ p%40 = 27 ∨ p%40 = 33 := by
  have table : ∀ i : Fin 40, i.val%2 = 1 →
      (((i.val%5 = 2 ∨ i.val%5 = 3) ∧ i.val%8 ≠ 5) ↔
        i.val = 3 ∨ i.val = 7 ∨ i.val = 17 ∨ i.val = 23 ∨ i.val = 27 ∨ i.val = 33) := by decide
  have h2 : p%40%2 = p%2 := Nat.mod_mod_of_dvd p (by decide)
  have h5 : p%40%5 = p%5 := Nat.mod_mod_of_dvd p (by decide)
  have h8 : p%40%8 = p%8 := Nat.mod_mod_of_dvd p (by decide)
  let r : Fin 40 := ⟨p%40,Nat.mod_lt _ (by decide)⟩
  have hr : r.val%2 = 1 := h2.trans (Nat.odd_iff.mp hp)
  simpa only [r,h5,h8] using table r hr

/-- Remaining primes congruent to two modulo five. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p → p % 5 = 2 → p % 8 ≠ 5 → ¬(p/2).Prime → p%4=3 →
  (∀ r ∈ (p/2).primeFactors, p ≤ 3 + (∑ j ∈ (p/2).primeFactors, 2*(2*((p/2)/j))) +
      (∑ j ∈ (p/2).primeFactors.erase r, 4*(2*((p/2)/j)))) →
  ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧
    orderOf a = orderOf (a+1) ∧ Even (orderOf a)

/-- Remaining primes congruent to three modulo five. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 < p → p % 5 = 3 → p % 8 ≠ 5 → ¬(p/2).Prime → p%4=3 →
  (∀ r ∈ (p/2).primeFactors, p ≤ 3 + (∑ j ∈ (p/2).primeFactors, 2*(2*((p/2)/j))) +
      (∑ j ∈ (p/2).primeFactors.erase r, 4*(2*((p/2)/j)))) →
  ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧
    orderOf a = orderOf (a+1) ∧ Even (orderOf a)

theorem main : H1 → H2 → OMA.R_oeis_a397683_R2.H1 := by
  intro h1 h2 p hp hp7
  by_cases h8 : p % 8 = 5
  · exact pair_of_five_mod_eight_factor (hp.odd_of_ne_two (by omega)) hp (dvd_refl p) h8
  by_cases h5 : p % 5 = 1 ∨ p % 5 = 4
  · exact square_five_pair (hp.odd_of_ne_two (by omega)) (by omega) (square_five_of_residue hp (by omega) h5)
  by_cases hsafe : (p/2).Prime
  · exact safe_prime_pair hp hp7 hsafe
  let : Fact p.Prime := ⟨hp⟩
  by_cases quarter : p%4=1
  · obtain ⟨a,na,nb,four,eq⟩ := A397683QuarterPair.pair hp quarter
    exact ⟨a,isUnit_iff_ne_zero.mpr na,isUnit_iff_ne_zero.mpr nb,eq,
      even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans four)⟩
  have mod4 : p%4=3 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have half : p-1=2*(p/2) := by omega
  by_cases existsSmall : ∃ r ∈ (p/2).primeFactors, 3 +
      (∑ j ∈ (p/2).primeFactors, 2*(2*((p/2)/j))) +
      (∑ j ∈ (p/2).primeFactors.erase r, 4*(2*((p/2)/j))) < p
  · obtain ⟨r,_,hr⟩ := existsSmall
    obtain ⟨a,ua,ub,oa,ob⟩ := A397683Reciprocal.negate_odd_pair mod4 half
      (A397683Reciprocal.order_pair mod4 half r hr)
    exact ⟨a,ua,ub,oa.trans ob.symm,oa ▸ hp.even_sub_one (by omega)⟩
  have large : (∀ r ∈ (p/2).primeFactors, p ≤ 3 + (∑ j ∈ (p/2).primeFactors, 2*(2*((p/2)/j))) +
      (∑ j ∈ (p/2).primeFactors.erase r, 4*(2*((p/2)/j)))) :=
    fun r hr => Nat.le_of_not_gt (fun small => existsSmall ⟨r,hr,small⟩)
  have h0 : p % 5 ≠ 0 := by
    intro h
    have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h : 5 ∣ p)
    omega
  rcases (by omega : p % 5 = 2 ∨ p % 5 = 3) with h | h
  · exact h1 p hp hp7 h h8 hsafe mod4 large
  · exact h2 p hp hp7 h h8 hsafe mod4 large

end OMA.R_oeis_a397683_R2_H1_R1

namespace A397683Reciprocal

/-- The signed prime-power lifting theorem in desk note #110326 supplies
the first argument. One qualifying prime factor suffices for an odd modulus. -/
theorem positive_of_primitive_factor (liftPair : OMA.R_oeis_a397683_R2.H2) {m p : ℕ}
    (hm : Odd m) (hp : p.Prime) (hpm : p ∣ m) (hp2 : 2 < p)
    (h : ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧ orderOf a=p-1 ∧ orderOf (a+1)=p-1) :
    0 < OMA.S_oeis_a397683.f m := by
  obtain ⟨a,ua,ub,oa,ob⟩ := h
  have w : ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a=orderOf (a+1) ∧ Even (orderOf a) :=
    ⟨a,ua,ub,oa.trans ob.symm,oa ▸ hp.even_sub_one (by omega)⟩
  apply OMA.R_oeis_a397683_R2_H1_R1.positive_of_power_pairs hm hp hpm
  rintro (_|k)
  · rw [show p^(0+1) = p from pow_one p]
    exact w
  · exact liftPair p (k+1+1) hp hp2 (by omega) w

end A397683Reciprocal
