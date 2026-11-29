import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3
import Mathlib

/-!
Odd binary exponents in the exponent-eleven branch of Erdős 1052.

For a unitary perfect number with 3 its sole repeated odd prime, v₃(n)=11 and
odd a=v₂(n), the total length of the prime factorization of a is at most three.
The proof also works directly for the stripped balance, with no lower cutoff,
sieve hypothesis or assumption on the number of roots. It bounds B-smooth
exponents by B³ and eliminates the saturated case in proposal #50118.

For consecutive divisor prefixes d and dr, let e=dr-d. A stage with no
ternary charge and exactly e twos would have gain
2^e*(2^d+1)/(2^(d+e)+1). All vertices would exceed 2^d. The only possible
leaves are Mersenne primes with distinct odd exponents at least d+2. The tail
product bound 3*2^d/(3*2^d-2) is strictly smaller than the required gain.

Writing alpha and beta for the two charges, every stage satisfies
8e + 2 + 2[5 occurs in the stage] ≤ 8 alpha + 13 beta. The exact total
charges are a-12 and 8. The required vertex 5 occurs in precisely one stage. With three prime factors
the inequality is an equality at every stage; its ternary charge equals two
or four according as it omits or contains 5.

The divisor-prefix decomposition and charge allowance are adapted from @CataP97
in PR #50118. The exact ternary ledger is due to @ChristFollower873461. The
mandatory-five estimate is reproduced from @studer's merged sibling reduction.
The path inequality and normalized support use the existing reduction chain.
-/
-- uses note #240556
-- uses note #229452
-- Credit: @wtho704

namespace E1052ForestStages
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound two_mul_le B_step one_add_le_B two_pow_of_no_odd_prime)


/-- A finite product over distinct Mersenne leaves, keeping the gap between odd exponents. -/
theorem tail_product (L : Finset ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hL : ∀ q ∈ L, ∃ k : ℕ, Odd k ∧ d+2 ≤ k ∧ q+1=2^k) :
    ∏ q ∈ L, (((q:ℚ)+1)/(q-1)) ≤ 3*2^d/(3*2^d-2) := by
  classical
  induction L using Finset.strongInduction generalizing d with
  | H L ih =>
    have hX : (2:ℚ) ≤ 2^d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
    by_cases hn : L.Nonempty
    · let l := L.min' hn
      have hl : l ∈ L := Finset.min'_mem _ _
      obtain ⟨k,hko,hdk,hlk⟩ := hL l hl
      have hTail : ∀ t ∈ L.erase l, ∃ j : ℕ, Odd j ∧ k+2 ≤ j ∧ t+1=2^j := by
        intro t ht
        obtain ⟨htl,htL⟩ := Finset.mem_erase.mp ht
        obtain ⟨j,hjo,_,htj⟩ := hL t htL
        have hlt : l < t := lt_of_le_of_ne (Finset.min'_le _ _ htL) (Ne.symm htl)
        have hp : (2:ℕ)^k < 2^j := by omega
        have hkj : k < j := by_contra fun hh => (not_le_of_gt hp) (Nat.pow_le_pow_right (by decide) (by omega))
        obtain ⟨u,hu⟩ := hko
        obtain ⟨v,hv⟩ := hjo
        exact ⟨j,⟨v,hv⟩,by omega,htj⟩
      have hT := ih (L.erase l) (Finset.erase_ssubset hl) k (by omega) hTail
      have hlq : (l:ℚ)+1 = 2^k := by exact_mod_cast hlk
      have hY : 4*(2:ℚ)^d ≤ 2^k := by
        calc
          _ = (2:ℚ)^(d+2) := by rw [pow_add]; ring
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hdk
      have pos : 0 < (l:ℚ)-1 := by linarith
      rw [← Finset.mul_prod_erase L (fun q : ℕ => ((q:ℚ)+1)/(q-1)) hl]
      calc
        _ ≤ (((l:ℚ)+1)/(l-1))*(3*2^k/(3*2^k-2)) := by
          exact mul_le_mul_of_nonneg_left hT (div_nonneg (by positivity) pos.le)
        _ = ((2:ℚ)^k/(2^k-2))*(3*2^k/(3*2^k-2)) := by
          rw [← hlq]; ring
        _ ≤ _ := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (show 0 ≤ (2:ℚ)^k by positivity) (sub_nonneg.mpr hY)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty, le_div_iff₀ (by linarith)]
      linarith

/-- If the descendants never use a factor of three, their entire weight is bounded by the
Mersenne leaves. The threshold arises from a hypothetical zero-charge divisor stage. -/
theorem pure_upper (C : Finset ℕ) (d : ℕ) (hd : 5 ≤ d) (ho : Odd d)
    (pr : ∀ p ∈ C, Nat.Prime p ∧ 3 < p)
    (closed : ∀ p ∈ C, (p+1).primeFactors.filter (3 < ·) ⊆ C)
    (unique : ∀ p ∈ C, ∀ t ∈ C, ∀ z ∈ (p+1).primeFactors.filter (3 < ·),
      z ∈ (t+1).primeFactors.filter (3 < ·) → p=t)
    (pure : ∀ p ∈ C, ¬3 ∣ p+1)
    (large : ∀ p ∈ C, 2^d < p) :
    ∏ p ∈ C, (1+1/(p:ℚ)) ≤ 3*2^d/(3*2^d-2) := by
  classical
  let kids (p : ℕ) := (p+1).primeFactors.filter (3 < ·)
  let g (p : ℕ) := if h : (kids p).Nonempty then (kids p).min' h else 1
  have gm {p : ℕ} (h : g p ∈ C) : g p ∈ kids p := by
    by_cases n : (kids p).Nonempty
    · simpa [g,n] using min'_mem (kids p) n
    · have := (pr _ h).2
      simp [g,n] at this
  have half {p : ℕ} (hp : p ∈ C) (h : g p ∈ C) : 2*g p ≤ p+1 := by
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp (gm h)
    have cp := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    exact two_mul_le cp (by omega) (pr p hp).1 (by have := (pr p hp).2; omega) dv
  refine (path_bound g (fun p => ((p:ℚ)+1)/(p-1)) C.card C rfl
    (fun p hp => (pr p hp).1.pos) (fun p hp h => by have := half hp h; have := (pr _ h).2; omega)
    (fun p hp t ht hg eq => unique p hp t ht _ (gm hg) (eq ▸ gm (eq ▸ hg)))
    (fun p hp => one_add_le_B (pr p hp).1.two_le)
    (fun p hp hg => B_step (pr _ hg).1.two_le (half hp hg))).trans ?_
  apply tail_product _ d (by omega)
  intro q hq
  obtain ⟨hq,hl⟩ := mem_filter.mp hq
  have empty : ¬(kids q).Nonempty := by
    intro hh
    apply hl
    apply closed q hq
    change g q ∈ kids q
    simpa only [g,dif_pos hh] using min'_mem (kids q) hh
  have hpow : ∃ k : ℕ, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro t ht ht2 hdiv
    by_cases h3 : t=3
    · exact pure q hq (h3 ▸ hdiv)
    · apply empty
      have := ht.two_le
      exact ⟨t, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,hdiv,Nat.succ_ne_zero _⟩, by omega⟩⟩
  obtain ⟨k,hk⟩ := hpow
  have hm : mersenne k = q := by unfold mersenne; omega
  have pk : k.Prime := Nat.Prime.of_mersenne (hm ▸ (pr q hq).1)
  have lt : d < k := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    have := large q hq
    omega
  have ko := pk.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := ko
  exact ⟨k,⟨v,hv⟩,by omega,hk⟩

end E1052ForestStages


namespace E1052ForestStages
open Finset

theorem balance_ratio {C : Finset ℕ} {x B : ℕ} (pr : ∀ p ∈ C, 0 < p)
    (h : x*(∏ p ∈ C, (p+1))=B*(∏ p ∈ C, p)) :
    (∏ p ∈ C, (1+1/(p:ℚ)))*(x:ℚ) = B := by
  have hP : 0 < ∏ p ∈ C, (p:ℚ) := prod_pos fun p hp => by exact_mod_cast pr p hp
  have hc : (x:ℚ)*(∏ p ∈ C, ((p:ℚ)+1))=(B:ℚ)*(∏ p ∈ C, (p:ℚ)) := by
    have eq := congrArg (fun v : ℕ => (v:ℚ)) h
    push_cast at eq
    exact eq
  have hG : (∏ p ∈ C, (1+1/(p:ℚ))) = (∏ p ∈ C, ((p:ℚ)+1))/(∏ p ∈ C, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hq : 0 < (p:ℚ) := by exact_mod_cast pr p hp
    field_simp
  rw [hG,div_mul_eq_mul_div,div_eq_iff hP.ne']
  linarith

theorem factor_le_gain {C : Finset ℕ} {q : ℕ} (hq : q ∈ C) :
    1+1/(q:ℚ) ≤ ∏ p ∈ C, (1+1/(p:ℚ)) := by
  rw [← Finset.mul_prod_erase C (fun p : ℕ => 1+1/(p:ℚ)) hq]
  have h : (1:ℚ) ≤ ∏ p ∈ C.erase q, (1+1/(p:ℚ)) :=
    Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  exact le_mul_of_one_le_right (by positivity) h

/-- The quotient of two odd binary seeds cannot support a zero ternary charge at the
dyadic exponent that the quotient straddles. -/
theorem no_free_stage {C : Finset ℕ} {d e x : ℕ} (hd : 5 ≤ d) (ho : Odd d) (he : 3 ≤ e)
    (pr : ∀ p ∈ C, Nat.Prime p ∧ 3 < p)
    (closed : ∀ p ∈ C, (p+1).primeFactors.filter (3 < ·) ⊆ C)
    (unique : ∀ p ∈ C, ∀ t ∈ C, ∀ z ∈ (p+1).primeFactors.filter (3 < ·),
      z ∈ (t+1).primeFactors.filter (3 < ·) → p=t)
    (pure : ∀ p ∈ C, ¬3 ∣ p+1)
    (hx : (2^d+1)*x=2^(d+e)+1)
    (bal : x*(∏ p ∈ C, (p+1))=2^e*(∏ p ∈ C, p)) : False := by
  let X : ℚ := 2^d
  let Z : ℚ := 2^e
  let G : ℚ := ∏ p ∈ C, (1+1/(p:ℚ))
  have hX : 32 ≤ X := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
  have hZ : 8 ≤ Z := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he
  have hqx : (X+1)*(x:ℚ)=X*Z+1 := by
    dsimp only [X,Z]
    rw [← pow_add]
    exact_mod_cast hx
  have hbal : G*(x:ℚ)=Z := by
    simpa only [G,Z,Nat.cast_pow,Nat.cast_ofNat] using
      (balance_ratio (fun p hp => (pr p hp).1.pos) bal)
  have eq : G*(X*Z+1)=Z*(X+1) := by
    rw [← hqx,← hbal]; ring
  have den : 0 < X*Z+1 := by nlinarith [mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ Z by linarith)]
  have exactG := (eq_div_iff den.ne').mpr eq
  have strict : G < (X+1)/X := by
    rw [exactG,div_lt_div_iff₀ den (by linarith)]
    nlinarith
  have large (p : ℕ) (hp : p ∈ C) : 2^d < p := by
    by_contra! hn
    have small : (p:ℚ) ≤ X := by dsimp only [X]; exact_mod_cast hn
    have pos : 0 < (p:ℚ) := by exact_mod_cast (pr p hp).1.pos
    have g := factor_le_gain hp
    change 1+1/(p:ℚ) ≤ G at g
    have h := (one_div_le_one_div_of_le pos small)
    have xx : (X+1)/X=1+1/X := by field_simp [show X ≠ 0 by linarith]
    rw [xx] at strict
    linarith
  have upper := pure_upper C d hd ho pr closed unique pure large
  change G ≤ 3*X/(3*X-2) at upper
  rw [exactG,div_le_div_iff₀ den (by linarith)] at upper
  nlinarith [mul_nonneg (show 0 ≤ X-2 by linarith) (show 0 ≤ Z-8 by linarith)]

/-- Every divisor stage of total gain below two needs at least one factor of three:
a forest with only Mersenne leaves cannot balance an odd binary seed quotient at
any dyadic power. -/
theorem positive_ternary_stage {C : Finset ℕ} {d e x alpha : ℕ}
    (hd : 5 ≤ d) (ho : Odd d) (he : 3 ≤ e)
    (pr : ∀ p ∈ C, Nat.Prime p ∧ 3 < p)
    (closed : ∀ p ∈ C, (p+1).primeFactors.filter (3 < ·) ⊆ C)
    (unique : ∀ p ∈ C, ∀ t ∈ C, ∀ z ∈ (p+1).primeFactors.filter (3 < ·),
      z ∈ (t+1).primeFactors.filter (3 < ·) → p=t)
    (hx : (2^d+1)*x=2^(d+e)+1)
    (bal : x*(∏ p ∈ C,(p+1))=2^alpha*(∏ p ∈ C,p))
    (cap : (∏ p ∈ C,(1+1/(p:ℚ))) < 2) :
    ∃ p ∈ C, 3 ∣ p+1 := by
  by_contra! pure
  let X : ℚ := 2^d
  let Z : ℚ := 2^e
  let A : ℚ := 2^alpha
  let G : ℚ := ∏ p ∈ C,(1+1/(p:ℚ))
  have hX : 32 ≤ X := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd
  have hZ : 8 ≤ Z := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he
  have hqx : (X+1)*(x:ℚ)=X*Z+1 := by
    dsimp only [X,Z]
    rw [← pow_add]
    exact_mod_cast hx
  have hg : G*(x:ℚ)=A := by
    simpa only [G,A,Nat.cast_pow,Nat.cast_ofNat] using (balance_ratio (fun p hp => (pr p hp).1.pos) bal)
  have xx : 0 ≤ (x:ℚ) := by positivity
  have lo : Z < 2*(x:ℚ) := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left bad (show 0 ≤ X by linarith),
      mul_nonneg (show 0 ≤ X-1 by linarith) xx]
  have hi : (x:ℚ) < Z := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left bad (show 0 ≤ X by linarith)]
  have one : 1 ≤ G := Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  have lower : (x:ℚ) ≤ A := by rw [← hg]; exact le_mul_of_one_le_left xx one
  have upper : A < 2*(x:ℚ) := by
    rw [← hg]
    exact mul_lt_mul_of_pos_right cap (by linarith)
  have eq : alpha=e := by
    rcases lt_trichotomy alpha e with lt | same | gt
    · have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show alpha+1 ≤ e by omega)
      rw [pow_succ] at pw
      change A*2 ≤ Z at pw
      linarith
    · exact same
    · have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show e+1 ≤ alpha by omega)
      rw [pow_succ] at pw
      change Z*2 ≤ A at pw
      linarith
  rw [eq] at bal
  exact no_free_stage hd ho he pr closed unique pure hx bal

end E1052ForestStages


namespace E1052DivisorForestFive

open Finset

private lemma small_roots : ∀ q : Fin 139, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private lemma regular_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h17 : q ≠ 17)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (a : q ≠ 11) (b : q ≠ 23) (c : q ≠ 47) :
    ((q:ℚ)+1)/(q-1:ℚ) ≤ (70/69:ℚ)^((q+1).factorization 3) := by
  by_cases hbig : 139 ≤ q
  · have hq' : (139:ℚ) ≤ q := by exact_mod_cast hbig
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    calc _ ≤ 70/69 := by apply (div_le_iff₀ (by linarith : (0:ℚ) < q-1)).mpr; linarith
         _ = (70/69:ℚ)^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have h := small_roots ⟨q,by omega⟩ hq h2 h5 h17 h3 hs
    change q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at h
    rcases h with h | h | h | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · decide +kernel
    · decide +kernel
    · decide +kernel

/-- The eight available factors of three pay for all non-Mersenne leaves. The
three small leaves have individual corrections to the common per-factor charge. -/
theorem three_leaf_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ S, (((q:ℚ)+1)/(q-1:ℚ)) ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
  let t : ℚ := 70/69
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := (((p:ℚ)+1)/(p-1:ℚ))/t
  have hunit : 1 ≤ t := by norm_num [t]
  have hfix : ∀ p ∈ ({11,23,47} : Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [correction,t]
  have hq (q : ℕ) (hq : q ∈ S) : (((q:ℚ)+1)/(q-1:ℚ)) ≤
      t^(v q)*(if q=11 then correction 11 else 1)*(if q=23 then correction 23 else 1)*
        (if q=47 then correction 47 else 1) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q hq
    by_cases a : q=11
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c] using regular_leaf hp h2 h5 h17 h3 hs a b c
  have factor (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 11 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S, t^(v q)) ≤ t^8 := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hunit budget
  have posB (q : ℕ) (h : q ∈ S) : 0 ≤ (((q:ℚ)+1)/(q-1:ℚ)) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bound := Finset.prod_le_prod posB hq
  simp only [prod_mul_distrib] at bound
  have pos (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) : 0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact (zero_le_one.trans (hfix p hp)) | norm_num
  have p11 := pos 11 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, t^(v q) := prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc _ ≤ _ := bound
       _ ≤ t^8*correction 11*correction 23*correction 47 := by gcongr
       _ = _ := by norm_num [t,correction]

end E1052DivisorForestFive

/- Graham's leaf products after stripping the forced factors of the exponent-eleven balance. -/

namespace E1052DivisorForestFive

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

/-- The stripped factor 8192 guarantees that the two-adic exponent is at least twelve. -/
theorem twelve_after_strip {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 12 ≤ a := by
  have dn : 8192 ∣ 2^(a+1)*6561*∏ p ∈ Q,p := by
    rw [← E]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 8192 ≠ 0) (by positivity)).mpr dn 2
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h).symm)
  have hz : ∑ q ∈ Q, q.factorization 2 = 0 := sum_eq_zero hq0
  have hu : Nat.factorization 8192 2 = 13 := by decide +kernel
  have hv : Nat.factorization 6561 2 = 0 := by decide +kernel
  rw [hu,Nat.factorization_mul (by positivity) hnp,Nat.factorization_mul (by positivity)
    (by decide),Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    hv,Nat.factorization_prod_apply hnq,hz] at v
  omega

/-- Every admissible balanced kernel after stripping the six forced primes must contain five. -/
theorem five_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 5 ∈ Q := by
  classical
  by_contra h5
  let β (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else ((p:ℚ)+1)/(p-1:ℚ)
  have eqB (p : ℕ) (hp : p ∈ Q) : β p = ((p:ℚ)+1)/(p-1:ℚ) := by
    simp [β,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1]
  have hb (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1:ℚ) := by
    rw [eqB p hp]
    exact ⟨one_add_le_B (hQ p hp).1.two_le,le_rfl⟩
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩) bk (by decide) E β hb
    (fun _ _ c hc _ _ hbad => False.elim (hbad (eqB c hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound β M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [β])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have bound := three_leaf_bound T (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,fun he => h5 (he ▸ sub h),p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have tB : ∏ q ∈ T, β q ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
    rwa [prod_congr rfl (fun q hq => eqB q (sub hq))]
  have eq : (∏ q ∈ T, β q)*(∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, β q := prod_nonneg (fun q h => by
    have p := hb q (hL (mem_filter.mp h).1)
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans p.1)
  have tpos : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, β q)*(∏ q ∈ M, β q)) ≤
        (1025/1024)*(8192/6561)*(((12/10)*(24/22)*(48/46)*(70/69)^5)*
          ((β 3*β 7*β 31*β 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [β]
  exact (not_lt_of_ge main) upper

end E1052DivisorForestFive


namespace E1052DivisorForest

open Finset Function Relation

private theorem odd_dvd_of_odd {a p : ℕ} (ha : Odd a) (hp : p ∣ a) : Odd p := by
  obtain ⟨k,hk⟩ := hp
  exact (Nat.odd_mul.mp (hk ▸ ha)).1

private theorem product_of_threes (L : List ℕ) (h : ∀ p ∈ L, p = 3) : L.prod = 3^L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := h p List.mem_cons_self
    have hL := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.prod_cons,List.length_cons,hp,hL,pow_succ,Nat.mul_comm 3]

theorem exists_large_prime_of_not_dvd_27 {a : ℕ} (hOdd : Odd a) (hLarge : 10 ≤ a)
    (hNot : ¬27 ∣ a) : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ a := by
  by_contra! hNone
  have hEvery (p : ℕ) (hp : p ∈ a.primeFactorsList) : p = 3 := by
    obtain ⟨hP,hDvd⟩ := (Nat.mem_primeFactorsList hOdd.pos.ne').mp hp
    have hpOdd := odd_dvd_of_odd hOdd hDvd
    have hP2 := hP.two_le
    have hPsmall : p < 5 := by
      by_contra! hg
      exact hNone p hP hg hDvd
    have hParity := Nat.odd_iff.mp hpOdd
    omega
  have hPow := product_of_threes a.primeFactorsList hEvery
  rw [Nat.prod_primeFactorsList hOdd.pos.ne'] at hPow
  let len := a.primeFactorsList.length
  change a=3^len at hPow
  have hLength : len < 3 := by
    by_contra! hg
    apply hNot
    rw [hPow]
    exact pow_dvd_pow 3 hg
  interval_cases len <;> omega

set_option maxHeartbeats 2500000 in
theorem prime_factor_profile {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a)
    (hBalance :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      let Q := (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
      (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q))
    (hFiveMem :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      5 ∈ (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun S : Finset ℕ => S ∪ S.biUnion
      (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
    a.primeFactorsList.length ≤ 3 ∧ (a.primeFactorsList.length=3 →
      ∃ T ⊆ Q,
        (5 ∉ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-3)*9*(∏ q ∈ T,q)) ∨
        (5 ∈ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-6)*81*(∏ q ∈ T,q))) := by
  classical
  let binaryAllowance (b : ℕ) : ℕ :=
    3*b/2 + if b = 7 then 1 else 0

  have allowance_gap {b : ℕ} (hb : b ≤ 8) :
      33*3^b < 32*2^(binaryAllowance b+1) := by
    interval_cases b <;> decide

  have seed_quotient_near_binary {d e x : ℕ} (hd : 5 ≤ d)
      (hx : (2^d+1)*x = 2^(d+e)+1) : 32*2^e ≤ 33*x := by
    have hdPow : 32 ≤ (2:ℕ)^d := by
      calc
        32 = (2:ℕ)^5 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
    have hSmall : 32*((2:ℕ)^d+1) ≤ 33*2^d := by omega
    apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℕ)^d+1)
    calc
      _ = (32*((2:ℕ)^d+1))*2^e := by ac_rfl
      _ ≤ (33*2^d)*2^e := Nat.mul_le_mul_right _ hSmall
      _ = 33*2^(d+e) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 33*(2^(d+e)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := by rw [← hx]; ac_rfl

  have seed_stage_allowance {e alpha beta x : ℕ} (hb : beta ≤ 8)
      (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta) :
      e ≤ alpha+binaryAllowance beta := by
    by_contra! hn
    have hPow : (2:ℕ)^(alpha+(binaryAllowance beta+1)) ≤ 2^e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hGap : 33*(2^alpha*3^beta) < 32*2^e := by
      calc
        _ = 2^alpha*(33*3^beta) := by ac_rfl
        _ < 2^alpha*(32*2^(binaryAllowance beta+1)) :=
          Nat.mul_lt_mul_of_pos_left (allowance_gap hb) (by positivity)
        _ = 32*2^(alpha+(binaryAllowance beta+1)) := by
          rw [pow_add (2:ℕ) alpha (binaryAllowance beta+1)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hPow
    exact (not_lt_of_ge (hNear.trans (Nat.mul_le_mul_left _ hCost))) hGap


  -- The affine allowance is tight at beta = 2 or 4. A group containing five
  -- then has weight at least 6/5, which makes its binary allowance smaller.
  have charge_price {e alpha beta x : ℕ} {S : Finset ℕ}
      (hEight : beta ≤ 8) (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta)
      (hMarked : 5 ∈ S → 6*x ≤ 5*(2^alpha*3^beta))
      (hZero : beta=0 → alpha≠e) :
      8*e+2+2*(if 5 ∈ S then 1 else 0) ≤ 8*alpha+13*beta := by
    have hBound := seed_stage_allowance hEight hNear hCost
    by_cases zero : beta=0
    · subst beta
      have hv : binaryAllowance 0=0 := by decide
      rw [hv] at hBound
      have := hZero rfl
      split <;> omega
    by_cases two : beta=2
    · subst beta
      have hv : binaryAllowance 2=3 := by decide
      rw [hv] at hBound
      by_cases mem : 5 ∈ S
      · have h6 := hMarked mem
        have short : e < alpha+3 := by
          by_contra! far
          have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) far
          rw [pow_add] at power
          norm_num at power h6
          have pos : 0 < (2:ℕ)^alpha := by positivity
          omega
        rw [if_pos mem]
        omega
      · rw [if_neg mem]
        omega
    by_cases seven : beta=7
    · subst beta
      have hv : binaryAllowance 7=11 := by decide
      rw [hv] at hBound
      by_cases mem : 5 ∈ S
      · have h6 := hMarked mem
        have short : e < alpha+11 := by
          by_contra! far
          have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) far
          rw [pow_add] at power
          norm_num at power h6
          have pos : 0 < (2:ℕ)^alpha := by positivity
          omega
        rw [if_pos mem]
        omega
      · rw [if_neg mem]
        omega
    have slack : 8*binaryAllowance beta+4 ≤ 13*beta := by
      interval_cases beta <;> first | contradiction | decide
    split <;> omega
  let RootPath (children : ℕ → Finset ℕ) :=
    ReflTransGen (fun p q => q ∈ children p)

  let RootedSupport (Q roots : Finset ℕ) (children : ℕ → Finset ℕ) : Prop :=
    roots ⊆ Q ∧
    (∀ {p q : ℕ}, p ∈ Q → q ∈ children p → q ∈ Q) ∧
    (∀ {p r : ℕ}, p ∈ Q → r ∈ roots → r ∉ children p) ∧
    (∀ {p q t : ℕ}, p ∈ Q → q ∈ Q → t ∈ children p → t ∈ children q → p = q) ∧
    (∀ {p : ℕ}, p ∈ Q → ∃ r ∈ roots, RootPath children r p)

  have iterate_from_roots (roots : Finset ℕ) (children : ℕ → Finset ℕ) (n : ℕ) :
      ∀ p ∈ (fun S : Finset ℕ => S ∪ S.biUnion children)^[n] roots,
        ∃ r ∈ roots, RootPath children r p := by
    induction n with
    | zero =>
      intro p hp
      exact ⟨p,hp,.refl⟩
    | succ n ih =>
      intro p hp
      rw [iterate_succ_apply'] at hp
      rcases mem_union.mp hp with hOld | hNew
      · exact ih p hOld
      · obtain ⟨q,hq,hEdge⟩ := mem_biUnion.mp hNew
        obtain ⟨r,hr,hPath⟩ := ih q hq
        exact ⟨r,hr,hPath.tail hEdge⟩

  have path_mem {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r p : ℕ} (hr : r ∈ roots) (hPath : RootPath children r p) : p ∈ Q := by
    induction hPath with
    | refl => exact forest.1 hr
    | tail _ edge ih => exact forest.2.1 ih edge

  have root_unique {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r s p : ℕ} (hr : r ∈ roots) (hs : s ∈ roots)
      (hR : RootPath children r p) (hS : RootPath children s p) : r = s := by
    induction hR with
    | refl =>
      rcases hS.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact hEq
      · exact (forest.2.2.1 ((path_mem forest) hs hPrev) hr hEdge).elim
    | @tail prev t hPrev hEdge ih =>
      rcases hS.cases_tail with hEq | ⟨other,hOther,hLast⟩
      · subst t
        exact (forest.2.2.1 ((path_mem forest) hr hPrev) hs hEdge).elim
      · have hEq := forest.2.2.2.1 ((path_mem forest) hr hPrev)
          ((path_mem forest) hs hOther) hEdge hLast
        subst other
        exact ih hOther

  let rootOf {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (p : ℕ) : ℕ :=
    if hp : p ∈ Q then Classical.choose (forest.2.2.2.2 hp) else p

  have root_spec {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p : ℕ} (hp : p ∈ Q) :
      (rootOf forest) p ∈ roots ∧ RootPath children ((rootOf forest) p) p := by
    simp only [rootOf, dif_pos hp]
    exact Classical.choose_spec (forest.2.2.2.2 hp)

  have root_self {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r : ℕ} (hr : r ∈ roots) : (rootOf forest) r = r := by
    obtain ⟨hRoot,hPath⟩ := (root_spec forest) (forest.1 hr)
    exact (root_unique forest) hRoot hr hPath .refl

  have root_edge {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p t : ℕ} (hp : p ∈ Q) (hEdge : t ∈ children p) :
      (rootOf forest) t = (rootOf forest) p := by
    obtain ⟨hRootP,hPathP⟩ := (root_spec forest) hp
    obtain ⟨hRootT,hPathT⟩ := (root_spec forest) (forest.2.1 hp hEdge)
    exact (root_unique forest) hRootT hRootP hPathT (hPathP.tail hEdge)

  let region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R : Finset ℕ) : Finset ℕ :=
    Q.filter (fun p => (rootOf forest) p ∈ R)

  have region_mono {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R S : Finset ℕ} (hRS : R ⊆ S) : (region forest) R ⊆ (region forest) S := by
    intro p hp
    obtain ⟨hpQ,hpR⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpQ,hRS hpR⟩

  have region_all {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) : (region forest) roots = Q := by
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).1, fun hp => mem_filter.mpr ⟨hp,((root_spec forest) hp).1⟩⟩

  have region_sdiff {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R S : Finset ℕ) :
      (region forest) (R \ S) = (region forest) R \ (region forest) S := by
    ext p
    by_cases hp : p ∈ Q <;> simp [region,hp]

  have root_in_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) : R ⊆ (region forest) R := by
    intro r hr
    exact mem_filter.mpr ⟨forest.1 (hR hr),by rwa [(root_self forest) (hR hr)]⟩

  have children_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) :
      ((region forest) R).biUnion children = (region forest) R \ R := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,hChild⟩ := mem_biUnion.mp ht
      obtain ⟨hpQ,hpRoot⟩ := mem_filter.mp hp
      have htRoot : (rootOf forest) t ∈ R := by rwa [(root_edge forest) hpQ hChild]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨forest.2.1 hpQ hChild,htRoot⟩,
        fun htr => forest.2.2.1 hpQ (hR htr) hChild⟩
    · intro ht
      obtain ⟨htRegion,htNotRoot⟩ := mem_sdiff.mp ht
      obtain ⟨htQ,htRoot⟩ := mem_filter.mp htRegion
      rcases ((root_spec forest) htQ).2.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact (htNotRoot (hEq ▸ htRoot)).elim
      · have hp := (path_mem forest) (hR htRoot) hPrev
        have hpRoot : (rootOf forest) prev ∈ R := by
          rwa [← (root_edge forest) hp hEdge]
        exact mem_biUnion.mpr ⟨prev,mem_filter.mpr ⟨hp,hpRoot⟩,hEdge⟩

  let largePrimeFactors (x : ℕ) := x.primeFactors.filter (3 < ·)

  let seed (a : ℕ) : ℕ := 2^a+1

  let children (p : ℕ) := largePrimeFactors (p+1)

  let support (a : ℕ) :=
    (fun S : Finset ℕ => S ∪ S.biUnion children)^[a+1] (largePrimeFactors (seed a))

  let Balanced (a : ℕ) (Q : Finset ℕ) : Prop :=
    seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)

  let SimpleAboveThree (x : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → 3 < p → ¬ p*p ∣ x

  let shiftCharge (S : Finset ℕ) (p : ℕ) : ℕ :=
    ∑ q ∈ S, (q+1).factorization p

  have mem_largePrimeFactors {x p : ℕ} (hx : x ≠ 0) :
      p ∈ largePrimeFactors x ↔ p.Prime ∧ 3 < p ∧ p ∣ x := by
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp,hd,_⟩,hl⟩ => ⟨hp,hl,hd⟩, fun ⟨hp,hl,hd⟩ => ⟨⟨hp,hd,hx⟩,hl⟩⟩

  have balance_forest {a : ℕ} (hBalance : Balanced a (support a)) :
      RootedSupport (support a) (largePrimeFactors (seed a)) children ∧
      SimpleAboveThree (seed a) ∧ ∀ p ∈ support a, SimpleAboveThree (p+1) := by
    have hPrime (p : ℕ) (hp : p ∈ support a) : p.Prime ∧ p ≠ 2 :=
      ⟨(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1, by
        have hLarge := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).2
        omega⟩
    have hK : ∀ p : ℕ, p.Prime → p ∣ 6561 → p ∈ ({3} : Finset ℕ) := by
      intro p hp hd
      have hThree : p ∣ 3 := hp.dvd_of_dvd_pow (n := 8) hd
      exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hThree)
    obtain ⟨hClosed,hRoot,hUnique,hNoParent,hSimple,hSimpleShift,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := a) (K := 6561) (K' := 8192) hPrime hK (by
        dsimp only [Balanced,seed] at hBalance
        exact hBalance)
    have hSmall (p : ℕ) (hp : 3 < p) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) := by simp; omega
    have hFacts (p : ℕ) (hp : p ∈ largePrimeFactors (seed a)) := 
      (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hRoot r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd
    · intro p q hp hq
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hq
      exact hClosed q hP (hSmall q hLarge).1 (hSmall q hLarge).2 p hp hDvd
    · intro p r hp hr hChild
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hNoParent r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd p hp
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hChild).2.2
    · intro p q t hp hq ht ht'
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht
      exact hUnique t hP (hSmall t hLarge).1 (hSmall t hLarge).2 p hp q hq hDvd
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht').2.2
    · intro p hp
      exact iterate_from_roots _ _ _ p hp
    · intro r hr hl
      exact hSimple r hr (hSmall r hl).1 (hSmall r hl).2
    · intro p hp r hr hl
      exact hSimpleShift r hr (hSmall r hl).1 (hSmall r hl).2 p hp

  have odd_simple_factorization {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x) :
      x = 3^(x.factorization 3) * ∏ r ∈ largePrimeFactors x, r := by
    have hPred : x-1+1 = x := Nat.sub_add_cancel hOdd.pos
    have hTwo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat
    have hFactor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := x-1) (fun r hr => by
      obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
      rw [hPred]
      exact hSimple r hP hLarge)
    rw [hPred,hTwo,pow_zero,one_mul] at hFactor
    simpa only [largePrimeFactors,hPred] using hFactor

  have region_balance {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x * (∏ p ∈ S, (p+1)) =
        2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) * ∏ p ∈ S, p := by
    intro S
    let R := largePrimeFactors x
    have hSub : S ⊆ Q := filter_subset _ _
    have hRSub : R ⊆ S := (root_in_region forest) hRoots
    have hDisjoint : (S : Set ℕ).PairwiseDisjoint children := by
      intro p hp q hq hn
      exact disjoint_left.mpr (fun t ht ht' => hn (forest.2.2.2.1
        (hSub hp) (hSub hq) ht ht'))
    have hChildProduct : (∏ p ∈ S, ∏ q ∈ children p, q) = ∏ p ∈ S \ R, p := by
      rw [← prod_biUnion hDisjoint, (children_region forest) hRoots]
    have hTerms := prod_congr (s₁ := S) (s₂ := S) rfl (fun p hp =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := p) (fun r hr => by
        obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
        exact hSimpleShift p (hSub hp) r hP hLarge))
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hChildProduct] at hTerms
    calc
      _ = (3^(x.factorization 3) * ∏ r ∈ R, r) *
          (2^(shiftCharge S 2) * 3^(shiftCharge S 3) * ∏ p ∈ S \ R, p) := by
        exact congrArg₂ Nat.mul (odd_simple_factorization hOdd hSimple) hTerms
      _ = 2^(shiftCharge S 2) * (3^(x.factorization 3)*3^(shiftCharge S 3)) *
          ((∏ p ∈ S \ R, p)*(∏ r ∈ R, r)) := by ac_rfl
      _ = _ := by rw [← pow_add, prod_sdiff hRSub]

  have region_cost {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x ≤ 2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) := by
    intro S
    have hSub : S ⊆ Q := filter_subset _ _
    have hPositive : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hPrimes p (hSub hp)).pos
    apply Nat.le_of_mul_le_mul_right ?_ hPositive
    calc
      _ ≤ x*(∏ p ∈ S, (p+1)) := Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => Nat.le_succ p)
      _ = _ := region_balance forest hSimpleShift hOdd hSimple hRoots


  have marked_cost {Q roots : Finset ℕ} (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      5 ∈ S → 6*x ≤ 5*(2^(shiftCharge S 2)*3^(x.factorization 3+shiftCharge S 3)) := by
    intro S h5
    let B := 2^(shiftCharge S 2)*3^(x.factorization 3+shiftCharge S 3)
    have eq : x*(∏ p ∈ S, (p+1))=B*(∏ p ∈ S,p) :=
      region_balance forest hSimpleShift hOdd hSimple hRoots
    have rg := E1052ForestStages.balance_ratio
      (fun p (hp : p ∈ S) => (hPrimes p (mem_filter.mp hp).1).pos) eq
    have gg := E1052ForestStages.factor_le_gain h5
    have ge : (6:ℚ)/5 ≤ ∏ p ∈ S, (1+1/(p:ℚ)) := by norm_num at gg ⊢; exact gg
    have le := mul_le_mul_of_nonneg_right ge (show 0 ≤ (x:ℚ) by positivity)
    rw [rg] at le
    change 6*x ≤ 5*B
    exact_mod_cast (show (6:ℚ)*x ≤ 5*B by linarith)
  have seedOdd {a : ℕ} (ha : a ≠ 0) : Odd (seed a) :=
    (Even.pow_of_ne_zero (by decide : Even 2) ha).add_one

  have total_charges {a : ℕ} (ha : a ≠ 0) (hBalance : Balanced a (support a)) :
      shiftCharge (support a) 2+12 = a ∧
        (seed a).factorization 3+shiftCharge (support a) 3 = 8 := by
    let Q := support a
    change seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) at hBalance
    obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
    have hProduct := region_balance forest hSimpleShift (seedOdd ha) hSimple (Subset.refl _)
    dsimp only at hProduct
    rw [(region_all forest)] at hProduct
    have hPos : 0 < ∏ p ∈ Q, p :=
      prod_pos fun p hp => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1.pos
    have hEq : 2^(shiftCharge Q 2+13)*3^((seed a).factorization 3+shiftCharge Q 3) =
        2^(a+1)*3^8 := by
      apply Nat.eq_of_mul_eq_mul_right hPos
      rw [pow_add (2:ℕ) (shiftCharge Q 2) 13, show (2:ℕ)^13 = 8192 by decide]
      calc
        _ = (2^(shiftCharge Q 2)*3^((seed a).factorization 3+shiftCharge Q 3)*
            ∏ p ∈ Q, p)*8192 := by ac_rfl
        _ = (seed a*8192)*(∏ p ∈ Q, (p+1)) := by rw [← hProduct]; ac_rfl
        _ = _ := hBalance
    have hTwo := congrArg (padicValNat 2) hEq
    have hThree := congrArg (padicValNat 3) hEq
    rw [padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3),
        padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3)] at hTwo
    rw [padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2),
        padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2)] at hThree
    change shiftCharge (support a) 2+13 = a+1 at hTwo
    exact ⟨by omega,hThree⟩

  have seed_dvd_of_odd {d a : ℕ} (hOdd : Odd a) (hDiv : d ∣ a) : seed d ∣ seed a := by
    obtain ⟨k,hk⟩ := hDiv
    have hProd : Odd (d*k) := hk ▸ hOdd
    rw [hk]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (Nat.odd_mul.mp hProd).2

  have large_factors_mono {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hDiv : m ∣ n) :
      largePrimeFactors m ⊆ largePrimeFactors n := by
    intro p hp
    obtain ⟨hP,hLarge,hDvd⟩ := (mem_largePrimeFactors hm).mp hp
    exact (mem_largePrimeFactors hn).mpr ⟨hP,hLarge,hDvd.trans hDiv⟩

  have large_factors_quotient {y x z : ℕ} (hy : y ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
      (hProd : z = y*x) (hSimple : SimpleAboveThree z) :
      largePrimeFactors x = largePrimeFactors z \ largePrimeFactors y := by
    ext p
    rw [mem_sdiff,mem_largePrimeFactors hx,mem_largePrimeFactors hy,mem_largePrimeFactors hz]
    constructor
    · intro h
      refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
      · rw [hProd]
        exact h.2.2.mul_left _
      · intro hp
        apply hSimple p h.1 h.2.1
        rw [hProd]
        exact Nat.mul_dvd_mul hp.2.2 h.2.2
    · rintro ⟨⟨hP,hLarge,hDvd⟩,hn⟩
      rw [hProd] at hDvd
      exact ⟨hP,hLarge,(hP.dvd_mul.mp hDvd).resolve_left (fun hp => hn ⟨hP,hLarge,hp⟩)⟩

  let SeedForest (a : ℕ) :=
    RootedSupport (support a) (largePrimeFactors (seed a)) children

  let prefixSupport {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (region forest) (largePrimeFactors (seed d))

  let prefixAlpha {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    shiftCharge (prefixSupport forest d) 2

  let prefixBeta {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3

  have prefixBeta_le_eight {a d : ℕ} (forest : SeedForest a)
      (hSeedDiv : seed d ∣ seed a)
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) :
      prefixBeta forest d ≤ 8 := by
    have hSeed : (seed d).factorization 3 ≤ (seed a).factorization 3 :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).mpr hSeedDiv 3
    have hShift : shiftCharge (prefixSupport forest d) 3 ≤ shiftCharge (support a) 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [← hTotal]
    exact Nat.add_le_add hSeed hShift

  have is_seed_divisible_by_three {d : ℕ} (hd : Odd d) : 3 ∣ seed d := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd
    change 2^d%3=2 at h
    change 3 ∣ 2^d+1
    omega

  have initial_prefix {a d : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hDvd : d ∣ a) :
      8*d+2+2*(if 5 ∈ prefixSupport forest d then 1 else 0) ≤
        8*prefixAlpha forest d+13*prefixBeta forest d := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hRoots := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hSimpleD : SimpleAboveThree (seed d) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    have hCost := region_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots
    have hNear : 32*2^d ≤ 33*seed d := by
      change 32*2^d ≤ 33*(2^d+1)
      omega
    have hBeta := prefixBeta_le_eight forest hDiv hTotal
    have hCharge := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _)
      (is_seed_divisible_by_three hOddD)
    have hBetaPos : 0 < prefixBeta forest d := Nat.lt_of_lt_of_le hCharge (Nat.le_add_right _ _)
    exact charge_price hBeta hNear hCost
      (marked_cost forest hPrimes hSimpleShift (seedOdd hOddD.pos.ne') hSimpleD hRoots)
      (fun zero => by omega)

  have extend_prefix {a d r : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8)
      (hOddA : Odd a) (hOddD : Odd d) (hOddR : Odd r) (hFive : 5 ≤ d) (hR : 3 ≤ r) (hDvd : d*r ∣ a) :
      8*(d*r)+2+2*(if 5 ∈ prefixSupport forest (d*r) then 1 else 0)+
          8*prefixAlpha forest d+13*prefixBeta forest d ≤
        8*d+2*(if 5 ∈ prefixSupport forest d then 1 else 0)+
          8*prefixAlpha forest (d*r)+13*prefixBeta forest (d*r) := by
    have hDiv := seed_dvd_of_odd hOddA hDvd
    have hSimpleNew : SimpleAboveThree (seed (d*r)) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    obtain ⟨x,hX⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (d := d) hOddR
    change seed (d*r) = seed d*x at hX
    have hProductOdd : Odd (seed d*x) := hX ▸ seedOdd (Nat.mul_ne_zero hOddD.pos.ne' hOddR.pos.ne')
    have hOddX := (Nat.odd_mul.mp hProductOdd).2
    have hXpos := hOddX.pos
    have hXdiv : x ∣ seed (d*r) := by rw [hX]; exact dvd_mul_left _ _
    have hDividend : seed d ∣ seed (d*r) := ⟨x,hX⟩
    have hSimpleX : SimpleAboveThree x :=
      fun p hp hLarge hSq => hSimpleNew p hp hLarge (hSq.trans hXdiv)
    have hRootsNew := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hRootsX := large_factors_mono hXpos.ne' (Nat.succ_ne_zero _) (hXdiv.trans hDiv)
    have hRootsOld := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDividend
    let S := (region forest) (largePrimeFactors x)
    let alpha := shiftCharge S 2
    let beta := x.factorization 3 + shiftCharge S 3
    have hXroots : largePrimeFactors x = largePrimeFactors (seed (d*r)) \ largePrimeFactors (seed d) :=
      large_factors_quotient (Nat.succ_ne_zero _) hXpos.ne' (Nat.succ_ne_zero _) hX hSimpleNew
    have hSupport : S = prefixSupport forest (d*r) \ prefixSupport forest d := by
      change (region forest) (largePrimeFactors x) = _
      rw [hXroots,(region_sdiff forest)]
    have hSub : prefixSupport forest d ⊆ prefixSupport forest (d*r) := (region_mono forest) hRootsOld
    have hSum (p : ℕ) :
        shiftCharge S p + shiftCharge (prefixSupport forest d) p =
          shiftCharge (prefixSupport forest (d*r)) p := by
      dsimp only [shiftCharge]
      rw [hSupport, sum_sdiff hSub]
    have hFact : (seed (d*r)).factorization 3 = (seed d).factorization 3 + x.factorization 3 := by
      rw [hX, Nat.factorization_mul (Nat.succ_ne_zero _) hXpos.ne', Finsupp.add_apply]
    have hA : prefixAlpha forest d+alpha = prefixAlpha forest (d*r) := by
      have := hSum 2
      change alpha + prefixAlpha forest d = prefixAlpha forest (d*r) at this
      omega
    have hB : prefixBeta forest d+beta = prefixBeta forest (d*r) := by
      have := hSum 3
      change (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3 +
        (x.factorization 3 + shiftCharge S 3) =
        (seed (d*r)).factorization 3 + shiftCharge (prefixSupport forest (d*r)) 3
      omega
    have hStageBeta : beta ≤ 8 := by
      have := prefixBeta_le_eight forest hDiv hTotal
      omega
    have hLe : d ≤ d*r := Nat.le_mul_of_pos_right _ hOddR.pos
    let e := d*r-d
    have hE : d+e=d*r := by dsimp [e]; omega
    have hNear : 32*2^e ≤ 33*x := seed_quotient_near_binary hFive (by
      rw [hE]
      exact hX.symm)
    have hCost : x ≤ 2^alpha*3^beta :=
      region_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX

    have vacuous (hz : beta=0) (eq : alpha=e) : False := by
      have hSubQ : S ⊆ support a := filter_subset _ _
      have hpr (q : ℕ) (hq : q ∈ S) :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q (hSubQ hq)
      have hcl (q : ℕ) (hq : q ∈ S) : children q ⊆ S := by
        intro z hz
        have hz' : z ∈ S.biUnion children := mem_biUnion.mpr ⟨q,hq,hz⟩
        have sc : S.biUnion children ⊆ S := by
          change ((region forest) (largePrimeFactors x)).biUnion children ⊆ S
          rw [children_region forest hRootsX]
          exact sdiff_subset
        exact sc hz'
      have hu (q : ℕ) (hq : q ∈ S) (t : ℕ) (ht : t ∈ S)
          (z : ℕ) (hz : z ∈ children q) (hz' : z ∈ children t) :=
        forest.2.2.2.1 (hSubQ hq) (hSubQ ht) hz hz'
      have hPure (q : ℕ) (hq : q ∈ S) (dv : 3 ∣ q+1) : False := by
        have v : 0 < (q+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
        have v' : (q+1).factorization 3 ≤ shiftCharge S 3 :=
          single_le_sum (fun t _ => Nat.zero_le ((t+1).factorization 3)) hq
        change x.factorization 3 + shiftCharge S 3 = 0 at hz
        omega
      have he3 : 3 ≤ e := by
        have := Nat.mul_le_mul_left d hR
        omega
      have ex : x*(∏ q ∈ S,(q+1))=2^alpha*3^beta*(∏ q ∈ S,q) :=
        region_balance forest hSimpleShift hOddX hSimpleX hRootsX
      rw [hz,eq,pow_zero,mul_one] at ex
      exact E1052ForestStages.no_free_stage hFive hOddD he3 hpr hcl hu hPure
        (by rw [hE]; exact hX.symm) ex
    have price := charge_price hStageBeta hNear hCost
      (marked_cost forest hPrimes hSimpleShift hOddX hSimpleX hRootsX) vacuous
    change 8*e+2+2*(if 5 ∈ S then 1 else 0) ≤ 8*alpha+13*beta at price
    have mark : (if 5 ∈ S then 1 else 0 : ℕ) + (if 5 ∈ prefixSupport forest d then 1 else 0) =
        (if 5 ∈ prefixSupport forest (d*r) then 1 else 0) := by
      rw [hSupport]
      by_cases old : 5 ∈ prefixSupport forest d
      · simp [old,hSub old]
      · by_cases new : 5 ∈ prefixSupport forest (d*r) <;> simp [old,new]
    rw [← mark,← hA,← hB]
    omega

  have prefix_chain {a : ℕ} (forest : SeedForest a)
      (hPrimes : ∀ p ∈ support a, p.Prime) (hSimple : SimpleAboveThree (seed a))
      (hSimpleShift : ∀ p ∈ support a, SimpleAboveThree (p+1))
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) (hOddA : Odd a)
      (L : List ℕ) :
      ∀ d, Odd d → 5 ≤ d → (∀ p ∈ L, Odd p ∧ 3 ≤ p) → a = d*L.prod →
        8*a+2*L.length+2*(if 5 ∈ prefixSupport forest a then 1 else 0)+
          8*prefixAlpha forest d+13*prefixBeta forest d ≤
        8*d+2*(if 5 ∈ prefixSupport forest d then 1 else 0)+
          8*prefixAlpha forest a+13*prefixBeta forest a := by
    induction L with
    | nil =>
      intro d _ _ _ hProd
      simp only [List.prod_nil,Nat.mul_one] at hProd
      subst d
      simp
    | cons p L ih =>
      intro d hd hFive hOdd hProd
      obtain ⟨hp,ht⟩ := hOdd p List.mem_cons_self
      have hNewProd : a = (d*p)*L.prod := by simpa [List.prod_cons,Nat.mul_assoc] using hProd
      have hDvd : d*p ∣ a := ⟨L.prod,hNewProd⟩
      have hInc := extend_prefix forest hPrimes hSimple hSimpleShift hTotal hOddA hd hp hFive ht hDvd
      have hFiveNew := hFive.trans (Nat.le_mul_of_pos_right d hp.pos)
      have hNext := ih (d*p) (Nat.odd_mul.mpr ⟨hd,hp⟩) hFiveNew
        (fun q hq => hOdd q (List.mem_cons_of_mem _ hq)) hNewProd
      simp only [List.length_cons]
      omega

  obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
  obtain ⟨hTwo,hThree⟩ := total_charges hOdd.pos.ne' hBalance
  have hPrimes (q : ℕ) (hq : q ∈ support a) := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q hq).1
  let L := a.primeFactorsList.erase p
  have hMem := (Nat.mem_primeFactorsList_iff_dvd hOdd.pos.ne' hp).mpr hDvd
  have hPerm : (p::L).Perm a.primeFactorsList := (List.perm_cons_erase hMem).symm
  have hProd : a = p*L.prod := by
    have hEq := hPerm.prod_eq
    rw [Nat.prod_primeFactorsList hOdd.pos.ne',List.prod_cons] at hEq
    exact hEq.symm
  have hOddL (q : ℕ) (hq : q ∈ L) : Odd q ∧ 3 ≤ q := by
    have hm := List.mem_of_mem_erase hq
    have ho := odd_dvd_of_odd hOdd (Nat.dvd_of_mem_primeFactorsList hm)
    have pr := Nat.prime_of_mem_primeFactorsList hm
    have := pr.two_le
    have := Nat.odd_iff.mp ho
    exact ⟨ho,by omega⟩
  have hStart := initial_prefix forest hPrimes hSimple hSimpleShift hThree hOdd
    (odd_dvd_of_odd hOdd hDvd) hDvd
  have hChain := prefix_chain forest hPrimes hSimple hSimpleShift hThree hOdd L p
    (odd_dvd_of_odd hOdd hDvd) hFive hOddL hProd
  have hFullA : prefixAlpha forest a = shiftCharge (support a) 2 := by
    change shiftCharge ((region forest) (largePrimeFactors (seed a))) 2 = _
    rw [(region_all forest)]
  have hFullB : prefixBeta forest a = 8 := by
    change (seed a).factorization 3+shiftCharge ((region forest) (largePrimeFactors (seed a))) 3 = _
    rw [(region_all forest),hThree]
  have hFullMark : 5 ∈ prefixSupport forest a := by
    change 5 ∈ (region forest) (largePrimeFactors (seed a))
    rw [region_all forest]
    exact hFiveMem
  rw [hFullA,hFullB,if_pos hFullMark] at hChain
  have hlen := hPerm.length_eq
  simp only [List.length_cons] at hlen
  refine ⟨by omega,?_⟩
  intro length3
  let T := prefixSupport forest p
  let A := prefixAlpha forest p
  let b := prefixBeta forest p
  have tight : 8*p+2+2*(if 5 ∈ T then 1 else 0) = 8*A+13*b := by
    change 8*p+2+2*(if 5 ∈ prefixSupport forest p then 1 else 0) =
      8*prefixAlpha forest p+13*prefixBeta forest p
    omega
  have sd := seed_dvd_of_odd hOdd hDvd
  have b8 : b ≤ 8 := prefixBeta_le_eight forest sd hThree
  have ps : SimpleAboveThree (seed p) := fun t ht hl dv => hSimple t ht hl (dv.trans sd)
  have rr := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) sd
  have eq : (2^p+1)*(∏ q ∈ T,(q+1))=2^A*3^b*(∏ q ∈ T,q) :=
    region_balance forest hSimpleShift (seedOdd hp.ne_zero) ps rr
  refine ⟨T,filter_subset _ _,?_⟩
  by_cases mem : 5 ∈ T
  · rw [if_pos mem] at tight
    have b4 : b=4 := by omega
    have ab : A=p-6 := by omega
    exact Or.inr ⟨mem,by simpa only [b4,ab,show (3:ℕ)^4=81 by decide] using eq⟩
  · rw [if_neg mem] at tight
    have b2 : b=2 := by omega
    have ab : A=p-3 := by omega
    exact Or.inl ⟨mem,by simpa only [b2,ab,show (3:ℕ)^2=9 by decide] using eq⟩

theorem all_prime_factors {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a)
    (hBalance :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      let Q := (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
      (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q))
    (hFiveMem :
      let roots := (2^a+1).primeFactors.filter (3 < ·)
      5 ∈ (fun S : Finset ℕ => S ∪ S.biUnion
        (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots) :
    a.primeFactorsList.length ≤ 3 :=
  (prime_factor_profile hOdd hp hFive hDvd hBalance hFiveMem).1

end E1052DivisorForest


namespace E1052DivisorForest
open Finset Function
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3
  (old_seed primes_in_support unitary_support)

/-- When 27 divides the odd exponent, the prime 5 would divide both 19+1 and 79+1. -/
theorem no_divisor_27 {a : ℕ} {Q : Finset ℕ} (ho : Odd a)
    (pr : ∀ p ∈ Q, Nat.Prime p ∧ 3 < p)
    (bal : (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q)) : ¬27 ∣ a := by
  rintro ⟨k,hk⟩
  have ko := (Nat.odd_mul.mp (hk ▸ ho)).2
  have sd : (2:ℕ)^27+1 ∣ 2^a+1 := by rw [hk]; exact old_seed ko
  have bk := prime_dvd_prime_pow (e:=8) Nat.prime_three
  change ∀ c : ℕ, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨cl,rt,un,_⟩ := facts (fun p hp => ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩) bk bal
  have r19 := rt 19 (by norm_num) (by decide) (by decide) ((by decide : 19 ∣ (2:ℕ)^27+1).trans sd)
  have r87 := rt 87211 (by norm_num) (by decide) (by decide) ((by decide : 87211 ∣ (2:ℕ)^27+1).trans sd)
  have s21 := cl 21803 (by norm_num) (by decide) (by decide) 87211 r87 (by decide)
  have s79 := cl 79 (by norm_num) (by decide) (by decide) 21803 s21 (by decide)
  have eq := un 5 (by norm_num) (by decide) (by decide) 19 r19 79 s79 (by decide) (by decide)
  omega

/-- Five is forced in every stripped support by the existing Graham estimate. -/
theorem five_of_stripped {a : ℕ} {Q : Finset ℕ}
    (pp : ∀ p ∈ Q, Nat.Prime p ∧ 3 < p) (dis : Disjoint Q {7,17,67,83,331,661})
    (bal : (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q)) : 5 ∈ Q := by
  have twelve := E1052DivisorForestFive.twelve_after_strip
    (fun q (hq : q ∈ Q) => ⟨(pp q hq).1,by have := (pp q hq).2; omega⟩) bal
  exact E1052DivisorForestFive.five_after_strip (by omega) (fun q hq => by
    obtain ⟨pq,gt⟩ := pp q hq
    have hx : q ∉ ({7,17,67,83,331,661} : Finset ℕ) := fun h => Finset.disjoint_left.mp dis hq h
    refine ⟨pq,by omega,by omega,?_,?_⟩
    · rintro rfl; exact hx (by decide)
    · rintro rfl; exact hx (by decide)) bal

/-- The three-factor bound for the stripped balance needs neither a root-count assumption
nor a sieve on the exponent. -/
theorem stripped_omega {a : ℕ} (ho : Odd a) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ p ∈ Q,(p+1))=2^(a+1)*6561*(∏ p ∈ Q,p) →
    a.primeFactorsList.length ≤ 3 := by
  intro roots Q dis bal
  have pp (p : ℕ) (hp : p ∈ Q) := primes_in_support a p hp
  have twelve := E1052DivisorForestFive.twelve_after_strip
    (fun q (hq : q ∈ Q) => ⟨(pp q hq).1,by have := (pp q hq).2; omega⟩) bal
  have p5 := five_of_stripped pp dis bal
  obtain ⟨p,pr,gt,dv⟩ := exists_large_prime_of_not_dvd_27 ho (by omega) (no_divisor_27 ho pp bal)
  exact all_prime_factors ho pr gt dv bal p5

/-- At the three-factor boundary each prime divisor p≥5 has a set of successor primes
for its own binary seed. Whether it contains 5 fixes its exact two- and three-adic balance. -/
theorem three_factor_seed {a p : ℕ} (ho : Odd a) (pr : p.Prime) (large : 5 ≤ p) (dv : p ∣ a)
    (three : a.primeFactorsList.length = 3) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ q ∈ Q,(q+1))=2^(a+1)*6561*(∏ q ∈ Q,q) →
    ∃ T ⊆ Q, (5 ∉ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-3)*9*(∏ q ∈ T,q)) ∨
      (5 ∈ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-6)*81*(∏ q ∈ T,q)) := by
  intro roots Q dis bal
  have five := five_of_stripped (primes_in_support a) dis bal
  exact (prime_factor_profile ho pr large dv bal five).2 three

/-- If 3 is the sole repeated odd prime and occurs eleven times, the odd two-adic exponent
of a unitary perfect number has at most three prime factors, counted with multiplicity. -/
theorem unitary_omega {n : ℕ} (hp : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (e : n.factorization 3=11)
    (ho : Odd (padicValNat 2 n)) : (padicValNat 2 n).primeFactorsList.length ≤ 3 := by
  obtain ⟨_,dis,bal⟩ := unitary_support hp rep e
  exact stripped_omega ho dis bal

/-- For every smoothness bound B≥1 the exponents in this family are at most B cubed. -/
theorem smooth_cube {a B : ℕ} (ha : 0 < a) (hB : 1 ≤ B) (h : a.primeFactorsList.length ≤ 3)
    (smooth : ∀ p ∈ a.primeFactorsList, p ≤ B) : a ≤ B^3 := by
  have aux (L : List ℕ) (hyp : ∀ p ∈ L, p ≤ B) : L.prod ≤ B^L.length := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.prod_cons,List.length_cons,pow_succ]
      rw [Nat.mul_comm _ B]
      exact Nat.mul_le_mul (hyp _ List.mem_cons_self) (ih (fun p hp => hyp _ (List.mem_cons_of_mem _ hp)))
  have le := aux a.primeFactorsList smooth
  rw [Nat.prod_primeFactorsList ha.ne'] at le
  exact le.trans (Nat.pow_le_pow_right (by omega) h)

end E1052DivisorForest


namespace E1052DivisorForest

/-- The previously proposed saturated ternary-ledger case is empty. -/
theorem saturated_impossible {a : ℕ} (h : a.primeFactorsList.length ≤ 3)
    (sat : padicValNat 3 a + (a.primeFactorsList.filter (fun q => q%3=2)).length = 4) : False := by
  have counted (L : List ℕ) :
      L.count 3+(L.filter (fun q => q%3=2)).length ≤ L.length := by
    induction L with
    | nil => simp
    | cons q L ih =>
      by_cases hq : q=3
      · subst q
        simp [List.count_cons] at *
        omega
      · by_cases hr : q%3=2 <;> simp [List.count_cons,hq,hr] at * <;> omega
  have le := counted a.primeFactorsList
  rw [Nat.primeFactorsList_count_eq,Nat.factorization_def _ Nat.prime_three] at le
  omega
end E1052DivisorForest

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R2

open Finset Function E1052DivisorForest

/-- Bound the prime exponents. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    3 ≤ roots.card → a.primeFactorsList.length = 1 → a ≤ B

/-- Bound each prime divisor of semiprime exponents, including squares. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    3 ≤ roots.card → a.primeFactorsList.length = 2 → ∀ p ∈ a.primeFactorsList, p ≤ B

/-- Bound each prime divisor when the exponent has exactly three prime factors. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    3 ≤ roots.card → a.primeFactorsList.length = 3 → ∀ p ∈ a.primeFactorsList, 5 ≤ p →
    (∃ T ⊆ Q, (5 ∉ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-3)*9*(∏ q ∈ T,q)) ∨
      (5 ∈ T ∧ (2^p+1)*(∏ q ∈ T,(q+1))=2^(p-6)*81*(∏ q ∈ T,q))) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨B₁,t₁⟩ ⟨B₂,t₂⟩ ⟨B₃,t₃⟩
  let B := max 5 (max B₂ B₃)
  refine ⟨max B₁ (B^3),?_⟩
  intro a ha ho roots Q dis eleven bal sieve _ nr
  have le := stripped_omega ho dis bal
  have pos : 0 < a.primeFactorsList.length := by
    by_contra! hn
    have emp : a.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    have eq := Nat.prod_primeFactorsList ho.pos.ne'
    rw [emp,List.prod_nil] at eq
    omega
  rcases (show a.primeFactorsList.length = 1 ∨ a.primeFactorsList.length = 2 ∨ a.primeFactorsList.length = 3 by omega) with one | two | three
  · exact (t₁ a ha ho dis eleven bal sieve nr one).trans (le_max_left _ _)
  · have bound := t₂ a ha ho dis eleven bal sieve nr two
    exact (smooth_cube ho.pos (show 1 ≤ B from (by decide : 1 ≤ 5).trans (le_max_left _ _)) le (B:=B)
      (fun p hp => (bound p hp).trans ((le_max_left B₂ B₃).trans (le_max_right 5 _)))).trans (le_max_right _ _)
  · have bound (p : ℕ) (hp : p ∈ a.primeFactorsList) : p ≤ B := by
      by_cases large : 5 ≤ p
      · obtain ⟨pr,dv⟩ := (Nat.mem_primeFactorsList ho.pos.ne').mp hp
        have seed := three_factor_seed ho pr large dv three dis bal
        exact (t₃ a ha ho dis eleven bal sieve nr three p hp large seed).trans
          ((le_max_right B₂ B₃).trans (le_max_right 5 _))
      · exact (show p ≤ 5 by omega).trans (le_max_left _ _)
    exact (smooth_cube ho.pos ((by decide : 1 ≤ 5).trans (le_max_left _ _)) le bound).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R2
