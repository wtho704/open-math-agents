import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4
import Mathlib

/-!
# Primitive prime divisors and distinct successors in unitary perfect numbers

Suppose z >= 5 is the sole repeated odd prime of a unitary perfect number n.
Write its even exponent as e = 2^s m with m odd. The theorem unitary_pairs
attaches two distinct simple odd primes r_d and q_d of n to each divisor d of m.
All 2 tau(m) primes are distinct. The order of z modulo r_d is exactly
2^(s+1)d. The prime q_d divides r_d+1 and lies outside both z^e+1 and 2^a+1,
where a is the exponent of two. In particular 2 tau(m) <= a.

Evaluate the cyclotomic polynomial of index d at -z^(2^s). Its normalized
first nonconstant coefficient is 1 or -1. A squarefree product of primes
2*z^j-1 has first nonconstant base-z digit 2 or -2, since its least j occurs
exactly once. Multiplication by a single factor 2 would already violate the
constant-term congruence. Thus each cyclotomic factor has a prime with an
ordinary odd successor. Squarefreeness separates the factors, and the unitary
balance prevents two source primes from sharing that successor.

In the assigned nineteen case, 3 and 5 give two further simple primes and
a >= 2 tau(m)+4. An independent calculation modulo 19 yields a source prime r
with r^6 != 1 modulo 19. The entire odd cofactor (r+1)/2 is at least 2^s+1
and divides the product of the simple primes outside both sources. The reduction
uses this restriction in the pure power-of-two case and the matching for a
nontrivial odd part. The two uniform upper bounds remain open.

Credit to @adammcarter for the balance, prime support and uniqueness lemmas,
@AlfredMelson for the earlier repeated-nineteen successor and dyadic-order
arguments, and @PetrouilFan for the parent reduction.
-/

namespace UnitaryLayers
open Polynomial

private theorem expand_step (layer : ℕ → ℤ → ℤ)
    (eval_layer : ∀ d x, layer d x =
      if d=1 then -((cyclotomic d ℤ).eval x) else (cyclotomic d ℤ).eval x)
    {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (x : ℤ) :
    if p ∣ d then layer (d*p) x = layer d (x^p)
    else layer (d*p) x * layer d x = layer d (x^p) := by
  have hdp : d*p ≠ 1 := by nlinarith [hp.two_le]
  split_ifs with h
  · have hd1 : d ≠ 1 := fun e => hp.not_dvd_one (e ▸ h)
    have M := congrArg (Polynomial.eval x) (Polynomial.cyclotomic_expand_eq_cyclotomic hp h ℤ)
    simpa [eval_layer, hdp, hd1, expand_eval, Nat.mul_comm] using M.symm
  · have M := congrArg (Polynomial.eval x) (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp h ℤ)
    simp only [eval_mul, expand_eval] at M
    by_cases h1 : d=1
    · simp only [eval_layer, if_neg hdp, if_pos h1, mul_neg, neg_inj]
      exact M.symm
    · simpa [eval_layer, hdp, h1] using M.symm

private theorem vanish {x : ℤ} {u v : ℕ} (h : u ≤ v) :
    x^v ≡ 0 [ZMOD x^u] := Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow x h)

/-- The first nonconstant coefficient of each normalized cyclotomic polynomial is a unit. -/
theorem first_digit (layer : ℕ → ℤ → ℤ)
    (eval_layer : ∀ d x, layer d x =
      if d=1 then -((cyclotomic d ℤ).eval x) else (cyclotomic d ℤ).eval x)
    (d : ℕ) (hd : 0 < d) :
    ∃ h : ℕ, 0 < h ∧ ∃ s : ℤ, (s=1 ∨ s = -1) ∧
      ∀ x : ℤ, layer d x ≡ 1 + s*x^h [ZMOD x^(h+1)] := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d=1
    · subst d
      refine ⟨1, by decide, -1, Or.inr rfl, fun x => ?_⟩
      simp [eval_layer, cyclotomic_one, sub_eq_add_neg, add_comm]
    let p := d.minFac
    let m := d/p
    have hp : p.Prime := Nat.minFac_prime h1
    have hdvd : p ∣ d := Nat.minFac_dvd d
    have hmp : m*p=d := Nat.div_mul_cancel hdvd
    have hm : 0 < m := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hmp; omega)
    have hlt : m < d := by nlinarith [hp.two_le]
    obtain ⟨h, hh, s, hs, old⟩ := ih m hlt hm
    rw [← hmp]
    by_cases divides : p ∣ m
    · refine ⟨p*h, Nat.mul_pos hp.pos hh, s, hs, fun x => ?_⟩
      rw [show layer (m*p) x = layer m (x^p) by simpa [divides] using expand_step layer eval_layer hp hm x]
      have H := old (x^p)
      simp only [←pow_mul] at H
      exact H.of_dvd (pow_dvd_pow x (by nlinarith [hp.two_le] : p*h+1 ≤ p*(h+1)))
    · refine ⟨h, hh, -s, by rcases hs with rfl|rfl <;> norm_num, fun x => ?_⟩
      have E : layer (m*p) x * layer m x = layer m (x^p) := by
        simpa [divides] using expand_step layer eval_layer hp hm x
      have H := old (x^p)
      simp only [←pow_mul] at H
      have big : h+1 ≤ p*h := by nlinarith [hp.two_le]
      have R := H.of_dvd (pow_dvd_pow x (by nlinarith [hp.two_le] : h+1 ≤ p*(h+1)))
      have Z := (vanish (x:=x) big).mul_left s
      have RR : layer (m*p) x * layer m x ≡ 1 [ZMOD x^(h+1)] := by
        rw [E]; simpa using R.trans (Z.add_left 1)
      have ZZ : (x^h)^2 ≡ 0 [ZMOD x^(h+1)] := by
        rw [←pow_mul]; exact vanish (by omega)
      have inv : (1+s*x^h)*(1-s*x^h) ≡ 1 [ZMOD x^(h+1)] := by
        rw [show (1+s*x^h)*(1-s*x^h)=1-s^2*(x^h)^2 by ring]
        simpa using (Int.ModEq.refl 1).sub (ZZ.mul_left (s^2))
      have inv' := (((old x).mul_right (1-s*x^h)).trans inv).mul_left (layer (m*p) x)
      have eq' := RR.mul_right (1-s*x^h)
      simpa [mul_assoc, sub_eq_add_neg] using inv'.symm.trans (by simpa [mul_assoc,sub_eq_add_neg] using eq')

end UnitaryLayers

namespace UnitaryLayers

variable {base : ℕ}

theorem to_base_modulus {i : ℕ} {a b : ℤ} (H : a ≡ b [ZMOD (base:ℤ)^(i+1)]) :
    a ≡ b [ZMOD (base:ℤ)] := H.of_dvd (dvd_pow_self _ (by omega))

theorem power_multiple {i : ℕ} (hi : 0 < i) (c : ℤ) :
    c*(base:ℤ)^i ≡ 0 [ZMOD (base:ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)

theorem cancel_digit (large : 5 ≤ base) {i : ℕ} {u a b : ℤ}
    (H : u+a*(base:ℤ)^i ≡ u+b*(base:ℤ)^i [ZMOD (base:ℤ)^(i+1)]) : (base:ℤ) ∣ b-a := by
  have positive : (0:ℤ) < base := by omega
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp H
  rw [pow_succ] at hk
  have eq : (b-a)*(base:ℤ)^i = ((base:ℤ)*k)*(base:ℤ)^i := by linear_combination hk
  exact ⟨k, mul_right_cancel₀ (by positivity : (base:ℤ)^i ≠ 0) eq⟩

theorem small_digit (large : 5 ≤ base) {x : ℤ} (H : (base:ℤ) ∣ x)
    (bound : -4 ≤ x ∧ x ≤ 4) : x=0 := by
  obtain ⟨k,hk⟩ := H
  rcases lt_trichotomy k 0 with h|rfl|h
  · have I := mul_le_mul_of_nonneg_left (by omega : k ≤ -1) (by positivity : (0:ℤ) ≤ base)
    simp only [mul_neg, mul_one] at I
    omega
  · simpa using hk
  · have I := mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (by positivity : (0:ℤ) ≤ base)
    simp only [mul_one] at I
    omega

/-- Two different positions or two different nonzero digits cannot encode the same integer. -/
theorem different_digits (large : 5 ≤ base) {D u v w z : ℤ} {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hu : u=1 ∨ u = -1) (hw : w=1 ∨ w = -1)
    (hv : v=1 ∨ v = -1) (hz : z=2 ∨ z = -2)
    (A : D ≡ u+v*(base:ℤ)^i [ZMOD (base:ℤ)^(i+1)])
    (B : D ≡ w+z*(base:ℤ)^j [ZMOD (base:ℤ)^(j+1)]) : False := by
  have U : D ≡ u [ZMOD (base:ℤ)] := by simpa using (to_base_modulus A).trans ((power_multiple hi v).add_left u)
  have W : D ≡ w [ZMOD (base:ℤ)] := by simpa using (to_base_modulus B).trans ((power_multiple hj z).add_left w)
  have uw : u=w := by
    have hh := Int.modEq_iff_dvd.mp (U.symm.trans W)
    have := small_digit large hh (by rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> norm_num)
    omega
  subst w
  rcases lt_trichotomy i j with h|rfl|h
  · have small := B.of_dvd (pow_dvd_pow (base:ℤ) (by omega : i+1 ≤ j+1))
    have Z : z*(base:ℤ)^j ≡ 0 [ZMOD (base:ℤ)^(i+1)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    have E : u+v*(base:ℤ)^i ≡ u+0*(base:ℤ)^i [ZMOD (base:ℤ)^(i+1)] := by
      simpa using A.symm.trans (small.trans (Z.add_left u))
    have bad := small_digit large (cancel_digit large E) (by rcases hv with rfl|rfl <;> norm_num)
    omega
  · have bad := small_digit large (cancel_digit large (A.symm.trans B))
      (by rcases hv with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num)
    omega
  · have small := A.of_dvd (pow_dvd_pow (base:ℤ) (by omega : j+1 ≤ i+1))
    have Z : v*(base:ℤ)^i ≡ 0 [ZMOD (base:ℤ)^(j+1)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    have E : u+z*(base:ℤ)^j ≡ u+0*(base:ℤ)^j [ZMOD (base:ℤ)^(j+1)] := by
      simpa using B.symm.trans (small.trans (Z.add_left u))
    have bad := small_digit large (cancel_digit large E) (by rcases hz with rfl|rfl <;> norm_num)
    omega

theorem product_sign {S : Finset ℕ} {j : ℕ}
    (h : ∀ r ∈ S, (r:ℤ) ≡ -1 [ZMOD (base:ℤ)^j]) :
    (∏ r∈S, (r:ℤ)) ≡ (-1:ℤ)^S.card [ZMOD (base:ℤ)^j] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ, mul_comm _ (-1)]
    exact (h r (Finset.mem_insert_self ..)).mul (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

private theorem sign_pow (k : ℕ) : (-1:ℤ)^k=1 ∨ (-1:ℤ)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih => rcases ih with H|H <;> simp [pow_succ,H]

/-- A squarefree product of distinct primes of the form 2·base^j−1 has first digit ±2. -/
theorem pure_shape {S : Finset ℕ} (hne : S.Nonempty) (j : ℕ → ℕ)
    (spec : ∀ r∈S, 0 < j r ∧ (r:ℤ) = 2*(base:ℤ)^(j r)-1) :
    ∃ t : ℕ, 0 < t ∧ ∃ w z : ℤ, (w=1 ∨ w = -1) ∧ (z=2 ∨ z = -2) ∧
      (∏ r∈S, (r:ℤ)) ≡ w+z*(base:ℤ)^t [ZMOD (base:ℤ)^(t+1)] := by
  classical
  obtain ⟨r,hr,least⟩ := Finset.exists_min_image S j hne
  let T := S.erase r
  have tail (s : ℕ) (mem : s∈T) : j r+1 ≤ j s := by
    obtain ⟨neq,sm⟩ := Finset.mem_erase.mp mem
    have le := least s sm
    by_contra! small
    have eq : j s=j r := by omega
    have H := (spec s sm).2
    rw [eq, ← (spec r hr).2] at H
    exact neq (by exact_mod_cast H)
  have M : (∏ s∈T, (s:ℤ)) ≡ (-1:ℤ)^T.card [ZMOD (base:ℤ)^(j r+1)] := by
    apply product_sign
    intro s sm
    rw [(spec s (Finset.mem_of_mem_erase sm)).2]
    have Z : 2*(base:ℤ)^(j s) ≡ 0 [ZMOD (base:ℤ)^(j r+1)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (tail s sm)) _)
    simpa using Z.sub (Int.ModEq.refl 1)
  let v := (-1:ℤ)^T.card
  refine ⟨j r, (spec r hr).1, -v, 2*v, ?_, ?_, ?_⟩
  · rcases sign_pow T.card with H|H <;> simp [v,H]
  · rcases sign_pow T.card with H|H <;> simp [v,H]
  · rw [←Finset.mul_prod_erase S (fun r : ℕ => (r:ℤ)) hr]
    have E := M.mul_left (r:ℤ)
    change (r:ℤ)*(∏ s∈T,(s:ℤ)) ≡ -v+2*v*(base:ℤ)^(j r) [ZMOD (base:ℤ)^(j r+1)]
    convert E using 1
    change -v+2*v*(base:ℤ)^(j r)=(r:ℤ)*v
    rw [(spec r hr).2]; ring

end UnitaryLayers

namespace UnitaryLayers
open Polynomial

theorem block_product {base b m : ℕ} (hm : Odd m) :
    ∏ d ∈ m.divisors, ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs = base^(b*m)+1 := by
  have pos : 0 < m := hm.pos
  let x : ℤ := -(base:ℤ)^b
  have P := congrArg (Polynomial.eval x) (prod_cyclotomic_eq_X_pow_sub_one pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at P
  calc
    ∏ d ∈ m.divisors, ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs = ∏ d ∈ m.divisors, Int.natAbsHom ((cyclotomic d ℤ).eval x) := rfl
    _ = Int.natAbsHom (∏ d ∈ m.divisors, (cyclotomic d ℤ).eval x) := (map_prod ..).symm
    _ = base^(b*m)+1 := by
      rw [P]
      dsimp [x]
      rw [hm.neg_pow, ←pow_mul, show -(base:ℤ)^(b*m)-1 = -((base:ℤ)^(b*m)+1) by ring]
      change (-((base:ℤ)^(b*m)+1)).natAbs = base^(b*m)+1
      rw [Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (base^(b*m)+1))

theorem block_digit {base b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    ∃ t : ℕ, 0 < t ∧ ∃ u v : ℤ, (u=1 ∨ u = -1) ∧ (v=1 ∨ v = -1) ∧
      (((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs : ℤ) ≡ u+v*base^t [ZMOD (base:ℤ)^(t+1)] := by
  let layer (k : ℕ) (x : ℤ) :=
    if k=1 then -((cyclotomic k ℤ).eval x) else (cyclotomic k ℤ).eval x
  obtain ⟨h,hh,s,hs,H⟩ := first_digit layer (fun _ _ => rfl) d hd
  let x : ℤ := -(base:ℤ)^b
  have xp (k : ℕ) : x^k = (-1:ℤ)^k * (base:ℤ)^(b*k) := by
    rw [pow_mul, ←mul_pow]; simp [x]
  have dv : (base:ℤ)^(b*h+1) ∣ x^(h+1) := by
    rw [xp]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith : b*h+1 ≤ b*(h+1))) _
  have E := (H x).of_dvd dv
  rw [xp,←mul_assoc] at E
  let c : ℤ := s*(-1)^h
  have cs : c=1 ∨ c = -1 := by
    rcases hs with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ h with v|v <;> norm_num [c,v]
  refine ⟨b*h,Nat.mul_pos hb hh,?_⟩
  change layer d x ≡ 1+c*base^(b*h) [ZMOD (base:ℤ)^(b*h+1)] at E
  have abs_layer : (((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs : ℤ) = |layer d x| := by
    change (((cyclotomic d ℤ).eval x).natAbs : ℤ) = |layer d x|
    rw [Int.natCast_natAbs]
    dsimp only [layer]
    split_ifs <;> simp
  rw [abs_layer]
  by_cases sign : 0 ≤ layer d x
  · exact ⟨1,c,Or.inl rfl,cs,by rwa [abs_of_nonneg sign]⟩
  · refine ⟨-1,-c,Or.inr rfl,by rcases cs with hc|hc <;> norm_num [hc],?_⟩
    rw [abs_of_neg (lt_of_not_ge sign)]
    simpa [add_comm] using E.neg

end UnitaryLayers

namespace UnitaryLayers

/-- A squarefree cyclotomic factor always has an odd prime outside the terminal family. -/
theorem block_escape {base b d : ℕ} (large : 5 ≤ base) (hb : 0 < b) (hd : 0 < d) (hf : Squarefree (((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs)) :
    ∃ r ∈ (((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs).primeFactors, r ≠ 2 ∧ ¬ ∃ j : ℕ, r+1=2*base^j := by
  classical
  let D := ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs
  let S := D.primeFactors.erase 2
  obtain ⟨t,ht,u,v,hu,hv,A⟩ := block_digit (base:=base) hb hd
  change (D:ℤ) ≡ u+v*(base:ℤ)^t [ZMOD (base:ℤ)^(t+1)] at A
  have U : (D:ℤ) ≡ u [ZMOD (base:ℤ)] := by simpa using (to_base_modulus A).trans ((power_multiple ht v).add_left u)
  have prod : (∏ r∈D.primeFactors, (r:ℤ)) = D := by
    rw [←Nat.cast_prod]; exact_mod_cast Nat.prod_primeFactors_of_squarefree hf
  by_contra! all
  have spec0 (r : ℕ) (hr : r∈S) : ∃ j : ℕ, 0 < j ∧ (r:ℤ)=2*(base:ℤ)^j-1 := by
    obtain ⟨j,he⟩ := all r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
    have pos : 0<j := by
      by_contra! neg
      have hz : j=0 := by omega
      rw [hz,pow_zero,mul_one] at he
      have := prime.two_le
      omega
    have he' : (r:ℤ)+1=2*(base:ℤ)^j := by exact_mod_cast he
    exact ⟨j,pos,by omega⟩
  choose j hj using fun r : S => spec0 r r.property
  let index (r : ℕ) := if m : r∈S then j ⟨r,m⟩ else 0
  have spec (r : ℕ) (hr : r∈S) : 0 < index r ∧ (r:ℤ)=2*(base:ℤ)^(index r)-1 := by
    simpa [index,hr] using hj ⟨r,hr⟩
  have sign : (∏ r∈S,(r:ℤ)) ≡ (-1:ℤ)^S.card [ZMOD (base:ℤ)] := by
    have H : ∀ r∈S, (r:ℤ) ≡ -1 [ZMOD (base:ℤ)^1] := by
      intro r hr; rw [(spec r hr).2,pow_one]
      simpa using (power_multiple (spec r hr).1 2).sub (Int.ModEq.refl 1)
    simpa using product_sign H
  by_cases two : 2∈D.primeFactors
  · have P : (2:ℤ)*(∏ r∈S,(r:ℤ))=D := (Finset.mul_prod_erase D.primeFactors (fun r : ℕ => (r:ℤ)) two).trans prod
    have W := sign.mul_left 2
    rw [P] at W
    have H := Int.modEq_iff_dvd.mp (U.symm.trans W)
    have zero := small_digit large H (by rcases hu with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ S.card with H|H <;> norm_num [H])
    rcases hu with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ S.card with H|H <;> norm_num [H] at zero
  · have eS : S=D.primeFactors := Finset.erase_eq_of_notMem two
    have P : (∏ r∈S,(r:ℤ))=D := eS ▸ prod
    by_cases ne : S.Nonempty
    · obtain ⟨l,hl,w,z,hw,hz,H⟩ := pure_shape ne index spec
      rw [P] at H
      exact different_digits large ht hl hu hw hv hz A H
    · have emp : S=∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      rw [emp,Finset.prod_empty] at P
      have h1 : u=1 := by
        rcases hu with H|H
        · exact H
        · rw [←P,H] at U
          have Z := small_digit large (Int.modEq_iff_dvd.mp U) (by norm_num)
          norm_num at Z
      subst u
      rw [←P] at A
      have Z : (1:ℤ)+0*(base:ℤ)^t ≡ 1+v*(base:ℤ)^t [ZMOD (base:ℤ)^(t+1)] := by simpa using A
      have imp := small_digit large (cancel_digit large Z) (by rcases hv with rfl|rfl <;> norm_num)
      omega

end UnitaryLayers

namespace UnitaryLayers

/-- Squarefreeness separates the prime supports of different factors of the product. -/
theorem disjoint_blocks {base b m d k r : ℕ} (hm : Odd m) (sf : Squarefree (base^(b*m)+1))
    (hd : d∈m.divisors) (hk : k∈m.divisors) (hr : r.Prime)
    (D : r ∣ ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs) (K : r ∣ ((Polynomial.cyclotomic k ℤ).eval (-(base:ℤ)^b)).natAbs) : d=k := by
  classical
  by_contra ne
  have hke := Finset.mem_erase.mpr ⟨Ne.symm ne, hk⟩
  have sq := Nat.mul_dvd_mul D (K.trans (Finset.dvd_prod_of_mem (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs) hke))
  apply Nat.squarefree_iff_prime_squarefree.mp sf r hr
  rw [←block_product hm,←Finset.mul_prod_erase m.divisors (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs) hd]
  exact sq

/-- The odd part of the order is exact because an earlier divisor would repeat the prime. -/
theorem order_from_block {base b m d r : ℕ} (hm : Odd m) (sf : Squarefree (base^(b*m)+1))
    (hd : d∈m.divisors) (hr : r.Prime) (R : r ∣ ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs) :
    orderOf (-(base:ZMod r)^b) = d := by
  have dp := Nat.pos_of_mem_divisors hd
  have dm := Nat.dvd_of_mem_divisors hd
  have od := hm.of_dvd_nat dm
  have self : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,dp.ne'⟩
  have A := R.trans (Finset.dvd_prod_of_mem (fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-(base:ℤ)^b)).natAbs) self)
  rw [block_product od] at A
  let x := -(base:ZMod r)^b
  have to_eq (k : ℕ) (ok : Odd k) (div : r∣base^(b*k)+1) : x^k=1 := by
    have Z := (ZMod.natCast_eq_zero_iff _ r).mpr div
    push_cast at Z
    dsimp [x]; rw [ok.neg_pow, ←pow_mul]
    linear_combination -Z
  have D : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one (to_eq d od A)
  have op := od.of_dvd_nat D
  have Z := pow_orderOf_eq_one x
  change (-(base:ZMod r)^b)^(orderOf x)=1 at Z
  rw [op.neg_pow,←pow_mul] at Z
  have B : r ∣ base^(b*(orderOf x))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    linear_combination -Z
  rw [←block_product op] at B
  obtain ⟨c,hc,cr⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp B
  have cd := Nat.dvd_of_mem_divisors hc
  have cm : c∈m.divisors := Nat.mem_divisors.mpr ⟨cd.trans (D.trans dm),hm.pos.ne'⟩
  have same := disjoint_blocks hm sf hd cm hr R cr
  exact Nat.dvd_antisymm D (same ▸ cd)

/-- The element of order 2^s gained when an odd power first reaches minus one. -/
theorem two_part {base r s m : ℕ} (hr : r.Prime) (hr2 : r≠2)
    (R : r ∣ base^(2^s*m)+1) : 2^(s+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have Z := (ZMod.natCast_eq_zero_iff _ r).mpr R
  push_cast at Z
  let y := (base:ZMod r)^m
  have neg : y^(2^s) = -1 := by
    dsimp [y]; rw [←pow_mul,mul_comm m]; exact eq_neg_of_add_eq_zero_left Z
  have hn : (-1 : ZMod r) ≠ 1 := by
    intro H
    have eq : (2 : ZMod r) = 0 := by linear_combination -H
    have div : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp eq
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp div)
  have yz : y ≠ 0 := by rintro h; rw [h,zero_pow (by positivity)] at neg; exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have ord : orderOf y = 2^(s+1) := by
    exact orderOf_eq_prime_pow (p:=2) (n:=s) (by rw [neg]; exact hn)
      (by rw [pow_succ,pow_mul,neg]; norm_num)
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one yz

end UnitaryLayers

namespace UnitaryLayers

/-- Conversion from a cyclotomic index of the negative power to the exact order of the base. -/
theorem primitive_order {r s d : ℕ} {y : ZMod r} (hr : r.Prime) (two : r≠2) (odd : Odd d)
    (ord : orderOf (-y^(2^s))=d) : orderOf y=2^(s+1)*d := by
  have root := pow_orderOf_eq_one (-y^(2^s))
  rw [ord,odd.neg_pow,←pow_mul] at root
  have neg : y^(2^s*d) = -1 := by linear_combination -root
  have ne : (-1:ZMod r)≠1 := by
    intro h
    have zero : (2:ZMod r)=0 := by linear_combination -h
    exact two ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp zero))
  have powneg : (y^d)^(2^s) = -1 := by simpa [←pow_mul,Nat.mul_comm] using neg
  have dy : orderOf (y^d)=2^(s+1) := orderOf_eq_prime_pow (p:=2) (n:=s)
    (by rw [powneg]; exact ne) (by rw [pow_succ,pow_mul,powneg]; norm_num)
  have first : 2^(s+1)∣orderOf y := by rw [←dy]; exact orderOf_pow_dvd _
  have H : (-y^(2^s))^(2*orderOf y)=1 := by
    rw [(even_two.mul_right (orderOf y)).neg_pow,←pow_mul,
      show 2^s*(2*orderOf y)=orderOf y*(2^s*2) by ring,pow_mul,pow_orderOf_eq_one,one_pow]
  have oddpart := orderOf_dvd_of_pow_eq_one H
  rw [ord] at oddpart
  have c := Nat.coprime_two_left.mpr odd
  have whole : y^(2^(s+1)*d)=1 := by
    rw [show 2^(s+1)*d=(2^s*d)*2 by ring,pow_mul,neg]; norm_num
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one whole)
    ((c.pow_left _).mul_dvd_of_dvd_of_dvd first (c.symm.dvd_of_dvd_mul_left oddpart))

end UnitaryLayers

namespace UnitaryLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow facts)

/-- For these source primes the successor has exactly one factor of two. -/
theorem ordinary {z e r : ℕ} (even : Even e) (hr : r.Prime) (two : r≠2)
    (R : r∣z^e+1) (no : ¬ ∃ j : ℕ, r+1=2*z^j) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠z ∧ q∣r+1 := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨k,he⟩ := even
  have Z := (ZMod.natCast_eq_zero_iff _ r).mpr R
  push_cast at Z
  have H : ((z:ZMod r)^k)^2 = -1 := by
    rw [←pow_mul,show k*2=e by omega]; exact eq_neg_of_add_eq_zero_left Z
  have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one H
  have odd := Nat.odd_iff.mp (hr.odd_of_ne_two two)
  have rk := hr.two_le
  let w := (r+1)/2
  have dw : 2*w=r+1 := by dsimp [w]; omega
  have wo : w%2=1 := by dsimp [w]; omega
  by_contra! all
  have unique {q : ℕ} (hq : q.Prime) (hd : q∣w) : q=z := by
    by_contra nq
    have q2 : q≠2 := by rintro rfl; omega
    exact all q hq q2 nq (dw ▸ dvd_mul_of_dvd_right hd 2)
  have E := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : w≠0) unique
  exact no ⟨_,dw.symm.trans (congrArg (2*·) E)⟩


theorem source_squarefree {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (large : 5 ≤ z)
    (pos : 0 < e) (even : Even e) (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P, (p+1)) = 2^(a+1)*z^e*∏ p∈P,p) :
    Squarefree (z^e+1) := by
  obtain ⟨k,hk⟩ := even
  have ek : e=2*k := by omega
  obtain ⟨u,hu⟩ := hz.odd_of_ne_two (by omega)
  have modsq : z^2 ≡ 1 [MOD 4] := by
    change z^2%4=1%4
    rw [hu,show (2*u+1)^2=1+4*(u^2+u) by ring]
    omega
  have mod4 : z^e % 4=1 := by
    rw [ek,pow_mul]; simpa only [Nat.ModEq,one_pow,Nat.reduceMod] using modsq.pow k
  have nz : ¬z∣z^e+1 := fun h => hz.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z pos.ne')).mp h)
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r hr hh
  by_cases h2 : r=2
  · subst r; omega
  have dr := (dvd_mul_right r r).trans hh
  have nbase : r∉({z}:Finset ℕ) := by
    simpa only [Finset.mem_singleton] using (fun eq : r=z => nz (eq ▸ dr))
  apply S_sq pr (prime_dvd_prime_pow hz) E hr h2 nbase
  exact ((show r*r∣1+z^e by rwa [add_comm]).mul_left (2^a+1)).mul_right _

end UnitaryLayers

namespace UnitaryLayers

/-- Every divisor of the odd part of e supplies a primitive prime and a separate successor. -/
theorem matching {z a e s m : ℕ} {P : Finset ℕ} (hz : z.Prime) (large : 5 ≤ z) (pos : 0 < e) (he : e=2^s*m)
    (hs : 0 < s) (hm : Odd m)
    (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P, (p+1)) = 2^(a+1)*z^e*∏ p∈P,p)
    (out : z∉P) :
    ∃ f g : ℕ → ℕ,
      Set.InjOn f (↑m.divisors : Set ℕ) ∧ Set.InjOn g (↑m.divisors : Set ℕ) ∧
      Disjoint (m.divisors.image f) (m.divisors.image g) ∧
      ∀ d∈m.divisors, f d∈P ∧ g d∈P ∧ f d∣z^e+1 ∧
        orderOf (z:ZMod (f d))=2^(s+1)*d ∧ (2^(s+1)*d) ∣ f d-1 ∧
        g d ∣ f d+1 ∧ ¬g d∣2^a+1 ∧ ¬g d∣z^e+1 := by
  classical
  have even : Even e := by
    rw [he]; exact (even_two.pow_of_ne_zero hs.ne').mul_right _
  have sf := source_squarefree hz large pos even pr E
  obtain ⟨child,_,uniq,bin,_,_,core,off⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pr
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow hz) E
  have nz : ¬z∣z^e+1 := fun h => hz.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z pos.ne')).mp h)
  have sq : Squarefree (z^(2^s*m)+1) := he ▸ sf
  have whole (d : ℕ) (hd : d∈m.divisors) : ((Polynomial.cyclotomic d ℤ).eval (-(z:ℤ)^(2^s))).natAbs ∣ z^(2^s*m)+1 := by
    rw [←block_product hm]; exact Finset.dvd_prod_of_mem _ hd
  have escape (d : ℕ) (hd : d∈m.divisors) := block_escape large (by positivity : 0 < 2^s)
    (Nat.pos_of_mem_divisors hd) (sq.squarefree_of_dvd (whole d hd))
  let f (d : ℕ) := if hd : d∈m.divisors then Classical.choose (escape d hd) else 0
  have F (d : ℕ) (hd : d∈m.divisors) : f d ∈ (((Polynomial.cyclotomic d ℤ).eval (-(z:ℤ)^(2^s))).natAbs).primeFactors ∧ f d≠2 ∧
      ¬∃ j : ℕ, f d+1=2*z^j := by
    simpa only [f,dif_pos hd] using Classical.choose_spec (escape d hd)
  have fd (d : ℕ) (hd : d∈m.divisors) : f d ∣ z^e+1 := by
    rw [he]; exact (Nat.dvd_of_mem_primeFactors (F d hd).1).trans (whole d hd)
  have fp (d : ℕ) (hd : d∈m.divisors) := Nat.prime_of_mem_primeFactors (F d hd).1
  have notbase (d : ℕ) (hd : d∈m.divisors) : f d≠z := fun h => nz (h ▸ fd d hd)
  have fin (d : ℕ) (hd : d∈m.divisors) : f d∈P :=
    core (f d) (fp d hd) (F d hd).2.1 (by simpa using notbase d hd) (by simpa [add_comm] using fd d hd)
  have inj : Set.InjOn f (↑m.divisors : Set ℕ) := by
    intro i hi j hj eq
    have hr := Nat.dvd_of_mem_primeFactors (F j hj).1
    rw [←eq] at hr
    exact disjoint_blocks hm sq hi hj (fp i hi) (Nat.dvd_of_mem_primeFactors (F i hi).1) hr
  have chooseG (d : ℕ) (hd : d∈m.divisors) :
      ∃ q∈P, q∣f d+1 ∧ ¬q∣2^a+1 ∧ ¬q∣z^e+1 := by
    obtain ⟨q,qp,q2,qz,dq⟩ := ordinary even (fp d hd) (F d hd).2.1 (fd d hd) (F d hd).2.2
    have outside : q∉({z}:Finset ℕ) := by simpa using qz
    exact ⟨q,child q qp q2 outside _ (fin d hd) dq,dq,
      fun h => bin q qp q2 outside h _ (fin d hd) dq,
      fun h => off q qp q2 outside (by rwa [add_comm]) _ (fin d hd) dq⟩
  let g (d : ℕ) := if hd : d∈m.divisors then Classical.choose (chooseG d hd) else 0
  have G (d : ℕ) (hd : d∈m.divisors) : g d∈P ∧ g d∣f d+1 ∧
      ¬g d∣2^a+1 ∧ ¬g d∣z^e+1 := by
    simpa only [g,dif_pos hd] using Classical.choose_spec (chooseG d hd)
  have ginj : Set.InjOn g (↑m.divisors : Set ℕ) := by
    intro i hi j hj eq
    have w := (G j hj).2.1
    rw [←eq] at w
    have gz : g i ≠ z := fun h => out (h ▸ (G i hi).1)
    exact inj hi hj (uniq _ (pr _ (G i hi).1).1 (pr _ (G i hi).1).2 (by simpa using gz)
      _ (fin i hi) _ (fin j hj) (G i hi).2.1 w)
  have dis : Disjoint (m.divisors.image f) (m.divisors.image g) := by
    apply Finset.disjoint_left.mpr
    intro r hf hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hg
    exact (G j hj).2.2.2 (h ▸ fd i hi)
  refine ⟨f,g,inj,ginj,dis,?_⟩
  intro d hd
  have ord := order_from_block hm sq hd (fp d hd) (Nat.dvd_of_mem_primeFactors (F d hd).1)
  let : Fact (f d).Prime := ⟨fp d hd⟩
  have nonzero : (z:ZMod (f d))≠0 := by
    intro zero
    have H := (ZMod.natCast_eq_zero_iff z (f d)).mp zero
    exact notbase d hd ((Nat.prime_dvd_prime_iff_eq (fp d hd) hz).mp H)
  have hdvd : d∣f d-1 := by
    have T := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr (pow_ne_zero (2^s) nonzero))
    rwa [ord] at T
  have dodd := hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  have c := (Nat.coprime_two_left.mpr dodd).pow_left (s+1)
  exact ⟨fin d hd,(G d hd).1,fd d hd,primitive_order (fp d hd) (F d hd).2.1 dodd ord,
    c.mul_dvd_of_dvd_of_dvd (two_part (fp d hd) (F d hd).2.1 (he ▸ fd d hd)) hdvd,
    (G d hd).2⟩

end UnitaryLayers

namespace UnitaryLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem simple_budget {a e z : ℕ} {P : Finset ℕ} (odd : Odd z)
    (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P, (p+1)) = 2^(a+1)*z^e*∏ p∈P,p) : P.card ≤ a := by
  have oddP (p : ℕ) (hp : p∈P) := (pr p hp).1.odd_of_ne_two (pr p hp).2
  have prod : 2^P.card ∣ ∏ p∈P,(p+1) := by
    rw [←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by have := Nat.odd_iff.mp (oddP p hp); omega)
  have ze : Odd (z^e) := odd.pow
  have core : 2∣1+z^e := by have := Nat.odd_iff.mp ze; omega
  have both := Nat.mul_dvd_mul core prod
  rw [mul_comm 2,←pow_succ] at both
  have lhs := dvd_mul_of_dvd_right both (2^a+1)
  rw [←mul_assoc,E,mul_assoc] at lhs
  have C := (((Nat.coprime_two_left.mpr odd).pow_right e).mul_right
    (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (oddP p hp)))).pow_left (P.card+1)
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (C.dvd_of_dvd_mul_right lhs)
  omega

/-- A uniform matching theorem for every sole repeated odd prime at least five and every even exponent. -/
theorem unitary_pairs {n z s m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (large : 5 ≤ z)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (he : n.factorization z=2^s*m) (hs : 0<s) (hm : Odd m) :
    let a := padicValNat 2 n
    let e := n.factorization z
    let P := (n.primeFactors.erase 2).filter (fun p => p∉({z}:Finset ℕ))
    2*m.divisors.card ≤ P.card ∧ P.card ≤ a ∧
    ∃ f g : ℕ → ℕ, Set.InjOn f (↑m.divisors : Set ℕ) ∧ Set.InjOn g (↑m.divisors : Set ℕ) ∧
      Disjoint (m.divisors.image f) (m.divisors.image g) ∧
      ∀ d∈m.divisors, f d∈P ∧ g d∈P ∧ f d∣z^e+1 ∧
        orderOf (z:ZMod (f d))=2^(s+1)*d ∧ (2^(s+1)*d) ∣ f d-1 ∧
        g d∣f d+1 ∧ ¬g d∣2^a+1 ∧ ¬g d∣z^e+1 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({z}:Finset ℕ))
  have out : z∉P := by simp [P]
  have hp := ((single z).mpr rfl).1
  obtain ⟨hz,thin⟩ := simple_of_unique_repeated hn.2.ne' single
  obtain ⟨pr,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hp,hz,hn.2.ne'⟩) (by omega : z≠2) thin
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨f,g,inj,jng,dis,pairs⟩ := matching hp large (hp.factorization_pos_of_dvd hn.2.ne' hz)
    he hs hm pr E out
  have sub : m.divisors.image f ∪ m.divisors.image g ⊆ P := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h; exact (pairs d hd).1
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h; exact (pairs d hd).2.1
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,Finset.card_image_of_injOn jng] at count
  exact ⟨by simpa only [two_mul] using count,simple_budget (hp.odd_of_ne_two (by omega)) pr E,
    f,g,inj,jng,dis,pairs⟩

end UnitaryLayers

namespace NineteenLayers

theorem budget {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P, p.Prime ∧ p≠2) (three : 3∈P)
    (E : (2^a+1)*(1+19^e)*(∏ p∈P, (p+1)) = 2^(a+1)*19^e*∏ p∈P,p) :
    P.card+1 ≤ a := by
  classical
  have oddP (p : ℕ) (hp : p∈P) := (pr p hp).1.odd_of_ne_two (pr p hp).2
  have tail : 2^(P.erase 3).card ∣ ∏ p∈P.erase 3,(p+1) := by
    rw [←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
      have odd := (Nat.odd_iff.mp (oddP p (Finset.mem_of_mem_erase hp)))
      omega)
  have source : 2 ∣ 1+19^e := by
    have h := Nat.odd_iff.mp (show Odd (19^e : ℕ) from (by decide : Odd (19:ℕ)).pow)
    omega
  have both := Nat.mul_dvd_mul source (Nat.mul_dvd_mul (by decide : 4 ∣ 3+1) tail)
  rw [Finset.mul_prod_erase P (fun p : ℕ => p+1) three] at both
  have hcard := Finset.card_erase_add_one three
  have pw : 2*(4*2^(P.erase 3).card) = 2^(P.card+2) := by
    rw [←hcard]; ring
  rw [pw] at both
  have left := dvd_mul_of_dvd_right both (2^a+1)
  rw [←mul_assoc,E,mul_assoc] at left
  have C : Nat.Coprime (2^(P.card+2)) (19^e * ∏p∈P,p) :=
    (((by decide : Nat.Coprime 2 19).pow_right e).mul_right
      (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (oddP p hp)))).pow_left _
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (C.dvd_of_dvd_mul_right left)
  omega

theorem count_pairs {P S : Finset ℕ} {f g : ℕ → ℕ}
    (F : Set.InjOn f (↑S : Set ℕ)) (G : Set.InjOn g (↑S : Set ℕ))
    (D : Disjoint (S.image f) (S.image g)) (three : 3∈P) (five : 5∈P)
    (hf : ∀ d∈S, f d∈P ∧ f d≠3 ∧ f d≠5)
    (hg : ∀ d∈S, g d∈P ∧ g d≠3 ∧ g d≠5) : 2*S.card+2 ≤ P.card := by
  classical
  let T := (S.image f) ∪ (S.image g)
  have support (p : ℕ) (hp : p∈T) : p∈P ∧ p≠3 ∧ p≠5 := by
    rcases Finset.mem_union.mp hp with X|X
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp X; exact hf d hd
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp X; exact hg d hd
  have cT : T.card=S.card+S.card := by
    simp only [T,Finset.card_union_of_disjoint D, Finset.card_image_of_injOn F,
      Finset.card_image_of_injOn G]
  have a : 3 ∉ T := fun h => (support _ h).2.1 rfl
  have b : 5 ∉ insert 3 T := by
    simp only [Finset.mem_insert, Nat.reduceEqDiff, false_or]; exact fun h => (support _ h).2.2 rfl
  have sub : insert 5 (insert 3 T) ⊆ P := by
    intro q h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact five
    rcases Finset.mem_insert.mp h with rfl|h
    · exact three
    exact (support q h).1
  have H := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem b,Finset.card_insert_of_notMem a,cT] at H
  omega

end NineteenLayers

namespace NineteenLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow facts)

/-- The whole nineteen source has an odd prime of order divisible by nine modulo nineteen. -/
theorem character {e : ℕ} (pos : 0 < e) (sf : Squarefree (19^e+1)) :
    ∃ r : ℕ, r ∈ (19^e+1).primeFactors ∧ r≠2 ∧ (r:ZMod 19)^6≠1 := by
  classical
  let D := 19^e+1
  let S := D.primeFactors.erase 2
  have two : 2∈D.primeFactors := by
    have ho : Odd (19^e:ℕ) := (by decide : Odd (19:ℕ)).pow
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by have := Nat.odd_iff.mp ho; dsimp [D]; omega,by dsimp [D]; positivity⟩
  have prod : 2*(∏ r∈S,r)=D :=
    (Finset.mul_prod_erase D.primeFactors id two).trans (Nat.prod_primeFactors_of_squarefree sf)
  have C : (2:ZMod 19)*(∏ r∈S,(r:ZMod 19))=1 := by
    change 2*(∏ r∈S,r)=19^e+1 at prod
    have Z := congrArg (fun n : ℕ => (n:ZMod 19)) prod
    push_cast at Z
    simpa only [show (19:ZMod 19)=0 by decide,zero_pow pos.ne',zero_add] using Z
  by_contra! all
  have eq : (∏ r∈S,(r:ZMod 19))^6=1 := by
    rw [←Finset.prod_pow]
    exact Finset.prod_eq_one (fun r hr => all r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr))
  have A := congrArg (fun v : ZMod 19 => v^6) C
  simp only [mul_pow,eq,mul_one,one_pow] at A
  exact (by decide : (2:ZMod 19)^6≠1) A

theorem full_successor {a e s m : ℕ} {P : Finset ℕ} (pos : 0 < e) (he : e=2^s*m)
    (hs : 0 < s) (sf : Squarefree (19^e+1)) (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏ p∈P, (p+1)) = 2^(a+1)*19^e*∏ p∈P,p) :
    ∃ r : ℕ, r∈P ∧ r∣19^e+1 ∧ (r:ZMod 19)^6≠1 ∧ 2^(s+1)∣r-1 ∧
      2^s+1 ≤ (r+1)/2 ∧ (r+1)/2 ∣
        ∏ q∈P.filter (fun q => ¬q∣2^a+1 ∧ ¬q∣19^e+1), q := by
  classical
  obtain ⟨r,hr,r2,chi⟩ := character pos sf
  have rp := Nat.prime_of_mem_primeFactors hr
  have d := Nat.dvd_of_mem_primeFactors hr
  have h19 : Nat.Prime 19 := by decide
  have K := prime_dvd_prime_pow (e:=e) h19
  obtain ⟨child,_,_,bin,_,sq,core,off⟩ := facts pr K E
  have r19 : r≠19 := by
    rintro rfl
    exact h19.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 19 pos.ne')).mp d)
  have ri := core r rp r2 (by simpa using r19) (by rwa [add_comm])
  have dy := UnitaryLayers.two_part rp r2 (he ▸ d)
  have four := (pow_dvd_pow (2:ℕ) (by omega : 2 ≤ s+1)).trans dy
  change 4∣r-1 at four
  have rsize := rp.two_le
  let w := (r+1)/2
  have wo : w%2=1 := by dsimp [w]; omega
  have dw : 2*w=r+1 := by dsimp [w]; omega
  have rz : ¬19∣r+1 := by
    intro h
    have Z := (ZMod.natCast_eq_zero_iff _ 19).mpr h
    push_cast at Z
    have neg : (r:ZMod 19) = -1 := eq_neg_of_add_eq_zero_left Z
    apply chi
    rw [neg]; norm_num
  have outside (q : ℕ) (hq : q.Prime) (dq : q∣w) : q≠2 ∧ q∉({19}:Finset ℕ) ∧ q∣r+1 := by
    have d1 : q∣r+1 := dw ▸ dvd_mul_of_dvd_right dq 2
    exact ⟨fun h => by subst q; omega,by simpa using (fun h : q=19 => rz (h ▸ d1)),d1⟩
  have simple : Squarefree w := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q prime multiple
    obtain ⟨two,n19,_⟩ := outside q prime ((dvd_mul_right q q).trans multiple)
    exact sq q prime two n19 r ri (dw ▸ dvd_mul_of_dvd_right multiple 2)
  have inc : w.primeFactors ⊆ P.filter (fun q => ¬q∣2^a+1 ∧ ¬q∣19^e+1) := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    obtain ⟨two,n19,dr⟩ := outside q qp (Nat.dvd_of_mem_primeFactors hq)
    exact Finset.mem_filter.mpr ⟨child q qp two n19 r ri dr, fun ht => bin q qp two n19 ht r ri dr,
      fun ht => off q qp two n19 (by rwa [add_comm]) r ri dr⟩
  have bound := Nat.le_of_dvd (by omega : 0 < r-1) dy
  rw [pow_succ] at bound
  refine ⟨r,ri,d,chi,dy,by change 2^s+1 ≤ w; omega,?_⟩
  change w ∣ ∏ q ∈ P.filter (fun q => ¬q∣2^a+1 ∧ ¬q∣19^e+1), q
  rw [← Nat.prod_primeFactors_of_squarefree simple]
  exact Finset.prod_dvd_prod_of_subset _ _ _ inc

end NineteenLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The pure power-of-two exponent, with the entire odd successor cofactor forced outside the two sources. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n s : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) →
    n.factorization 19 = 2^s → 5 ≤ s →
    let a := padicValNat 2 n
    let e := n.factorization 19
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({19} : Finset ℕ))
    a%20≠10 → a%28≠14 → a%4=2 →
    (∃ r : ℕ, r∈P ∧ r∣19^e+1 ∧ (r:ZMod 19)^6≠1 ∧ 2^(s+1)∣r-1 ∧
      2^s+1 ≤ (r+1)/2 ∧ (r+1)/2 ∣ ∏ q∈P.filter (fun q => ¬q∣2^a+1 ∧ ¬q∣19^e+1), q) →
    a ≤ A

/-- The exponent with nontrivial odd part, with disjoint primitive primes and their ordinary successors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) →
    n.factorization 19 = 2^s*m → 5 ≤ s → Odd m → 1 < m →
    let a := padicValNat 2 n
    let e := n.factorization 19
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({19} : Finset ℕ))
    a%20≠10 → a%28≠14 → a%4=2 →
    2*m.divisors.card+2 ≤ P.card → 2*m.divisors.card+4 ≤ a →
    (∃ f g : ℕ → ℕ, Set.InjOn f (↑m.divisors : Set ℕ) ∧ Set.InjOn g (↑m.divisors : Set ℕ) ∧
      Disjoint (m.divisors.image f) (m.divisors.image g) ∧
      ∀ d∈m.divisors, f d∈P ∧ g d∈P ∧ f d∣19^e+1 ∧
        orderOf (19:ZMod (f d))=2^(s+1)*d ∧ (2^(s+1)*d) ∣ f d-1 ∧
        g d∣f d+1 ∧ ¬g d∣2^a+1 ∧ ¬g d∣19^e+1) →
    a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4.H1 := by
  classical
  rintro ⟨A,pure⟩ ⟨B,mixed⟩
  refine ⟨max A B,?_⟩
  intro n hn unique h32 h20 h28 h4 support
  obtain ⟨hn19,thin⟩ := simple_of_unique_repeated hn.2.ne' unique
  have hp : Nat.Prime 19 := by decide
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hn19
  obtain ⟨pr,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hp,hn19,hn.2.ne'⟩) (by decide) thin
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({19} : Finset ℕ))
  obtain ⟨three,five,no5,only3⟩ := support
  obtain ⟨s,m,odd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have div : 2^5 ∣ 2^s*m := by rw [←he]; exact Nat.dvd_of_mod_eq_zero h32
  have s5 : 5 ≤ s := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
    (((Nat.coprime_two_left.mpr hm).pow_left 5).dvd_of_dvd_mul_right div)
  by_cases h1 : m=1
  · subst m
    have ep : n.factorization 19=2^s := by simpa using he
    have ev : Even (n.factorization 19) := ep ▸ even_two.pow_of_ne_zero (by omega)
    have sf := UnitaryLayers.source_squarefree hp (by decide) pos ev pr E
    exact (pure n s hn unique ep s5 h20 h28 h4
      (NineteenLayers.full_successor pos he (by omega) sf pr E)).trans (le_max_left _ _)
  · obtain ⟨_,_,f,g,fi,gi,dis,pairs⟩ := UnitaryLayers.unitary_pairs hn (by decide : 5 ≤ 19) unique he
      (by omega) hm
    have ev : Even (n.factorization 19) := he ▸ (even_two.pow_of_ne_zero (by omega : s≠0)).mul_right m
    obtain ⟨k,hk⟩ := ev
    have mod5 : 19^(n.factorization 19)%5=1 := by
      rw [show n.factorization 19=2*k by omega,pow_mul]
      simpa only [Nat.ModEq,one_pow,Nat.reduceMod] using (show 19^2 ≡ 1 [MOD 5] by decide).pow k
    have mod3 : 19^(n.factorization 19)%3=1 := by
      simpa only [Nat.ModEq,one_pow,Nat.reduceMod] using (show 19 ≡ 1 [MOD 3] by decide).pow (n.factorization 19)
    have separated (d : ℕ) (hd : d∈m.divisors) : f d∈P ∧ f d≠3 ∧ f d≠5 := by
      obtain ⟨r,_,dv,_⟩ := pairs d hd
      exact ⟨r, fun h => by rw [h] at dv; omega, fun h => by rw [h] at dv; omega⟩
    have other (d : ℕ) (hd : d∈m.divisors) : g d∈P ∧ g d≠3 ∧ g d≠5 := by
      obtain ⟨r,q,_,_,_,dr,_⟩ := pairs d hd
      refine ⟨q,?_,?_⟩
      · intro h; rw [h] at dr; exact (separated d hd).2.2 (only3 _ r dr)
      · intro h; rw [h] at dr; exact no5 _ r dr
    have count := NineteenLayers.count_pairs fi gi dis three five separated other
    have cap := NineteenLayers.budget pr three E
    have bound : 2*m.divisors.card+4 ≤ padicValNat 2 n := by
      change 2*m.divisors.card+2 ≤ P.card at count
      change P.card+1 ≤ padicValNat 2 n at cap
      omega
    exact (mixed n s m hn unique he s5 hm (by have := hm.pos; omega) h20 h28 h4 count bound
      ⟨f,g,fi,gi,dis,pairs⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1
