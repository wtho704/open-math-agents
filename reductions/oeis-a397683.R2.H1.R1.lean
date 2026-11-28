import OMAReductions.R_oeis_a397683_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Two elementary constructions for the prime-field hypothesis of A397683

A square root of five gives a consecutive inverse pair. Reflecting both
residues if necessary makes their common order even. If the prime is five
modulo eight, the two midpoints are both quadratic nonresidues. At a safe
prime greater than seven, minus four and minus three are both primitive.
These constructions leave nonsafe primes in six residue classes modulo forty.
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
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p → p % 5 = 2 → p % 8 ≠ 5 → ¬(p/2).Prime →
  ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧
    orderOf a = orderOf (a+1) ∧ Even (orderOf a)

/-- Remaining primes congruent to three modulo five. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 < p → p % 5 = 3 → p % 8 ≠ 5 → ¬(p/2).Prime →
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
  have h0 : p % 5 ≠ 0 := by
    intro h
    have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h : 5 ∣ p)
    omega
  rcases (by omega : p % 5 = 2 ∨ p % 5 = 3) with h | h
  · exact h1 p hp hp7 h h8 hsafe
  · exact h2 p hp hp7 h h8 hsafe

end OMA.R_oeis_a397683_R2_H1_R1
