import OMAStatements.S_oeis_a397683
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Basic

/-!
# Local witnesses for consecutive units of equal order

An even common order on one prime-power factor is enough. On every coprime
odd cofactor choose the two midpoints, which are negatives of each other.
Their even powers agree. If both 3 and 7 divide the modulus, the midpoints
themselves have even order, detected separately modulo 7 and 3.

For primes p > 7 the first local hypothesis follows from Cohen’s theorem
on consecutive primitive elements, recalled in the introduction to
Cohen, Oliveira e Silva and Trudgian, arXiv:1410.6210.
-/

namespace OMA.R_oeis_a397683_R2

open OMA.S_oeis_a397683

lemma midpoint {m : ℕ} (hm : Odd m) :
    ∃ u : ZMod m, IsUnit u ∧ 2*u = 1 := by
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime 2 m).mpr hm.coprime_two_left
  refine ⟨↑v⁻¹, v⁻¹.isUnit, ?_⟩
  norm_num at hv
  rw [← hv]
  exact v.mul_inv

lemma order_of_even_pair {R : Type*} [Ring R] (u : R)
    (hu : Even (orderOf u)) (hv : Even (orderOf (-u))) : orderOf (-u) = orderOf u := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [hu.neg_pow, pow_orderOf_eq_one]
  · apply orderOf_dvd_of_pow_eq_one
    rw [← hv.neg_pow u, pow_orderOf_eq_one]

lemma mixed_midpoints {m : ℕ} (hm : Odd m) (h3 : 3 ∣ m) (h7 : 7 ∣ m) :
    ∃ x : ZMod m, IsUnit x ∧ IsUnit (x+1) ∧
      orderOf x = orderOf (x+1) ∧ Even (orderOf x) := by
  obtain ⟨u, hu, h⟩ := midpoint hm
  have ha : -u+1 = u := by linear_combination -h
  let f := ZMod.castHom h3 (ZMod 3)
  let g := ZMod.castHom h7 (ZMod 7)
  have f2 : 2*f u = 1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg f h
  have g2 : 2*g u = 1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg g h
  have fv : f u = 2 := by
    calc
      f u = (2:ZMod 3)*(2*f u) := by
        rw [← mul_assoc, show (2:ZMod 3)*2=1 by decide, one_mul]
      _ = 2 := by rw [f2, mul_one]
  have gv : g (-u) = 3 := by
    rw [map_neg]
    have gu : g u = 4 := by
      calc
        g u = (4:ZMod 7)*(2*g u) := by
          rw [← mul_assoc, show (4:ZMod 7)*2=1 by decide, one_mul]
        _ = 4 := by rw [g2, mul_one]
    rw [gu]
    decide
  have evu : Even (orderOf u) := by
    apply even_iff_two_dvd.mpr
    have t := orderOf_map_dvd f.toMonoidHom u
    change orderOf (f u) ∣ _ at t
    rw [fv, show orderOf (2:ZMod 3)=2 from orderOf_eq_prime (by decide) (by decide)] at t
    exact t
  have evn : Even (orderOf (-u)) := by
    apply even_iff_two_dvd.mpr
    have t := orderOf_map_dvd g.toMonoidHom (-u)
    change orderOf (g (-u)) ∣ _ at t
    rw [gv] at t
    have t2 := orderOf_pow_dvd (x := (3 : ZMod 7)) 3
    rw [show (3:ZMod 7)^3=6 by decide,
      show orderOf (6:ZMod 7)=2 from orderOf_eq_prime (by decide) (by decide)] at t2
    exact t2.trans t
  refine ⟨-u,hu.neg,?_,?_,evn⟩
  · rwa [ha]
  · rw [ha]; exact order_of_even_pair u evu evn

lemma crt_extend {q r : ℕ} (hqr : q.Coprime r) (hr : Odd r)
    {a : ZMod q} (ha : IsUnit a) (hb : IsUnit (a+1))
    (ho : orderOf a = orderOf (a+1)) (hev : Even (orderOf a)) :
    ∃ x : ZMod (q*r), IsUnit x ∧ IsUnit (x+1) ∧ orderOf x = orderOf (x+1) := by
  obtain ⟨u, hu, h⟩ := midpoint hr
  have hmid : -u+1 = u := by linear_combination -h
  let e := ZMod.chineseRemainder hqr
  let x := e.symm (a,-u)
  have hx : e x = (a,-u) := e.apply_symm_apply _
  have hy : e (x+1) = (a+1,u) := by rw [map_add, hx, map_one]; exact Prod.ext rfl hmid
  have oe (a' : ZMod (q*r)) : orderOf (e a') = orderOf a' :=
    orderOf_injective e.toMonoidHom e.injective a'
  have u1 : IsUnit (a,-u) := Prod.isUnit_iff.mpr ⟨ha,hu.neg⟩
  have u2 : IsUnit (a+1,u) := Prod.isUnit_iff.mpr ⟨hb,hu⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · apply (isUnit_map_iff e x).mp
    rwa [hx]
  · apply (isUnit_map_iff e (x+1)).mp
    rwa [hy]
  rw [← oe x, ← oe (x+1), hx, hy, Prod.orderOf_mk, Prod.orderOf_mk, ← ho]
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd (Nat.dvd_lcm_left ..)
    apply orderOf_dvd_of_pow_eq_one
    have he := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans
      (Nat.dvd_lcm_left (orderOf a) (orderOf u)))
    rw [he.neg_pow, ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_lcm_right ..
  · apply Nat.lcm_dvd (Nat.dvd_lcm_left ..)
    apply orderOf_dvd_of_pow_eq_one
    have he := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans
      (Nat.dvd_lcm_left (orderOf a) (orderOf (-u))))
    rw [← he.neg_pow u, ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_lcm_right ..

lemma counted_pair {m : ℕ} (hm : 1 < m) {x : ZMod m} (hx : IsUnit x)
    (hy : IsUnit (x+1)) (heq : orderOf x = orderOf (x+1)) : 0 < f m := by
  have : NeZero m := ⟨by omega⟩
  have hc : Nat.Coprime x.val m := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hx)
  have hd : Nat.Coprime (x.val+1) m :=
    (ZMod.isUnit_iff_coprime ..).mp (by simpa using hy)
  have hpos : 0 < x.val := by
    by_contra! h
    have hz : x.val = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hc
    omega
  rw [f, if_neg (by omega)]
  exact Finset.card_pos.mpr ⟨x.val, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hpos,x.val_lt⟩, hc, hd, by simpa using heq⟩⟩

/-- A power equal to one modulo p acquires at most k extra factors of p
in its exponent on passing to modulus p^(k+1). -/
lemma lift_exponent {p t x : ℕ} (k : ℕ) (h : (x : ZMod p)^t = 1) :
    (x : ZMod (p^(k+1)))^(t*p^k) = 1 := by
  have hd : (p : ℤ) ∣ (x : ℤ)^t-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [h, sub_self]
  have hh := dvd_sub_pow_of_dvd_sub hd k
  rw [one_pow] at hh
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((x : ℤ)^t)^(p^k)-1) (p^(k+1))).mpr (by exact_mod_cast hh)
  push_cast at he
  rw [pow_mul]
  exact sub_eq_zero.mp he

lemma descends_aux {p k x y : ℕ}
    (hc : (orderOf (x : ZMod p)).Coprime p)
    (he : orderOf (x : ZMod (p^(k+1))) = orderOf (y : ZMod (p^(k+1)))) :
    orderOf (x : ZMod p) ∣ orderOf (y : ZMod p) := by
  let g := ZMod.castHom (dvd_pow_self p (by omega : k+1 ≠ 0)) (ZMod p)
  have h := orderOf_map_dvd g.toMonoidHom (x : ZMod (p^(k+1)))
  change orderOf (g (x : ZMod (p^(k+1)))) ∣ _ at h
  rw [map_natCast, he] at h
  have hy := orderOf_dvd_of_pow_eq_one (lift_exponent k (pow_orderOf_eq_one (y : ZMod p)))
  exact (hc.pow_right k).dvd_of_dvd_mul_right (h.trans hy)

lemma order_coprime {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) :
    (orderOf x).Coprime p := by
  have : Fact p.Prime := ⟨hp⟩
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
    (hd.trans (ZMod.orderOf_dvd_card_sub_one hx))
  exact (Nat.not_le_of_lt (Nat.sub_lt hp.pos (by decide : 0 < 1))) h

/-- Equal orders modulo a prime power imply equal orders modulo its prime. -/
lemma orders_descend {p k x y : ℕ} (hp : p.Prime) (hx : (x : ZMod p) ≠ 0)
    (hy : (y : ZMod p) ≠ 0)
    (he : orderOf (x : ZMod (p^(k+1))) = orderOf (y : ZMod (p^(k+1)))) :
    orderOf (x : ZMod p) = orderOf (y : ZMod p) :=
  Nat.dvd_antisymm (descends_aux (order_coprime hp hx) he)
    (descends_aux (order_coprime hp hy) he.symm)

lemma small_prime_test (p : ℕ) (h : p=3 ∨ p=7) :
    ¬∃ a : ZMod p, a ≠ 0 ∧ a+1 ≠ 0 ∧
        ∀ t : Fin 4, (a^t.val = 1 ↔ (a+1)^t.val = 1) := by
  rcases h with rfl|rfl <;> decide

/-- Modulo 3 or 7, powers with exponent at most three distinguish every pair
of consecutive nonzero residues. The distinction persists at every power. -/
lemma exceptional_powers (p k : ℕ) (h : p = 3 ∨ p = 7) : f (p^(k+1)) = 0 := by
  have hp : p.Prime := by rcases h with rfl|rfl <;> decide
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p^(k+1) := Nat.one_lt_pow (by omega) hp.one_lt
  have hdiv : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
  rw [f, if_neg (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x _ ⟨hx, hy, he⟩
  have nonzero {z : ℕ} (hz : z.Coprime (p^(k+1))) : (z : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime z p).mpr (hz.of_dvd_right hdiv)).ne_zero
  have he' := orders_descend hp (nonzero hx) (nonzero hy) he
  push_cast at he'
  apply small_prime_test p h
  refine ⟨(x : ZMod p), nonzero hx, by simpa using nonzero hy, fun t => ?_⟩
  simp only [← orderOf_dvd_iff_pow_eq_one, he']

lemma five_pair : ∃ a : ZMod 5, IsUnit a ∧ IsUnit (a+1) ∧
    orderOf a = orderOf (a+1) ∧ Even (orderOf a) := by
  have ha : orderOf (2 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hb : orderOf (3 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  refine ⟨(2 : ZMod 5), ?_, ?_, ?_, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
  · rw [show (2 : ZMod 5)+1 = 3 by decide]
    exact (ZMod.isUnit_iff_coprime 3 5).mpr (by decide)
  · rw [show (2 : ZMod 5)+1 = 3 by decide, ha,hb]
  · rw [ha]; decide

/-- Consecutive primitive roots, as in Cohen’s theorem for p > 7,
give an even common multiplicative order. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 < p →
  ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧ orderOf a = orderOf (a+1) ∧ Even (orderOf a)

/-- Lift an even-order witness from the prime to each higher prime power. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k →
  (∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧ orderOf a = orderOf (a+1) ∧ Even (orderOf a)) →
  ∃ b : ZMod (p^k), IsUnit b ∧ IsUnit (b+1) ∧ orderOf b = orderOf (b+1) ∧ Even (orderOf b)

lemma good_factor {m p : ℕ} (hm : Odd m) (hm1 : 1 < m) (hp : p.Prime) (hpm : p ∣ m)
    (h3 : p ≠ 3) (h7 : p ≠ 7) (h1 : H1) (h2 : H2) : 0 < f m := by
  have hpo : Odd p := hm.of_dvd_nat hpm
  have hp2 : p ≠ 2 := by intro he; rw [he] at hpo; exact (by decide : ¬Odd 2) hpo
  let k := m.factorization p
  have hk : 0 < k := hp.factorization_pos_of_dvd (by omega) hpm
  have hw : ∃ a : ZMod p, IsUnit a ∧ IsUnit (a+1) ∧
      orderOf a = orderOf (a+1) ∧ Even (orderOf a) := by
    by_cases hbig : 7 < p
    · exact h1 p hp hbig
    · have : p = 5 := by
        interval_cases p <;> first | contradiction | rfl
      subst p
      exact five_pair
  have witness : ∃ b : ZMod (p^k), IsUnit b ∧ IsUnit (b+1) ∧
      orderOf b = orderOf (b+1) ∧ Even (orderOf b) := by
    by_cases hk1 : k = 1
    · rw [show p^k = p by rw [hk1,pow_one]]
      exact hw
    · exact h2 p k hp (by have := hp.two_le; omega) (by omega) hw
  obtain ⟨a, ha, hb, he, ev⟩ := witness
  let r := m / p^k
  have eqm : p^k*r = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hc : (p^k).Coprime r := (Nat.coprime_ordCompl hp (by omega : m ≠ 0)).pow_left k
  have hr : Odd r := hm.of_dvd_nat (eqm ▸ dvd_mul_left r (p^k))
  obtain ⟨x, hx, hy, hxy⟩ := crt_extend hc hr ha hb he ev
  rw [← eqm] at hm1 ⊢
  exact counted_pair hm1 hx hy hxy

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397683.main := by
  intro h1 h2 m hm
  constructor
  · intro hz
    have hm1 : 1 < m := by
      by_contra! h
      interval_cases m <;> simp [f] at hm hz
    by_cases hg : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ 3 ∧ p ≠ 7
    · obtain ⟨p,hp,hd,hp3,hp7⟩ := hg
      have hpos := good_factor hm hm1 hp hd hp3 hp7 h1 h2
      omega
    have only (p : ℕ) (hp : p.Prime) (hd : p ∣ m) : p=3 ∨ p=7 := by
      by_contra! h
      exact hg ⟨p,hp,hd,h.1,h.2⟩
    have single (p : ℕ) (unique : ∀ {d}, d.Prime → d ∣ m → d=p) :
        ∃ k : ℕ, 1 ≤ k ∧ m = p^k := by
      have he := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : m ≠ 0) unique
      refine ⟨_,?_,he⟩
      by_contra! h
      rw [show m.primeFactorsList.length=0 by omega, pow_zero] at he
      omega
    by_cases h3 : 3 ∣ m
    · by_cases h7 : 7 ∣ m
      · obtain ⟨a,ha,hb,he,_⟩ := mixed_midpoints hm h3 h7
        have hpos := counted_pair hm1 ha hb he
        omega
      · obtain ⟨k,hk,he⟩ := single 3 (fun {d} hd hdm =>
          (only d hd hdm).resolve_right (fun h => h7 (h ▸ hdm)))
        exact ⟨k,hk,Or.inl he⟩
    · obtain ⟨k,hk,he⟩ := single 7 (fun {d} hd hdm =>
          (only d hd hdm).resolve_left (fun h => h3 (h ▸ hdm)))
      exact ⟨k,hk,Or.inr he⟩
  · rintro ⟨k,hk,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rcases h with rfl|rfl
    · exact exceptional_powers 3 k (Or.inl rfl)
    · exact exceptional_powers 7 k (Or.inr rfl)

end OMA.R_oeis_a397683_R2
