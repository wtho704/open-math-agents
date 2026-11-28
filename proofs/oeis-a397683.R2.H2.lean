import OMAReductions.R_oeis_a397683_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/-!
# Simultaneous lifting of two consecutive units

If t is their order modulo an odd prime p, a lift z whose t-th power
is not 1 modulo p² has exact order t*p^(k−1) modulo p^k by LTE.
Among three integer lifts z, z+p, z+2p, at most one is bad for either
coordinate, so a single shift works for both.
-/

namespace ConsecutiveOrderLift

open OMA.R_oeis_a397683_R2

def Bad (p t z : ℕ) : Prop := (p : ℤ)^2 ∣ (z : ℤ)^t-1

lemma int_dvd_of_power {p t x : ℕ} (h : (x : ZMod p)^t = 1) :
    (p : ℤ) ∣ (x : ℤ)^t-1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [h, sub_self]

/-- Two shifts differing by jp cannot both keep the t-th power at 1 modulo
p² when j, z, and t are nonzero modulo p. -/
lemma separated {p t z j : ℕ} (hp : p.Prime) (hz : ¬p ∣ z)
    (ht : ¬p ∣ t) (hj : ¬p ∣ j) (h0 : Bad p t z) (h1 : Bad p t (z+p*j)) : False := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have approx := sq_dvd_add_pow_sub_sub ((p : ℤ)*j) (z : ℤ) t
  have hp2 : (p : ℤ)^2 ∣ ((p : ℤ)*j)^2 := pow_dvd_pow_of_dvd (dvd_mul_right ..) 2
  have s := hp2.trans approx
  unfold Bad at h0 h1
  push_cast at h1
  have d : (p : ℤ)^2 ∣ (p : ℤ)*((z : ℤ)^(t-1)*j*t) := by
    have eq : (p : ℤ)*((z : ℤ)^(t-1)*j*t) =
        (((z : ℤ)+p*j)^t-1-((z : ℤ)^t-1)) -
        (((z : ℤ)+p*j)^t-(z : ℤ)^(t-1)*((p : ℤ)*j)*t-(z : ℤ)^t) := by ring
    rw [eq]
    exact dvd_sub (dvd_sub h1 h0) s
  rw [sq] at d
  have dn := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp d
  rcases hprime.dvd_mul.mp dn with h | h
  · rcases hprime.dvd_mul.mp h with h | h
    · exact hz (Int.natCast_dvd_natCast.mp (hprime.dvd_of_dvd_pow h))
    · exact hj (Int.natCast_dvd_natCast.mp h)
  · exact ht (Int.natCast_dvd_natCast.mp h)

lemma three_candidates {p t z : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hz : ¬p ∣ z)
    (ht : ¬p ∣ t) :
    (¬(Bad p t z ∧ Bad p t (z+p))) ∧
    (¬(Bad p t z ∧ Bad p t (z+p+p))) ∧
    ¬(Bad p t (z+p) ∧ Bad p t (z+p+p)) := by
  have h1 : ¬p ∣ 1 := hp.not_dvd_one
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hz' : ¬p ∣ z+p := by simpa using hz
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b⟩
    exact separated hp hz ht h1 a (by simpa using b)
  · rintro ⟨a,b⟩
    exact separated hp hz ht h2 a (by simpa [mul_two, Nat.add_assoc] using b)
  · rintro ⟨a,b⟩
    exact separated hp hz' ht h1 a (by simpa using b)

lemma choose_lift {p t a : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ha : ¬p ∣ a)
    (hb : ¬p ∣ a+1) (ht : ¬p ∣ t) :
    ∃ z : ℕ, (z : ZMod p) = (a : ZMod p) ∧ ¬Bad p t z ∧ ¬Bad p t (z+1) := by
  classical
  have A := three_candidates hp hp2 ha ht
  have B := three_candidates hp hp2 hb ht
  have eq1 : a+1+p=a+p+1 := by omega
  have eq2 : a+p+1+p=a+p+p+1 := by omega
  rw [eq1,eq2] at B
  have choices :
      (¬Bad p t a ∧ ¬Bad p t (a+1)) ∨
      (¬Bad p t (a+p) ∧ ¬Bad p t (a+p+1)) ∨
      (¬Bad p t (a+p+p) ∧ ¬Bad p t (a+p+p+1)) := by tauto
  rcases choices with h | h | h
  · exact ⟨a,rfl,h⟩
  · exact ⟨a+p,by simp,h⟩
  · exact ⟨a+p+p,by simp,h⟩

lemma exact_lift_order {p z : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hz : ¬p ∣ z) (t : ℕ) (ht : orderOf (z : ZMod p) = t)
    (hgood : ¬Bad p t z) (k : ℕ) :
    orderOf (z : ZMod (p^(k+1))) = t*p^k := by
  have hbase : (z : ZMod p)^t = 1 := ht ▸ pow_orderOf_eq_one _
  have hd := int_dvd_of_power hbase
  have hmult : emultiplicity (p : ℤ) ((z : ℤ)^t-1) = (1 : ℕ∞) := by
    apply (emultiplicity_eq_coe (n := 1)).mpr
    exact ⟨by simpa using hd,hgood⟩
  have hunit : ¬(p : ℤ) ∣ (z : ℤ)^t := by
    intro h
    exact hz (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (lift_exponent k hbase))
  let n := orderOf (z : ZMod (p^(k+1)))
  have hpow : (z : ZMod (p^(k+1)))^n = 1 := pow_orderOf_eq_one _
  let g := ZMod.castHom (dvd_pow_self p (by omega : k+1 ≠ 0)) (ZMod p)
  have d := orderOf_map_dvd g.toMonoidHom (z : ZMod (p^(k+1)))
  change orderOf (g (z : ZMod (p^(k+1)))) ∣ n at d
  rw [map_natCast,ht] at d
  obtain ⟨s,hs⟩ := d
  have hbig := int_dvd_of_power hpow
  rw [hs, pow_mul] at hbig
  have hle : (((k+1 : ℕ) : ℕ∞)) ≤ emultiplicity (p : ℤ) (((z : ℤ)^t)^s-1) := by
    apply pow_dvd_iff_le_emultiplicity.mp
    exact_mod_cast hbig
  have lte := Int.emultiplicity_pow_sub_pow hp hodd hd hunit s
  rw [one_pow, hmult] at lte
  rw [lte] at hle
  have hk : (k : ℕ∞) ≤ emultiplicity p s := by
    apply (ENat.add_le_add_iff_left (k := 1) (by simp)).mp
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (k : ℕ∞) 1] using hle
  change t*p^k ∣ n
  rw [hs]
  exact Nat.mul_dvd_mul_left t (pow_dvd_iff_le_emultiplicity.mpr hk)

end ConsecutiveOrderLift

theorem ConsecutiveOrderLift.prime_power_lift : OMA.R_oeis_a397683_R2.H2 := by
  intro p k hp hp2 hk hw
  obtain ⟨a,ha,hb,hab,hev⟩ := hw
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let t := orderOf a
  have hnd {v : ℕ} (hv : IsUnit (v : ZMod p)) : ¬p ∣ v :=
    hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime v p).mp hv).symm
  have h0 : ¬p ∣ a.val := hnd (by simpa using ha)
  have h1 : ¬p ∣ a.val+1 := hnd (by simpa using hb)
  have ht : ¬p ∣ t := hp.coprime_iff_not_dvd.mp
    (OMA.R_oeis_a397683_R2.order_coprime hp ha.ne_zero).symm
  obtain ⟨z, hz, g0, g1⟩ := ConsecutiveOrderLift.choose_lift hp hp2 h0 h1 ht
  have hx : (z : ZMod p) = a := hz.trans (ZMod.natCast_zmod_val a)
  have hy : ((z+1 : ℕ) : ZMod p) = a+1 := by simp [hx]
  have nz := hnd (v := z) (hx ▸ ha)
  have nw := hnd (v := z+1) (hy ▸ hb)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have A := ConsecutiveOrderLift.exact_lift_order hp hodd nz t (by rw [hx]) g0 k
  have B := ConsecutiveOrderLift.exact_lift_order hp hodd nw t (by rw [hy, ← hab]) g1 k
  have unit {w : ℕ} (hw : ¬p ∣ w) : IsUnit (w : ZMod (p^(k+1))) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((hp.coprime_iff_not_dvd.mpr hw).symm.pow_right _)
  refine ⟨(z : ZMod (p^(k+1))), unit nz, by simpa using unit nw, ?_, ?_⟩
  · simpa using A.trans B.symm
  · rw [A]
    exact hev.mul_right _

/-- Cohen's published theorem gives consecutive primitive elements for p > 7.
In a prime field their order is p−1. This is the single external theorem
needed for the full classification from the reduction and its lifting step.
See the introduction to https://arxiv.org/abs/1410.6210. -/
theorem ConsecutiveOrderLift.classify_from_primitive_roots
    (prime_pair : ∀ p : ℕ, p.Prime → 7 < p → ∃ a : ZMod p,
      orderOf a = p-1 ∧ orderOf (a+1) = p-1) :
    ∀ m : ℕ, Odd m → (OMA.S_oeis_a397683.f m = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ (m=3^k ∨ m=7^k)) := by
  apply OMA.R_oeis_a397683_R2.main _ ConsecutiveOrderLift.prime_power_lift
  intro p hp hp7
  obtain ⟨a,ha,hb⟩ := prime_pair p hp hp7
  have hu {x : ZMod p} (hx : orderOf x = p-1) : IsUnit x := by
    apply IsOfFinOrder.isUnit
    apply orderOf_pos_iff.mp
    rw [hx]
    omega
  refine ⟨a,hu ha,hu hb,ha.trans hb.symm,?_⟩
  rw [ha]
  exact hp.even_sub_one (by omega)

theorem OMA.solution : OMA.R_oeis_a397683_R2.H2 := by
  exact ConsecutiveOrderLift.prime_power_lift
