import BarkerReturn
import BarkerDivisors

namespace Barker065026
open Function Finset

theorem short_modular_period (q : ℕ) (odd : Odd q) (n : ℕ) (hn : 17 ≤ n) :
    ∃ p : ℕ,0<p ∧ p ≤ q^3 ∧ ∀ k,b (n+2*(k+p)) ≡ b (n+2*k) [MOD q] := by
  have qp : q≠0 := by rintro rfl; norm_num at odd
  let : NeZero q := ⟨qp⟩
  let v := triple q n
  let p := Function.minimalPeriod companion v
  have pos := minimalPeriod_pos_of_mem_periodicPts ((companion_injective q odd).mem_periodicPts v)
  have card : Fintype.card (ZMod q × ZMod q × ZMod q)=q^3 := by simp; ring
  refine ⟨p,pos,card ▸ Function.minimalPeriod_le_card,?_⟩
  intro k
  have period : companion^[p] v=v := isPeriodicPt_minimalPeriod companion v
  have e : triple q (n+2*(k+p))=triple q (n+2*k) := by
    rw [triple_iterate _ _ _ hn,triple_iterate _ _ _ hn,Function.iterate_add_apply]
    exact congrArg (companion^[k]) period
  exact (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.fst e)

theorem eventual_divisibility_period (r q : ℕ) (odd : Odd q) (n : ℕ) (hn : 17 ≤ n) :
    ∃ p : ℕ,0<p ∧ p ≤ q^3 ∧ ∀ k,17+6*r ≤ n+2*k →
      (2^r*q ∣ b (n+2*(k+p)) ↔ 2^r*q ∣ b (n+2*k)) := by
  obtain ⟨p,pos,le,period⟩ := short_modular_period q odd n hn
  refine ⟨p,pos,le,?_⟩; intro k large
  have cop : (2^r).Coprime q := (Nat.coprime_two_left.mpr odd).pow_left _
  have equiv (i : ℕ) (hi : 17+6*r ≤ i) : 2^r*q ∣ b i ↔ q ∣ b i := by
    constructor
    · exact fun h => (dvd_mul_left _ _).trans h
    · exact fun h => cop.mul_dvd_of_dvd_of_dvd (two_adic_tail r i hi) h
  rw [equiv _ (by omega),equiv _ large]
  exact (period k).dvd_iff (dvd_refl q)

/-- In any given progression from the tail and for every d, there is an
arithmetic progression of target indices on which d specified earlier
nonunit terms all divide the target. -/
theorem many_prior_divisors (n spacing d : ℕ) (hn : 17 ≤ n) (ps : 0<spacing) :
    ∃ (I : Finset ℕ) (base period : ℕ),I.card=d ∧ 0<period ∧ spacing ∣ period ∧
      spacing ∣ base-n ∧ n ≤ base ∧ ∀ j,∀ i∈I,2 ≤ i ∧ i<base+period*j ∧ b i ∣ b (base+period*j) := by
  obtain ⟨idx,start,mono,cls,chain⟩ := divisibility_chain n spacing hn ps
  let v := idx d
  have nv : n ≤ v := start ▸ mono.monotone (Nat.zero_le d)
  obtain ⟨P,pos,sdiv,K,ret⟩ := divisor_returns v (hn.trans nv) spacing ps
  let base := v+P*(K+1)
  have vw : v<base := Nat.lt_add_of_pos_right (Nat.mul_pos pos (Nat.succ_pos K))
  refine ⟨(range d).image idx,base,P,by rw [card_image_of_injective _ mono.injective,card_range],pos,sdiv,?_,nv.trans vw.le,?_⟩
  · have sm := cls d
    change spacing ∣ v-n at sm
    have eq : base-n=(v-n)+P*(K+1) := by dsimp [base]; omega
    rw [eq]; exact dvd_add sm (sdiv.trans (dvd_mul_right _ _))
  · intro j i hi; obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    have sd := mem_range.mp hs
    have lt : idx s<v := mono sd
    have low : n ≤ idx s := start ▸ mono.monotone (Nat.zero_le s)
    have align : base+P*j=v+P*(K+1+j) := by dsimp [base]; ring
    exact ⟨by omega,by omega,align ▸ (chain s d sd.le).trans (ret _ (by omega))⟩

end Barker065026
