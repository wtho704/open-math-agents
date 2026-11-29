import BarkerModel

namespace Barker065026
open Function

theorem imod_law {R : Type*} [CommRing R] (n : ℕ) (hn : 17 ≤ n) :
    (b (n+6):R)=2*(b (n+4):R)+4*(b (n+2):R)-2*(b n:R) := by
  have q := congrArg (Int.castRingHom R) (b_step n hn)
  simp only [map_add,map_mul,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at q
  linear_combination q

def companion {R : Type*} [Ring R] (v : R × R × R) : R × R × R :=
  (v.2.1,v.2.2,2*v.2.2+4*v.2.1-2*v.1)

theorem companion_injective (q : ℕ) (odd : Odd q) :
    Function.Injective (@companion (ZMod q) _) := by
  have unit : IsUnit (2:ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr odd)
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
  have be : b=e := congrArg Prod.fst eq
  have cf : c=f := congrArg (fun t => t.2.1) eq
  subst e; subst f
  have h : 2*c+4*b-2*a=2*c+4*b-2*d := congrArg (fun t => t.2.2) eq
  have ad := unit.mul_left_cancel (show 2*a=2*d by linear_combination -h)
  rw [ad]

def triple (q n : ℕ) : ZMod q × ZMod q × ZMod q := (b n,b (n+2),b (n+4))

theorem triple_step (q n : ℕ) (hn : 17 ≤ n) :
    triple q (n+2)=companion (triple q n) := by
  unfold triple companion
  simp only [Nat.add_assoc,Nat.reduceAdd]
  rw [imod_law n hn]

theorem triple_iterate (q n j : ℕ) (hn : 17 ≤ n) :
    triple q (n+2*j) = companion^[j] (triple q n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n+2*(j+1)=(n+2*j)+2 by omega,triple_step _ _ (by omega),ih,Function.iterate_succ_apply']

/-- The two streams are purely periodic modulo each odd integer. -/
theorem odd_period (q : ℕ) (odd : Odd q) (n : ℕ) (hn : 17 ≤ n) :
    b (n+2*(q^3).factorial) ≡ b n [MOD q] := by
  have qp : q≠0 := by rintro rfl; norm_num at odd
  let : NeZero q := ⟨qp⟩
  have iden := Function.injective_iff_iterate_factorial_card_eq_id.mp (companion_injective q odd)
  have card : Fintype.card (ZMod q × ZMod q × ZMod q)=q^3 := by simp; ring
  rw [card] at iden
  have state := triple_iterate q n (q^3).factorial hn
  rw [iden] at state
  exact (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.fst state)

/-- The nilpotent reduction at two gains at least one valuation unit in
every three steps of either parity stream. -/
theorem two_adic_tail (j n : ℕ) (start : 17+6*j ≤ n) : 2^j ∣ b n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h0 := ih (n-6) (by omega)
    have h1 := ih (n-4) (by omega)
    have h2 := ih (n-2) (by omega)
    obtain ⟨z0,e0⟩ := h0
    obtain ⟨z1,e1⟩ := h1
    obtain ⟨z2,e2⟩ := h2
    have law := b_step (n-6) (by omega)
    rw [show n-6+6=n by omega,show n-6+4=n-2 by omega,show n-6+2=n-4 by omega,e0,e1,e2] at law
    have dv : ((2:ℕ)^(j+1):ℤ) ∣ (b n:ℤ) := by
      refine ⟨(z2:ℤ)+2*z1-z0,?_⟩
      push_cast at law ⊢; rw [pow_succ]; linear_combination law
    exact_mod_cast dv

theorem odd_period_multiple (q : ℕ) (odd : Odd q) (n : ℕ) (hn : 17 ≤ n) (j : ℕ) :
    b (n+2*(q^3).factorial*j) ≡ b n [MOD q] := by
  induction j with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; rfl
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_left_comm n]
    apply Nat.ModEq.trans _ ih
    convert odd_period q odd (n+2*(q^3).factorial*j) (by omega) using 1 <;> congr 1 <;> omega

/-- Each tail entry divides every sufficiently late term on a progression
of its own parity. An arbitrary prescribed positive spacing can be imposed. -/
theorem divisor_returns (n : ℕ) (hn : 17 ≤ n) (spacing : ℕ) (hs : 0<spacing) :
    ∃ P>0,spacing ∣ P ∧ ∃ K,∀ j ≥ K,b n ∣ b (n+P*j) := by
  have bn : 0<b n := (show 0<n by omega).trans_le strict_b.le_apply
  obtain ⟨e,q,ho,eq⟩ := Nat.exists_eq_two_pow_mul_odd bn.ne'
  have cop : (2^e).Coprime q := (Nat.coprime_two_left.mpr ho).pow_left _
  let P := 2*(q^3).factorial*spacing
  have pp : 0<P := by dsimp [P]; positivity
  refine ⟨P,pp,by dsimp [P]; exact dvd_mul_left _ _,17+6*e,?_⟩
  intro j hj
  have idx : 17+6*e ≤ n+P*j := by have mul := Nat.le_mul_of_pos_left j pp; omega
  apply eq ▸ cop.mul_dvd_of_dvd_of_dvd (two_adic_tail e _ idx) _
  have period := odd_period_multiple q ho n hn (spacing*j)
  have div : q ∣ b n := eq ▸ dvd_mul_left _ _
  have mm := period.trans ((Nat.modEq_zero_iff_dvd).mpr div)
  simpa only [P,Nat.mul_assoc] using Nat.modEq_zero_iff_dvd.mp mm

/-- Infinitely increasing chains of terms ordered by divisibility exist in
each progression starting in the predicted tail. -/
theorem divisibility_chain (n s : ℕ) (hn : 17 ≤ n) (hs : 0<s) :
    ∃ idx : ℕ → ℕ,idx 0=n ∧ StrictMono idx ∧ (∀ k,s ∣ idx k-n) ∧
      ∀ i j,i ≤ j → b (idx i) ∣ b (idx j) := by
  classical
  have next (m : ℕ) (hm : n ≤ m) : ∃ v,m<v ∧ s ∣ v-m ∧ b m ∣ b v := by
    obtain ⟨P,pp,dv,K,all⟩ := divisor_returns m (hn.trans hm) s hs
    refine ⟨m+P*(K+1),Nat.lt_add_of_pos_right (Nat.mul_pos pp (Nat.succ_pos K)),?_,all _ (by omega)⟩
    simpa using dv.trans (dvd_mul_right P (K+1))
  let f (m : {m : ℕ // n ≤ m}) : {m : ℕ // n ≤ m} :=
    ⟨Classical.choose (next m m.2),m.2.trans (Classical.choose_spec (next m m.2)).1.le⟩
  let idx (i : ℕ) := (f^[i] ⟨n,le_rfl⟩).1
  have trans (i : ℕ) : idx i < idx (i+1) ∧ s ∣ idx (i+1)-idx i ∧ b (idx i) ∣ b (idx (i+1)) := by
    dsimp only [idx]; rw [Function.iterate_succ_apply']; exact Classical.choose_spec (next _ (f^[i] ⟨n,le_rfl⟩).2)
  have mono := strictMono_nat_of_lt_succ (fun i => (trans i).1)
  refine ⟨idx,rfl,mono,?_,?_⟩
  · intro k; induction k with
    | zero => simp [idx]
    | succ k ih =>
      have base : n ≤ idx k := (f^[k] ⟨n,le_rfl⟩).2
      have e : idx (k+1)-n=(idx (k+1)-idx k)+(idx k-n) := by have := (trans k).1; omega
      rw [e]; exact dvd_add (trans k).2.1 ih
  · intro i j le; induction j,le using Nat.le_induction with
    | base => rfl
    | succ k _ ih => exact ih.trans (trans k).2.2

end Barker065026
