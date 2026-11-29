import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R1

/-!
# A finiteness equivalence for all unitary perfect numbers

A unitary perfect number with binary valuation a≥2 and a simple prime
source p=2^a+1 has the unique predecessor n/(2p). Its binary valuation a-1
is odd. The predecessor cannot itself have a predecessor of this kind.
Thus the entire set of unitary perfect numbers can be counted, up to a
factor of two, by retaining low binary valuations, composite sources and
repeated sources. Both finiteness and the factor two below hold without a
hypothesis on the odd kernel. The factor two is sharp at the cutoff N=60, where the two unitary perfect
numbers are 6 and 60. The underlying unitary-divisor product formula is from the
first project reduction of Erdős 1052.
-/

namespace Erdos1052PrimePairs

open Erdos1052FermatDescent

/-- Membership in the part that remains after removing simple prime sources. -/
def retained (n : ℕ) : Prop :=
  let a := padicValNat 2 n
  a ≤ 1 ∨ ¬ (2^a+1).Prime ∨ (2^a+1)^2 ∣ n

def lift (w : ℕ) : ℕ := (2^(padicValNat 2 w+1)+1)*(2*w)

theorem odd_source_not_prime {b : ℕ} (h : Odd b) (hb : 1<b) : ¬ (2^b+1).Prime := by
  have div : 3 ∣ 2^b+1 := by simpa using h.nat_add_dvd_pow_add_pow 2 1
  have big : 4 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hb
  intro hp
  have := (hp.dvd_iff_eq (by decide : 3≠1)).mp div
  omega

private theorem parent_retained {w a : ℕ} (hi : 2≤a) (hf : (2^a+1).Prime)
    (hv : padicValNat 2 w+1=a) : retained w := by
  obtain ⟨s,hs⟩ := Nat.pow_of_pow_add_prime (by decide : 1<(2:ℕ)) (by omega : a≠0) hf
  have sz : s≠0 := by rintro rfl; simp at hs; omega
  obtain ⟨v,hv'⟩ := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) sz
  have odd : Odd (padicValNat 2 w) := ⟨v-1,by omega⟩
  by_cases low : padicValNat 2 w≤1
  · exact Or.inl low
  · exact Or.inr (Or.inl (odd_source_not_prime odd (by omega)))

/-- Every removed number is the unique possible lift of a strictly smaller
retained unitary perfect number. The displayed quotient recovers that parent. -/
theorem retained_or_lift {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    retained n ∨ ∃ w : ℕ, Erdos1052.IsUnitaryPerfect w ∧ retained w ∧ w<n ∧
      n=lift w ∧ w=n/(2*(2^(padicValNat 2 n)+1)) := by
  classical
  by_cases keep : retained n
  · exact Or.inl keep
  simp only [retained,not_or,not_le,not_not] at keep
  obtain ⟨high,prime,simple⟩ := keep
  obtain ⟨w,eqn,hw,hval,_⟩ := descend_simple_source hn rfl high prime simple
  have hp := prime.pos
  let p := 2^(padicValNat 2 n)+1
  have dp : 0<2*p := by positivity
  have eq : n=w*(2*p) := calc
    n = p*(2*w) := eqn
    _ = w*(2*p) := by ring
  have grow : w < w*(2*p) := by
    have ppos : 0<p := hp
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<2*p by omega) hw.2
  exact Or.inr ⟨w,hw,parent_retained high prime hval,eq ▸ grow,
    by simpa [lift,hval] using eqn,(Nat.mul_div_cancel w dp).symm.trans (congrArg (fun t => t/(2*p)) eq.symm)⟩

/-- The lift is a bijection between its eligible parents and the removed
unitary perfect numbers. It therefore identifies exactly which numbers the
finiteness equivalence removes. -/
theorem lift_bijection :
    Set.BijOn lift
      {w : ℕ | Erdos1052.IsUnitaryPerfect w ∧ 2∣w ∧
        (2^(padicValNat 2 w+1)+1).Prime ∧ ¬(2^(padicValNat 2 w+1)+1)∣w}
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ¬retained n} := by
  let next := fun w : ℕ => 2^(padicValNat 2 w+1)+1
  have val {w : ℕ} (hw : 0<w) (pr : (next w).Prime) :
      padicValNat 2 (lift w)=padicValNat 2 w+1 := by
    have pos : 0<(2:ℕ)^(padicValNat 2 w) := by positivity
    have ne : next w ≠ 2 := by dsimp [next]; rw [pow_succ]; omega
    have eqn : lift w = next w*(2*w) := rfl
    rw [←Nat.factorization_def _ Nat.prime_two,eqn,
      Nat.factorization_mul pr.ne_zero (Nat.mul_ne_zero (by decide) hw.ne'),
      Nat.factorization_mul (by decide) hw.ne',pr.factorization,Nat.prime_two.factorization]
    simp [ne,Nat.factorization_def w Nat.prime_two,Nat.add_comm]
  let inverse := fun n : ℕ => n/(2*(2^(padicValNat 2 n)+1))
  have left {w : ℕ} (hw : 0<w) (pr : (next w).Prime) : inverse (lift w)=w := by
    change lift w/(2*(2^(padicValNat 2 (lift w))+1))=w
    rw [val hw pr]
    change (next w*(2*w))/(2*next w)=w
    rw [show next w*(2*w)=w*(2*next w) by ring, Nat.mul_div_cancel _ (by have := pr.pos; omega)]
  refine ⟨?_,?_,?_⟩
  · rintro w ⟨hw,h2,pr,fresh⟩
    have liftUP : Erdos1052.IsUnitaryPerfect (lift w) :=
      (prime_lift_iff hw.2 h2 pr (by rw [Nat.factorization_def _ Nat.prime_two]) fresh).mpr hw
    refine ⟨liftUP,?_⟩
    have bw : 0 < padicValNat 2 w := by
      rw [←Nat.factorization_def _ Nat.prime_two]
      exact Nat.prime_two.factorization_pos_of_dvd hw.2.ne' h2
    change ¬(padicValNat 2 (lift w) ≤ 1 ∨ ¬ (2^(padicValNat 2 (lift w))+1).Prime ∨
      (2^(padicValNat 2 (lift w))+1)^2 ∣ lift w)
    rw [val hw.2 pr]
    push Not
    refine ⟨by omega,pr,?_⟩
    change ¬(next w)^2 ∣ next w*(2*w)
    rw [pow_two,Nat.mul_dvd_mul_iff_left pr.pos]
    intro dd
    rcases pr.dvd_mul.mp dd with h | h
    · have hle := Nat.le_of_dvd (by decide : 0<2) h
      change 2^(padicValNat 2 w+1)+1 ≤ 2 at hle
      rw [pow_succ] at hle
      have := Nat.one_le_two_pow (n:=padicValNat 2 w)
      omega
    · exact fresh h
  · intro u hu w hw h
    exact (left hu.1.2 hu.2.2.1).symm.trans ((congrArg inverse h).trans (left hw.1.2 hw.2.2.1))
  · rintro n ⟨hn,drop⟩
    simp only [retained,not_or,not_le,not_not] at drop
    obtain ⟨high,pr,simple⟩ := drop
    obtain ⟨w,eqn,hw,hv,fresh⟩ := descend_simple_source hn rfl high pr simple
    have two : 2∣w := by
      apply Nat.dvd_of_factorization_pos
      rw [Nat.factorization_def _ Nat.prime_two]
      omega
    refine ⟨w,⟨hw,two,?_,?_⟩,?_⟩
    · rwa [hv]
    · rwa [hv]
    · simpa [lift,hv] using eqn.symm

/-- Erdős 1052 is equivalent to finiteness on the retained part. -/
theorem finite_iff_retained :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ retained n}.Finite := by
  let A : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧ retained n}
  constructor
  · exact fun h => h.subset (fun _ hx => hx.1)
  · intro h
    have finiteA : A.Finite := h
    apply (finiteA.union (finiteA.image lift)).subset
    intro n hn
    rcases retained_or_lift hn with k | ⟨w,hw,kw,_,eqn,_⟩
    · exact Or.inl ⟨hn,k⟩
    · exact Or.inr ⟨w,⟨hw,kw⟩,eqn.symm⟩

open scoped Classical in
/-- Uniform finite-cutoff bound, counting all genuine unitary perfect numbers. -/
theorem count_at_most_twice (N : ℕ) :
    ((Finset.range (N+1)).filter Erdos1052.IsUnitaryPerfect).card ≤
    2*((Finset.range (N+1)).filter (fun n => Erdos1052.IsUnitaryPerfect n ∧ retained n)).card := by
  classical
  let A := (Finset.range (N+1)).filter (fun n => Erdos1052.IsUnitaryPerfect n ∧ retained n)
  have incl : (Finset.range (N+1)).filter Erdos1052.IsUnitaryPerfect ⊆ A ∪ A.image lift := by
    intro n hn
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hn
    rcases retained_or_lift hp with keep | ⟨w,hw,kw,sm,eqn,_⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hp,keep⟩)
    · have wr := Finset.mem_range.mpr (sm.trans (Finset.mem_range.mp hr))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨wr,hw,kw⟩,eqn.symm⟩)
  change _ ≤ 2*A.card
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le A (A.image lift)).trans
    (by have := Finset.card_image_le (f:=lift) (s:=A); omega))

/-- Directly counting proper unitary divisors shows that the pair 6 and 60
already attains the factor two in the cutoff estimate. -/
theorem sharp_at_sixty :
    (∀ k : Fin 61, Erdos1052.IsUnitaryPerfect k ↔ (k:ℕ)=6 ∨ (k:ℕ)=60) ∧
    retained 6 ∧ ¬ retained 60 := by
  constructor
  · unfold Erdos1052.IsUnitaryPerfect Erdos1052.properUnitaryDivisors
    decide +kernel
  · have v6 : padicValNat 2 6=1 := by
      rw [←Nat.factorization_def _ Nat.prime_two]; decide +kernel
    have v60 : padicValNat 2 60=2 := by
      rw [←Nat.factorization_def _ Nat.prime_two]; decide +kernel
    simp only [retained,v6,v60]
    decide +kernel

/-- Exact size of the core periodic sieve for the exponent-eleven branch. -/
theorem core_period_count :
    ((List.range 13860).countP (fun k => [4,5,6,7,9,11].any (fun d => k%d==0))) = 8580 := by
  decide +kernel

end Erdos1052PrimePairs
