import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large prime factors and primes congruent to 31 modulo 32

Fix a positive c and a cutoff K. Let S be any finite set of primes. If F times
the product of the odd parts of p+1 for p in S divides c times the product of S,
there is a bound B, depending only on c and K, such that the number of primes
of F above B is at most the number of members of S above K congruent to 31
modulo 32. This counts all ranks. No relation between F and a power of two
is required.

The finite prime-shift cover used below is due to @ubuwaits in the merged reduction
Erdos1052.erdos_1052.R2.H2.R3. The general tail transfer was proved by @wtho704. This application uses @joshuadc11's R2 hypothesis.
-/

open scoped BigOperators

namespace OMA.Erdos1052PrimeTails

namespace FiniteShifts

theorem constant_jump_impossible (f : ℕ → ℕ) (j : ℕ) (hj : 0<j)
    (hp : ∀ n, (f n).Prime) (hl : ∀ n, 5<f n)
    (step : ∀ n, f (n+1)+1=2^j*f n) : False := by
  let p := f 0
  let : Fact p.Prime := ⟨hp 0⟩
  let z (n : ℕ) : ZMod p := f n
  have htwo : (2:ZMod p)≠0 := by
    intro he
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := hl 0
    dsimp [p] at *
    omega
  have transition n : z (n+1)+1=2^j*z n := by
    simpa only [z,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
      using congrArg (fun t : ℕ => (t:ZMod p)) (step n)
  have undo (n t : ℕ) (he : z (n+t)=z n) : z t=z 0 := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      apply ih
      apply mul_left_cancel₀ (pow_ne_zero j htwo)
      rw [←transition,←transition]
      rw [Nat.succ_add] at he
      rw [he]
  obtain ⟨i,k,hik,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f:=z) (fun n => Set.mem_univ (z n)) (Set.toFinite Set.univ)
  let t := k-i
  have ht : 0<t := by dsimp [t]; omega
  have zero : z t=0 := (undo i t (by rwa [show i+t=k by dsimp [t]; omega,eq_comm])).trans
    (ZMod.natCast_self p)
  have hd := (ZMod.natCast_eq_zero_iff (f t) p).mp zero
  have eq := ((hp t).dvd_iff_eq (hp 0).ne_one).mp hd
  have multi : 2≤(2:ℕ)^j := Nat.le_pow hj
  have increasing : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    have := Nat.mul_le_mul_right (f n) multi
    have := step n
    have := hl n
    omega
  exact (increasing ht).ne eq.symm

/-- The two ordinary successors above five admit no infinite chain. -/
theorem two_jump_wellFounded :
    WellFounded (fun q r : ℕ => r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧
      (q+1=2*r ∨ q+1=8*r)) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨fun ⟨f,hf⟩ => ?_⟩
  have allowed n : f n % 5≠0 := fun h => by
    have div := Nat.dvd_iff_mod_eq_zero.mpr h
    have eq := ((hf n).1.dvd_iff_eq (by decide : 5≠1)).mp div
    have := (hf n).2.1
    omega
  have trans n : f (n+1)%5≠4 ∧
      (f n%5=3 → f (n+1)%5=3 ∧ f (n+1)+1=8*f n) ∧
      (f n%5=2 → f (n+1)%5=3) ∧
      (f n%5=1 → f (n+1)%5=1 → f (n+1)+1=2*f n) := by
    have := allowed n
    have := allowed (n+1)
    rcases (hf n).2.2.2.2 with h | h <;> omega
  by_cases hit : ∃ k, f k%5=3
  · obtain ⟨k,hk⟩ := hit
    have stuck (n : ℕ) : f (k+n)%5=3 := by
      induction n with
      | zero => simpa using hk
      | succ n ih => exact ((trans (k+n)).2.1 ih).1
    exact constant_jump_impossible (fun n => f (k+n)) 3 (by decide)
      (fun n => (hf _).1) (fun n => (hf _).2.1)
      (fun n => ((trans (k+n)).2.1 (stuck n)).2)
  · push Not at hit
    have ones n : f (n+1)%5=1 := by
      have h2 : f (n+1)%5≠2 := fun h => hit _ ((trans (n+1)).2.2.1 h)
      have := (trans n).1
      have := allowed (n+1)
      have := hit (n+1)
      omega
    exact constant_jump_impossible (fun n => f (n+1)) 1 (by decide)
      (fun n => (hf _).1) (fun n => (hf _).2.1)
      (fun n => (trans (n+1)).2.2.2 (ones n) (ones (n+1)))

/-- Any finite starting interval extends to a finite set closed under both prime steps. -/
theorem finite_closed_cover (m : ℕ) :
    ∃ F : Finset ℕ, (∀ p ≤ m, p ∈ F) ∧ ∀ r ∈ F, ∀ q : ℕ,
      r.Prime → 5<r → q.Prime → 5<q → (q+1=2*r ∨ q+1=8*r) → q∈F := by
  classical
  let R (r q : ℕ) := r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧ (q+1=2*r ∨ q+1=8*r)
  have finiteFrom (r : ℕ) : {q | Relation.ReflTransGen R r q}.Finite := by
    induction r using two_jump_wellFounded.induction with
    | h r ih =>
      let next := {q | R r q}
      have hn : next.Finite := (Set.finite_le_nat (8*r)).subset fun q hq => by
        change q≤8*r
        rcases hq.2.2.2.2 with h | h <;> omega
      apply ((Set.finite_singleton r).union (hn.biUnion fun q hq => ih q hq)).subset
      intro q hq
      rcases hq.cases_head with rfl | ⟨k,hk,hq⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,hk,hq⟩)
  let reachable := ⋃ r ∈ Set.Iic m, {q | Relation.ReflTransGen R r q}
  have hfin : reachable.Finite := (Set.finite_Iic m).biUnion (fun r _ => finiteFrom r)
  refine ⟨hfin.toFinset, fun r hr => hfin.mem_toFinset.mpr ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨r,hr,.refl⟩
  · intro r hr q hrp h5 hqp hq5 hstep
    obtain ⟨k,hk,path⟩ := Set.mem_iUnion₂.mp (hfin.mem_toFinset.mp hr)
    exact hfin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨k,hk,path.tail ⟨hrp,h5,hqp,hq5,hstep⟩⟩)

end FiniteShifts

private abbrev key (p : ℕ) : ℕ := ordCompl[2] (1+p)
private abbrev supply (T : Finset ℕ) : ℕ := ∏ p ∈ T, p
private abbrev demand (T : Finset ℕ) : ℕ := ∏ p ∈ T, key p
private abbrev size (d : ℕ) : ℕ := d.primeFactorsList.length

private theorem key_form {p : ℕ} (hp : p.Prime) (big : 16 < p) (hm : p%32 ≠ 31) :
    1+p=2*key p ∨ 1+p=4*key p ∨ 1+p=8*key p ∨ 1+p=16*key p := by
  have oddp := hp.odd_of_ne_two (by omega)
  have d2 : 2 ∣ 1+p := by obtain ⟨k,hk⟩ := oddp; omega
  have one := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p ≠ 0) d2
  have four : (1+p).factorization 2 ≤ 4 := by
    by_contra! five
    have div : 2^5 ∣ 1+p := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr five
    change 32 ∣ 1+p at div
    omega
  have h := (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm
  change 1+p = 2^(1+p).factorization 2 * key p at h
  rcases (by omega : (1+p).factorization 2 = 1 ∨ (1+p).factorization 2 = 2 ∨
      (1+p).factorization 2 = 3 ∨ (1+p).factorization 2 = 4) with e | e | e | e
  · exact Or.inl (by rw [e] at h; exact h)
  · exact Or.inr (Or.inl (by rw [e] at h; exact h))
  · exact Or.inr (Or.inr (Or.inl (by rw [e] at h; exact h)))
  · exact Or.inr (Or.inr (Or.inr (by rw [e] at h; exact h)))

private theorem prime_mod_three {p : ℕ} (hp : p.Prime) (big : 3 < p) : p%3 ≠ 0 := by
  intro hz
  have e := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz)
  omega

/-- Modulo three, after one large step the four possible multipliers reduce to
2 and 8. Their finite closure is @ubuwaits's theorem for the same Erdős problem. -/
theorem bounded_short_shifts (L : ℕ) :
    ∃ (P : ℕ → Prop) (M : ℕ), (∀ q, q.Prime → q ≤ L → P q) ∧
      (∀ q, P q → q ≤ M) ∧ ∀ q p, P q → p.Prime → 16 < p →
        (1+p=2*q ∨ 1+p=4*q ∨ 1+p=8*q ∨ 1+p=16*q) → P p := by
  classical
  let m := max L 80
  obtain ⟨A, cover, closed⟩ := FiniteShifts.finite_closed_cover (16*m)
  let P := fun q : ℕ => q.Prime ∧ (q ≤ m ∨ (q ∈ A ∧ q%3=1))
  refine ⟨P, max m (A.sup id), ?_, ?_, ?_⟩
  · intro q hq small
    exact ⟨hq, Or.inl (small.trans (Nat.le_max_left _ _))⟩
  · rintro q ⟨_, small | ⟨hA,_⟩⟩
    · exact small.trans (Nat.le_max_left _ _)
    · exact (Finset.le_sup (f := id) hA).trans (Nat.le_max_right _ _)
  · rintro q p ⟨qp,small | ⟨qA,qm⟩⟩ pp big step
    · refine ⟨pp, ?_⟩
      by_cases pm : p ≤ m
      · exact Or.inl pm
      have hm : 80 ≤ m := Nat.le_max_right _ _
      have qbig : 5 < q := by rcases step with h|h|h|h <;> omega
      have qn := prime_mod_three qp (by omega)
      have pn := prime_mod_three pp (by omega)
      have p3 : p%3 = 1 := by rcases step with h|h|h|h <;> omega
      have pb : p ≤ 16*m := by rcases step with h|h|h|h <;> omega
      exact Or.inr ⟨cover p pb,p3⟩
    · refine ⟨pp, ?_⟩
      by_cases pm : p ≤ m
      · exact Or.inl pm
      have hm : 80 ≤ m := Nat.le_max_right _ _
      have qbig : 5 < q := by rcases step with h|h|h|h <;> omega
      have pn := prime_mod_three pp (by omega)
      have ordinary : p+1 = 2*q ∨ p+1 = 8*q := by rcases step with h|h|h|h <;> omega
      have p3 : p%3=1 := by rcases ordinary with h | h <;> omega
      exact Or.inr ⟨closed q qA p qp qbig pp (by omega) ordinary,p3⟩

private theorem size_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size (x*y)=size x+size y := by
  simpa only [size, List.length_append] using (Nat.perm_primeFactorsList_mul hx hy).length_eq

private theorem size_prime {p : ℕ} (hp : p.Prime) : size p=1 := by
  simp [size, Nat.primeFactorsList_prime hp]

private theorem composite_cost {d : ℕ} (hd : 1 < d) (np : ¬ d.Prime) : 2 ≤ size d := by
  have prod := Nat.prod_primeFactorsList (by omega : d ≠ 0)
  cases he : d.primeFactorsList with
  | nil => simp [he] at prod; omega
  | cons p l =>
    cases hl : l with
    | nil =>
      have hp := Nat.prime_of_mem_primeFactorsList (p := p) (n := d) (by simp [he, hl])
      simp [he,hl] at prod
      exact False.elim (np (prod ▸ hp))
    | cons q t => simp [size,he,hl]

private theorem number_bound {d M m : ℕ} (hd : 0 < d) (pos : 0 < M) (sz : size d ≤ m)
    (bounded : ∀ q ∈ d.primeFactors, q ≤ M) : d ≤ M^m := by
  have lp (l : List ℕ) (hl : ∀ q ∈ l, q ≤ M) : l.prod ≤ M^l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ]
      rw [Nat.mul_comm (M^l.length) M]
      exact Nat.mul_le_mul (hl _ (by simp)) (ih fun q hq => hl _ (by simp [hq]))
  calc
    d = d.primeFactorsList.prod := (Nat.prod_primeFactorsList hd.ne').symm
    _ ≤ M^size d := lp _ fun q hq => bounded _ (by
      apply Nat.mem_primeFactors.mpr
      exact (Nat.mem_primeFactorsList'.mp hq))
    _ ≤ _ := Nat.pow_le_pow_right pos sz

private theorem unmarked_end {F d B : ℕ} {marks : Finset ℕ} (hd : 0 < d)
    (markPrime : ∀ q ∈ marks, q.Prime)
    (small : ∀ q ∈ d.primeFactors, q ≤ B) (budget : F ∣ d*supply marks) :
    (F.primeFactors.filter (fun q => B < q)).card ≤ marks.card := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqF, big⟩ := Finset.mem_filter.mp hq
  obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hqF
  have rest := pr.dvd_mul.mp (dvd.trans budget)
  rcases rest with left | right
  · exact False.elim (big.not_ge (small _ (Nat.mem_primeFactors.mpr ⟨pr,left,hd.ne'⟩)))
  · obtain ⟨s,hs,ds⟩ := (pr.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp right
    simpa only [((markPrime s hs).dvd_iff_eq pr.ne_one).mp ds] using hs


private theorem key_size {p : ℕ} (hp : p.Prime) (big : 16 < p) (res : p%32 ≠ 31) :
    1 < key p ∧ key p < p ∧ p ≤ 16*key p := by
  rcases key_form hp big res with h|h|h|h <;> omega

private structure Ledger (F d : ℕ) (marks T : Finset ℕ) : Prop where
  positive : 0 < d
  markPrime : ∀ q ∈ marks, q.Prime
  good : ∀ p ∈ T, p.Prime ∧ 16 < p ∧ p%32 ≠ 31
  separate : Disjoint marks T
  budget : F*demand T ∣ d*supply marks*supply T

private theorem split_budget {F d p : ℕ} {marks T : Finset ℕ}
    (h : Ledger F d marks T) (hp : p ∈ T) :
    key p*(F*demand (T.erase p)) ∣ (d*supply marks)*(p*supply (T.erase p)) := by
  have e := h.budget
  have l : key p*demand (T.erase p)=demand T := Finset.mul_prod_erase T key hp
  have r : p*supply (T.erase p)=supply T := Finset.mul_prod_erase T (fun x => x) hp
  rw [← l, ← r] at e
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using e

/-- Spending a marked prime on a successor transfers its mark to the new prime. -/
private theorem spend_mark {F d p q : ℕ} {marks T : Finset ℕ} (h : Ledger F d marks T)
    (hp : p ∈ T) (hq : q ∈ marks) (pay : q ∣ key p) :
    Ledger F d (insert p (marks.erase q)) (T.erase p) := by
  have pAbsent : p ∉ marks := fun hm => Finset.disjoint_left.mp h.separate hm hp
  have pn : p ∉ marks.erase q := fun hm => pAbsent (Finset.mem_of_mem_erase hm)
  refine ⟨h.positive, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact (h.good _ hp).1
    · exact h.markPrime _ (Finset.mem_of_mem_erase hs)
  · intro s hs
    exact h.good s (Finset.mem_of_mem_erase hs)
  · apply Finset.disjoint_left.mpr
    intro s sm st
    rcases Finset.mem_insert.mp sm with rfl | sm
    · exact (Finset.mem_erase.mp st).1 rfl
    · exact Finset.disjoint_left.mp h.separate (Finset.mem_of_mem_erase sm)
        (Finset.mem_of_mem_erase st)
  · have e := (Nat.mul_dvd_mul_right pay (F*demand (T.erase p))).trans (split_budget h hp)
    have split : q*supply (marks.erase q)=supply marks := Finset.mul_prod_erase marks (fun x : ℕ => x) hq
    rw [← split] at e
    have next : supply (insert p (marks.erase q))=p*supply (marks.erase q) :=
      Finset.prod_insert pn
    rw [next]
    apply Nat.dvd_of_mul_dvd_mul_left (h.markPrime _ hq).pos
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e

/-- Spending only ordinary prime divisors updates the unmarked product. -/
private theorem spend_unmarked {F d p z : ℕ} {marks T : Finset ℕ} (h : Ledger F d marks T)
    (hp : p ∈ T) (pay : d=key p*z) :
    Ledger F (z*p) marks (T.erase p) := by
  have zpos : 0<z := by
    have := h.positive
    by_contra! hz
    have eq : z=0 := by omega
    simp [pay,eq] at this
  refine ⟨Nat.mul_pos zpos (h.good p hp).1.pos, h.markPrime, ?_, ?_, ?_⟩
  · intro s hs
    exact h.good s (Finset.mem_of_mem_erase hs)
  · exact h.separate.mono_right (Finset.erase_subset _ _)
  · have e := split_budget h hp
    rw [pay] at e
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0))
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e

private def stageBound (m L B : ℕ) : Prop :=
  ∀ {F d : ℕ} {marks T : Finset ℕ}, Ledger F d marks T → size d ≤ m →
    (∀ q ∈ d.primeFactors, q ≤ L) →
    (F.primeFactors.filter (fun p => B < p)).card ≤ marks.card

private theorem small_quotient_primes {d t z : ℕ} (hd : d≠0) (eq : d=t*z) {q : ℕ}
    (hq : q ∈ z.primeFactors) : q ∈ d.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
    (Nat.dvd_of_mem_primeFactors hq).trans (eq ▸ dvd_mul_left _ _), hd⟩

private theorem tail_mono (F : ℕ) {A B : ℕ} (hle : A ≤ B) :
    (F.primeFactors.filter (fun p => B < p)).card ≤ (F.primeFactors.filter (fun p => A < p)).card :=
  Finset.card_le_card fun _ hp => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hp).1, lt_of_le_of_lt hle (Finset.mem_filter.mp hp).2⟩


private theorem confined_run (m C B : ℕ) (P : ℕ → Prop) (cpos : 0 < C) (cB : C ≤ B)
    (cap : ∀ q, P q → q ≤ C)
    (closed : ∀ q p, P q → p.Prime → 16 < p →
      (1+p=2*q ∨ 1+p=4*q ∨ 1+p=8*q ∨ 1+p=16*q) → P p)
    (fall : ∀ {F d : ℕ} {marks T : Finset ℕ}, Ledger F d marks T →
      size d < m → (∀ q ∈ d.primeFactors, q ≤ max C (16*C^m)) →
      (F.primeFactors.filter (fun p => B < p)).card ≤ marks.card)
    {F d : ℕ} {marks T : Finset ℕ} (state : Ledger F d marks T)
    (sz : size d ≤ m) (pool : ∀ q ∈ d.primeFactors, P q) :
    (F.primeFactors.filter (fun p => B < p)).card ≤ marks.card := by
  classical
  induction T using Finset.strongInductionOn generalizing d marks with
  | _ T ih =>
    by_cases empty : T = ∅
    · subst T
      apply unmarked_end state.positive state.markPrime
        (fun q hq => (cap q (pool q hq)).trans cB)
      simpa [demand, supply] using state.budget
    have hn := Finset.nonempty_iff_ne_empty.mpr empty
    let p := T.min' hn
    have hp : p ∈ T := T.min'_mem hn
    obtain ⟨pp, hbig, residue⟩ := state.good p hp
    obtain ⟨kbig, ksmall, pbound⟩ := key_size pp hbig residue
    have keyCoprime : (key p).Coprime (supply T) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have le : p ≤ q := T.min'_le _ hq
      exact ((state.good q hq).1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_lt_of_le ksmall le))).symm
    have available : key p ∣ d*supply marks :=
      keyCoprime.dvd_of_dvd_mul_right ((Finset.dvd_prod_of_mem key hp).trans
        ((dvd_mul_left _ _).trans state.budget))
    by_cases uses : ∃ q ∈ marks, q ∣ key p
    · obtain ⟨q,hq,hdvd⟩ := uses
      have next := ih (T.erase p) (Finset.erase_ssubset hp) (state := spend_mark state hp hq hdvd) sz pool
      have fresh : p ∉ marks.erase q := fun hm =>
        Finset.disjoint_left.mp state.separate (Finset.mem_of_mem_erase hm) hp
      rwa [Finset.card_insert_of_notMem fresh, Finset.card_erase_add_one hq] at next
    have freeMarks : (key p).Coprime (supply marks) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((state.markPrime q hq).coprime_iff_not_dvd.mpr (fun hd => uses ⟨q,hq,hd⟩)).symm
    obtain ⟨z,hz⟩ := freeMarks.dvd_of_dvd_mul_right available
    have zpos : 0<z := by
      have pos := state.positive
      by_contra! neg
      have zz : z=0 := by omega
      simp only [hz,zz,Nat.mul_zero] at pos
      omega
    have kp : 0<key p := by omega
    have hlen : size d = size (key p) + size z := by
      rw [hz, size_mul kp.ne' zpos.ne']
    have newlen : size (z*p) = size z + 1 := by rw [size_mul zpos.ne' pp.ne_zero,size_prime pp]
    have factors {q : ℕ} (hq : q ∈ (z*p).primeFactors) : q ∈ d.primeFactors ∨ q=p := by
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
      rcases prime.dvd_mul.mp dvd with left | right
      · exact Or.inl (Nat.mem_primeFactors.mpr
          ⟨prime,left.trans (hz ▸ dvd_mul_left _ _),state.positive.ne'⟩)
      · exact Or.inr (((pp.dvd_iff_eq prime.ne_one).mp right).symm)
    by_cases one : (key p).Prime
    · have keyIn := Nat.mem_primeFactors.mpr
          ⟨one, (hz ▸ dvd_mul_right _ _ : key p ∣ d), state.positive.ne'⟩
      have newP := closed _ _ (pool _ keyIn) pp hbig (key_form pp hbig residue)
      have len1 := size_prime one
      apply ih (T.erase p) (Finset.erase_ssubset hp) (state := spend_unmarked state hp hz) (by omega)
      intro q hq
      rcases factors hq with hq | rfl
      · exact pool q hq
      · exact newP
    · have cost := composite_cost kbig one
      have dbound := number_bound state.positive cpos sz (fun q hq => cap q (pool q hq))
      have kbound := Nat.le_of_dvd state.positive (hz ▸ dvd_mul_right _ _ : key p ∣ d)
      apply fall (spend_unmarked state hp hz) (by omega)
      intro q hq
      rcases factors hq with hq | rfl
      · exact (cap q (pool q hq)).trans (Nat.le_max_left _ _)
      · exact (pbound.trans (Nat.mul_le_mul_left 16 (kbound.trans dbound))).trans (Nat.le_max_right _ _)

private theorem uniform_stage (m : ℕ) : ∀ L : ℕ, ∃ B : ℕ, stageBound m L B := by
  induction m with
  | zero =>
    intro L
    obtain ⟨P,M,initial,cap,closed⟩ := bounded_short_shifts L
    let C := max M 1
    refine ⟨C, ?_⟩
    intro F d marks T state sz small
    apply confined_run 0 C C P (lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_right _ _))
      (Nat.le_refl _) (fun q hq => (cap q hq).trans (Nat.le_max_left _ _)) closed
      (fun _ impossible _ => by omega) state sz
    intro q hq
    exact initial q (Nat.prime_of_mem_primeFactors hq) (small q hq)
  | succ m prev =>
    intro L
    obtain ⟨P,M,initial,cap,closed⟩ := bounded_short_shifts L
    let C := max M 1
    obtain ⟨B, lower⟩ := prev (max C (16*C^(m+1)))
    refine ⟨max C B, ?_⟩
    intro F d marks T state sz small
    apply confined_run (m+1) C (max C B) P
      (lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
      (fun q hq => (cap q hq).trans (Nat.le_max_left _ _)) closed ?_ state sz
      (fun q hq => initial q (Nat.prime_of_mem_primeFactors hq) (small q hq))
    intro f e marks' t' st less bounded
    exact (tail_mono f (Nat.le_max_right C B)).trans (lower st (by omega) bounded)


/-- For fixed c and K, the large prime divisors of F are bounded in number by the
primes above K that are 31 modulo 32. The bound applies to every F satisfying this
single divisibility, including values other than binary seeds. -/
theorem exceptional_tail (c K : ℕ) (hc : 0 < c) :
    ∃ B : ℕ, ∀ (F : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      F * (∏ p ∈ S, ordCompl[2] (1+p)) ∣ c * ∏ p ∈ S, p →
      (F.primeFactors.filter (fun p => B < p)).card ≤
        (S.filter (fun p => K < p ∧ p%32 = 31)).card := by
  classical
  let W := max K 16
  let D := c * primorial W
  have dpos : 0 < D := Nat.mul_pos hc (primorial_pos W)
  obtain ⟨B, result⟩ := uniform_stage (size D) D
  refine ⟨B, ?_⟩
  intro F S prime budget
  let high := S.filter (fun p => W < p)
  let low := S.filter (fun p => ¬ W < p)
  let marked := high.filter (fun p => p%32 = 31)
  let regular := high.filter (fun p => ¬ p%32 = 31)
  have markedIn (p : ℕ) (hp : p ∈ marked) : p ∈ S ∧ W < p ∧ p%32 = 31 := by
    obtain ⟨hhi,hr⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hhi).1,(Finset.mem_filter.mp hhi).2,hr⟩
  have regularIn (p : ℕ) (hp : p ∈ regular) : p ∈ S ∧ W < p ∧ p%32 ≠ 31 := by
    obtain ⟨hhi,hr⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hhi).1,(Finset.mem_filter.mp hhi).2,hr⟩
  have loSub : low ⊆ (Finset.range (W+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hs,lim⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime p hs⟩
  have smallSupply : supply low ∣ primorial W :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) loSub
  have bs : supply high * supply low = supply S := Finset.prod_filter_mul_prod_filter_not S _ _
  have hs : supply marked * supply regular = supply high :=
    Finset.prod_filter_mul_prod_filter_not high _ _
  have pay : F*demand regular ∣ c*supply S :=
    (Nat.mul_dvd_mul_left F (Finset.prod_dvd_prod_of_subset regular S key
      (fun p hp => (regularIn p hp).1))).trans budget
  have ledger : Ledger F D marked regular := by
    refine ⟨dpos, fun p hp => prime p (markedIn p hp).1, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hS,hW,hr⟩ := regularIn p hp
      exact ⟨prime p hS, lt_of_le_of_lt (Nat.le_max_right _ _) hW,hr⟩
    · exact Finset.disjoint_left.mpr fun p hm hr => (regularIn p hr).2.2 (markedIn p hm).2.2
    · rw [← bs, ← hs] at pay
      apply pay.trans
      obtain ⟨z,hz⟩ := smallSupply
      refine ⟨z,?_⟩
      dsimp only [D]
      rw [hz]
      ac_rfl
  have bound := result ledger (Nat.le_refl _) (fun q hq => Nat.le_of_dvd dpos (Nat.dvd_of_mem_primeFactors hq))
  apply bound.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hS,hW,hr⟩ := markedIn p hp
  exact Finset.mem_filter.mpr ⟨hS,lt_of_le_of_lt (Nat.le_max_left _ _) hW,hr⟩

end OMA.Erdos1052PrimeTails

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R2.H1 := by
  intro c hc powerful
  obtain ⟨B, bound⟩ := OMA.Erdos1052PrimeTails.exceptional_tail c 15 hc.pos
  refine ⟨B, ?_⟩
  intro a S b u large size interval prime balance gcd budget shifts seeds exponent ordinary count
  have empty : S.filter (fun q => 15 < q ∧ q % 32 = 31) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hS, hlarge, hres⟩ := Finset.mem_filter.mp hp
    exact (ordinary p hS hlarge).1 hres
  have h := bound (2^a+1) S (fun p hp => (prime p hp).1) budget
  rw [empty, Finset.card_empty] at h
  omega
