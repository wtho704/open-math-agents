import ExceptionalPrimeTails

/-!
# Enumerating finite prime supports

Given an odd-prime support T, let d be c times its product divided by the
product of the odd parts of its prime successors. The next supporting prime
r must exceed T and its odd successor part must divide d. Conversely these
conditions suffice. Every admissible support has a unique increasing order,
and the previously proved finiteness theorem makes this enumeration finite.
-/

namespace OMA.Erdos1052PrimeTails.Enumeration

open scoped BigOperators

abbrev oddSucc (p : ℕ) := ordCompl[2] (1+p)
abbrev cost (S : Finset ℕ) := ∏ p ∈ S, oddSucc p
abbrev available (c : ℕ) (S : Finset ℕ) := c * ∏ p ∈ S, p

def Admissible (c K : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime ∧ 2<p) ∧ cost S ∣ available c S ∧ ∀ p ∈ S, p%32=31 → p≤K

private theorem oddSucc_lt {p : ℕ} (prime : p.Prime) (g : 2<p) : oddSucc p < p := by
  have hp := prime.odd_of_ne_two (by omega)
  have hd : 2 ∣ 1+p := by obtain ⟨u,hu⟩ := hp; omega
  have ex := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p ≠ 0) hd
  have h := Nat.mul_le_mul_right (oddSucc p) (Nat.pow_le_pow_right (by decide : 0<2) ex)
  change 2*oddSucc p ≤ 2^(1+p).factorization 2*oddSucc p at h
  have eq : 2^(1+p).factorization 2*oddSucc p = 1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
  omega

/-- Removing the largest prime r cancels its factor on the supply side only. -/
theorem extension_budget (c r : ℕ) (S : Finset ℕ)
    (prime : r.Prime) (hr : 2<r) (hS : ∀ p ∈ S, p.Prime ∧ 2<p)
    (gt : ∀ p ∈ S, p<r) :
    cost (insert r S) ∣ available c (insert r S) ↔
    cost S ∣ available c S ∧ oddSucc r ∣ available c S / cost S := by
  classical
  have fresh : r∉S := fun h => (gt r h).false
  have cop : r.Coprime (cost (insert r S)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply prime.coprime_iff_not_dvd.mpr
    apply Nat.not_dvd_of_pos_of_lt (Nat.ordCompl_pos _ (by omega : 1+p≠0))
    rcases Finset.mem_insert.mp hp with e|h
    · subst p; exact oddSucc_lt prime hr
    · exact (oddSucc_lt (hS p h).1 (hS p h).2).trans (gt p h)
  have ex : available c (insert r S)=available c S*r := by
    simp only [available, Finset.prod_insert fresh]; ac_rfl
  have eq : cost (insert r S)=oddSucc r*cost S := by simp [cost,fresh]
  constructor
  · intro d
    rw [ex] at d
    have can := cop.symm.dvd_of_dvd_mul_right d
    rw [eq] at can
    have sub : cost S ∣ available c S := (dvd_mul_left _ _).trans can
    exact ⟨sub,(Nat.dvd_div_iff_mul_dvd sub).mpr (by rwa [Nat.mul_comm])⟩
  · rintro ⟨sub,div⟩
    rw [ex,eq]
    rw [Nat.mul_comm (oddSucc r) (cost S)]
    exact ((Nat.dvd_div_iff_mul_dvd sub).mp div).trans (dvd_mul_right _ _)

/-- For odd primes outside the exceptional residue class the only possible
multipliers of the odd successor part are 2, 4, 8 and 16. -/
theorem four_choices {p : ℕ} (hp : p.Prime) (large : 2<p) (hm : p%32≠31) :
    ∃ j ∈ Finset.Icc 1 4, 1+p = 2^j * oddSucc p := by
  have oddp := hp.odd_of_ne_two (by omega)
  have evenp : 2 ∣ 1+p := by obtain ⟨z,hz⟩ := oddp; omega
  have one := Nat.prime_two.factorization_pos_of_dvd (by omega : 1+p≠0) evenp
  have four : (1+p).factorization 2 ≤ 4 := by
    by_contra! big
    have h : 2^5 ∣ 1+p := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr big
    change 32 ∣ 1+p at h
    omega
  exact ⟨(1+p).factorization 2,Finset.mem_Icc.mpr ⟨one,four⟩,
    (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm⟩

/-- Vertices of the search tree, obtained by appending strictly larger primes. -/
inductive Generated (c K : ℕ) : Finset ℕ → Prop
  | empty : Generated c K ∅
  | extend {S : Finset ℕ} {r : ℕ} (prev : Generated c K S)
      (prime : r.Prime) (large : 2<r) (gt : ∀ p ∈ S, p<r)
      (cap : r%32=31 → r≤K) (divide : oddSucc r ∣ available c S / cost S) :
      Generated c K (insert r S)

theorem generated_iff (c K : ℕ) (S : Finset ℕ) : Generated c K S ↔ Admissible c K S := by
  classical
  constructor
  · intro gen
    induction gen with
    | empty => simp [Admissible,cost,available]
    | @extend T r prev hr large gt cap divide ih =>
      obtain ⟨old,div,hcap⟩ := ih
      refine ⟨?_,(extension_budget c r T hr large old gt).mpr ⟨div,divide⟩,?_⟩
      · intro p hp; rcases Finset.mem_insert.mp hp with e|h
        · simpa [e] using And.intro hr large
        · exact old p h
      · intro p hp; rcases Finset.mem_insert.mp hp with e|h
        · simpa [e] using cap
        · exact hcap p h
  · induction S using Finset.induction_on_max with
    | empty => exact fun _ => .empty
    | insert r T gt ih =>
      rintro ⟨pr,budget,cap⟩
      have hr := pr r (Finset.mem_insert_self _ _)
      have old : ∀ p ∈ T, p.Prime ∧ 2<p := fun p hp => pr p (Finset.mem_insert_of_mem hp)
      have smaller := (extension_budget c r T hr.1 hr.2 old gt).mp budget
      have child := ih ⟨old,smaller.1,fun p hp => cap p (Finset.mem_insert_of_mem hp)⟩
      exact .extend child hr.1 hr.2 gt (cap r (Finset.mem_insert_self _ _)) smaller.2

/-- The exhaustive search has finitely many vertices for every positive c and every K. -/
theorem finite_search (c K : ℕ) (hc : 0<c) : {S | Generated c K S}.Finite := by
  apply (OMA.Erdos1052PrimeTails.finite_supports c K hc).subset
  intro S gen
  obtain ⟨pr,bd,cap⟩ := (generated_iff c K S).mp gen
  exact ⟨fun p hp => (pr p hp).1,bd,cap⟩

end OMA.Erdos1052PrimeTails.Enumeration

