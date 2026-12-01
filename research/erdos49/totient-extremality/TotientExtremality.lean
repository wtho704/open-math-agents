import FormalConjectures.ErdosProblems.«49»
import Mathlib.Combinatorics.Hall.Finite

/-!
# Strict totient chains and prime matching

The excess over the prime count grows monotonically. A prime square can
be inserted among the primes whenever the interval from its totient to
the square contains no prime. The insertion observation is related to
Proposition 4.1 of Tao's paper on monotone totient sequences. Here all such
prime squares can be inserted simultaneously. The exact conjecture at each
cutoff is also equivalent to matching every member of each composite chain to
a distinct prime strictly between that member’s totient and the member itself.

Reference https://arxiv.org/abs/2309.02325.
-/

namespace OMA.TotientExtremality

open Finset

private abbrev Admissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ StrictMonoOn Nat.totient (A : Set ℕ)

private theorem admissible_card_le {N : ℕ} {A : Finset ℕ} (hA : Admissible N A) :
    A.card ≤ Erdos49.f N := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro k ⟨B, hB, _, hcard⟩
    exact hcard ▸ Finset.card_le_card hB
  · exact ⟨A, hA.1, hA.2, rfl⟩

private theorem maximum_attained (N : ℕ) :
    ∃ A : Finset ℕ, Admissible N A ∧ A.card = Erdos49.f N := by
  let sizes : Set ℕ := {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k}
  have hFinite : sizes.Finite := (Set.finite_Iic (Finset.Icc 1 N).card).subset (by
    rintro k ⟨A, hA, _, hk⟩
    exact hk ▸ Finset.card_le_card hA)
  have hNonempty : sizes.Nonempty := ⟨0, ∅, by simp,
    fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
  obtain ⟨A, hSub, hMono, hCard⟩ := hNonempty.csSup_mem hFinite
  exact ⟨A, ⟨hSub, hMono⟩, hCard⟩

theorem f_mono : Monotone Erdos49.f := by
  intro m n hmn
  obtain ⟨A, hA, hCard⟩ := maximum_attained m
  have h : Admissible n A := by
    refine ⟨?_, hA.2⟩
    intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA.1 hx)
    exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hmn⟩
  exact hCard ▸ admissible_card_le h

private theorem f_succ_le (n : ℕ) : Erdos49.f (n+1) ≤ Erdos49.f n + 1 := by
  obtain ⟨A, hA, hCard⟩ := maximum_attained (n+1)
  have hSub : Admissible n (A.erase (n+1)) := by
    refine ⟨?_, hA.2.mono (by exact Finset.erase_subset _ _)⟩
    intro x hx
    obtain ⟨hxne, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA.1 hxA)
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hOld := admissible_card_le hSub
  by_cases h : n+1 ∈ A
  · rw [Finset.card_erase_of_mem h] at hOld
    omega
  · rw [Finset.erase_eq_of_notMem h] at hOld
    omega

/-- Adjoining a prime after 2 increases the optimum by exactly one. -/
theorem f_prime_jump {n : ℕ} (hn : 2 ≤ n) (hp : (n+1).Prime) :
    Erdos49.f (n+1) = Erdos49.f n + 1 := by
  obtain ⟨A, hA, hCard⟩ := maximum_attained n
  have hNew : insert (n+1) A ⊆ Finset.Icc 1 (n+1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA.1 hx)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hPhi : ∀ a ∈ A, a.totient < (n+1).totient := by
    intro a ha
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA.1 ha)
    rw [Nat.totient_prime hp]
    by_cases h : a = 1
    · rw [h, Nat.totient_one]
      omega
    · have hlt := Nat.totient_lt a (by omega)
      omega
  have hMono : StrictMonoOn Nat.totient ((insert (n+1) A : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have hle := (Finset.mem_Icc.mp (hNew hy)).2
      omega
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hPhi x hx
      · exact hA.2 hx hy hxy
  have hNe : n+1 ∉ A := fun h => by
    have hle := (Finset.mem_Icc.mp (hA.1 h)).2
    omega
  have hlo := admissible_card_le ⟨hNew, hMono⟩
  rw [Finset.card_insert_of_notMem hNe, hCard] at hlo
  exact le_antisymm (f_succ_le n) hlo

private theorem prime_count_succ (n : ℕ) :
    Nat.primeCounting (n+1) = Nat.primeCounting n + if (n+1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (n+1)

private theorem prime_count_card (N : ℕ) : (Nat.primesLE N).card = Nat.primeCounting N :=
  Nat.primesBelow_card_eq_primeCounting' (N+1)

/-- Keeping all primes gives the prime-counting lower bound. -/
theorem prime_count_le_f (N : ℕ) : Nat.primeCounting N ≤ Erdos49.f N := by
  have hA : Admissible N (Nat.primesLE N) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hN, hprime⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le, hN⟩
    · intro p hp q hq hpq
      have hp' := Nat.prime_of_mem_primesLE hp
      have hq' := Nat.prime_of_mem_primesLE hq
      rw [Nat.totient_prime hp', Nat.totient_prime hq']
      have := hp'.two_le
      omega
  simpa only [prime_count_card] using admissible_card_le hA

/-- A strict excess over the primes cannot disappear at a larger cutoff. -/
theorem excess_mono :
    MonotoneOn (fun n : ℕ => Erdos49.f n - Nat.primeCounting n) (Set.Ici 2) := by
  apply monotoneOn_nat_Ici_of_le_succ
  intro n hn
  change Erdos49.f n - Nat.primeCounting n ≤ Erdos49.f (n+1) - Nat.primeCounting (n+1)
  have hPi := prime_count_succ n
  by_cases hp : (n+1).Prime
  · have hf := f_prime_jump hn hp
    simp only [if_pos hp] at hPi
    omega
  · have hf : Erdos49.f n ≤ Erdos49.f (n+1) := f_mono (Nat.le_succ n)
    simp only [if_neg hp, add_zero] at hPi
    omega

/-- The exact conjecture is equivalent to equality at arbitrarily large cutoffs. -/
theorem maximal_iff_cofinal :
    (∀ n : ℕ, 2 ≤ n → Erdos49.f n = Nat.primeCounting n) ↔
      (∀ m : ℕ, ∃ n ≥ m, Erdos49.f n = Nat.primeCounting n) := by
  constructor
  · intro h m
    exact ⟨max 2 m, le_max_right _ _, h _ (le_max_left _ _)⟩
  · intro h m hm
    obtain ⟨n, hmn, hn⟩ := h m
    have hDiff : Erdos49.f m - Nat.primeCounting m ≤ Erdos49.f n - Nat.primeCounting n :=
      excess_mono hm (hm.trans hmn) hmn
    have hLow := prime_count_le_f m
    omega

private theorem phi_square {p : ℕ} (hp : p.Prime) :
    (p^2).totient = p * (p-1) := by
  simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1

private theorem phi_square_sub {p : ℕ} (hp : p.Prime) :
    (p^2).totient = p^2 - p := by
  rw [phi_square hp, Nat.mul_sub_left_distrib, pow_two, mul_one]

/-- Each prime square with a missing prime interval supplies one additional member
of a strictly increasing totient chain. All the insertions can be made together. -/
theorem prime_square_excess (N : ℕ) (S : Finset ℕ)
    (hPrime : ∀ p ∈ S, p.Prime) (hBound : ∀ p ∈ S, p^2 ≤ N)
    (hMissing : ∀ p ∈ S, ∀ q : ℕ, q.Prime → p^2-p < q → p^2 ≤ q) :
    Nat.primeCounting N + S.card ≤ Erdos49.f N := by
  let squares := S.image (fun p => p^2)
  let A := Nat.primesLE N ∪ squares
  have hA : Admissible N A := by
    constructor
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨hN, hpr⟩ := Nat.mem_primesLE.mp ha
        exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hN⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (hPrime p hp).pos, hBound p hp⟩
    · intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · rw [Nat.totient_prime (Nat.prime_of_mem_primesLE ha),
          Nat.totient_prime (Nat.prime_of_mem_primesLE hb)]
        have := Nat.two_le_of_mem_primesLE ha
        omega
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        have ha' := Nat.prime_of_mem_primesLE ha
        have hprior : a ≤ p^2-p := by
          by_contra! h
          exact (not_le_of_gt hab) (hMissing p hp a ha' h)
        rw [Nat.totient_prime ha', phi_square_sub (hPrime p hp)]
        have := ha'.two_le
        omega
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        have hprime := hPrime p hp
        rw [phi_square_sub hprime, Nat.totient_prime (Nat.prime_of_mem_primesLE hb)]
        exact (Nat.sub_lt (pow_pos hprime.pos _) hprime.pos).trans_le (by omega)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
        have hpq : p < q := lt_of_not_ge fun h => (not_le_of_gt hab) (Nat.pow_le_pow_left h _)
        rw [phi_square (hPrime p hp), phi_square (hPrime q hq)]
        have hpos : 0 < p-1 := by have := (hPrime p hp).two_le; omega
        calc
          p * (p-1) < q * (p-1) := Nat.mul_lt_mul_of_pos_right hpq hpos
          _ ≤ q * (q-1) := Nat.mul_le_mul_left q (by omega)
  have hDisjoint : Disjoint (Nat.primesLE N) squares := by
    rw [Finset.disjoint_left]
    intro a ha hSq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hSq
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (Nat.prime_of_mem_primesLE ha)
  have hSqCard : squares.card = S.card := by
    apply Finset.card_image_of_injOn
    intro p _ q _ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne h
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne h.symm
  have hCard : A.card = Nat.primeCounting N + S.card := by
    change ((Nat.primesLE N) ∪ squares).card = _
    rw [Finset.card_union_of_disjoint hDisjoint, prime_count_card, hSqCard]
  simpa only [hCard] using admissible_card_le hA

/-- Exact extremality of the primes would force a prime between p²−p and p²
for each prime p. -/
theorem prime_below_square_of_maximal
    (hMax : ∀ N : ℕ, 2 ≤ N → Erdos49.f N = Nat.primeCounting N)
    {p : ℕ} (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ p^2-p < q ∧ q < p^2 := by
  by_contra hNone
  have hMissing (q : ℕ) (hq : q.Prime) (hLo : p^2-p < q) : p^2 ≤ q := by
    by_contra! hLt
    exact hNone ⟨q, hq, hLo, hLt⟩
  have hExtra := prime_square_excess (p^2) {p}
    (fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hp)
    (fun q hq => by rw [Finset.mem_singleton.mp hq])
    (fun q hq => by simpa only [Finset.mem_singleton.mp hq] using hMissing)
  have hSquare : 2 ≤ p^2 := (by decide : 2 ≤ (2 : ℕ)^2).trans (Nat.pow_le_pow_left hp.two_le 2)
  rw [Finset.card_singleton, hMax _ hSquare] at hExtra
  omega

/-- Infinitely many missing prime-square intervals force the excess to diverge. -/
theorem excess_tendsto_of_infinite_square_gaps
    (hInfinite : {p : ℕ | p.Prime ∧
      ∀ q : ℕ, q.Prime → p^2-p < q → p^2 ≤ q}.Infinite) :
    Filter.Tendsto (fun n : ℕ => Erdos49.f n - Nat.primeCounting n) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun k => ?_
  obtain ⟨S, hSubset, hCard⟩ := hInfinite.exists_subset_card_eq k
  refine Filter.eventually_atTop.2 ⟨S.sup (fun p => p^2), ?_⟩
  intro N hN
  have hLow := prime_square_excess N S (fun p hp => (hSubset hp).1)
    (fun p hp => (Finset.le_sup (f := fun a => a^2) hp).trans hN)
    (fun p hp => (hSubset hp).2)
  omega

/-- Primes that cannot occur alongside some member of C in a strict totient chain. -/
def conflictingPrimes (N : ℕ) (C : Finset ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p => ∃ n ∈ C, n.totient < p ∧ p < n)

private theorem conflictingPrimes_subset (N : ℕ) (C : Finset ℕ) :
    conflictingPrimes N C ⊆ Nat.primesLE N :=
  Finset.filter_subset _ _

private theorem maximum_attained_from_two {N : ℕ} (hN : 2 ≤ N) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 2 N ∧ StrictMonoOn Nat.totient (B : Set ℕ) ∧
      B.card = Erdos49.f N := by
  obtain ⟨A, hA, hCard⟩ := maximum_attained N
  let B := A.image (max 2)
  have hPhi (n : ℕ) (hn : n ∈ A) : (max 2 n).totient = n.totient := by
    have hLo := (Finset.mem_Icc.mp (hA.1 hn)).1
    by_cases h2 : 2 ≤ n
    · rw [max_eq_right h2]
    · obtain rfl : n = 1 := by omega
      decide
  refine ⟨B, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le hN (Finset.mem_Icc.mp (hA.1 hm)).2⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a < b := lt_of_not_ge fun h => (not_le_of_gt hxy) (max_le_max_left 2 h)
    simpa only [hPhi _ ha, hPhi _ hb] using hA.2 ha hb hab
  · rw [← hCard]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    apply hA.2.injOn ha hb
    rw [← hPhi a ha, ← hPhi b hb, hab]

/-- A composite chain can be used together with all primes outside its conflicting intervals. -/
theorem composite_chain_lower {N : ℕ} {C : Finset ℕ}
    (hRange : C ⊆ Finset.Icc 2 N) (hComposite : ∀ n ∈ C, ¬ n.Prime)
    (hMono : StrictMonoOn Nat.totient (C : Set ℕ)) :
    Nat.primeCounting N + C.card ≤ Erdos49.f N + (conflictingPrimes N C).card := by
  let P := Nat.primesLE N \ conflictingPrimes N C
  have hP (p : ℕ) (hp : p ∈ P) : p ≤ N ∧ p.Prime :=
    Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  have hC (n : ℕ) (hn : n ∈ C) : 2 ≤ n ∧ n ≤ N :=
    Finset.mem_Icc.mp (hRange hn)
  have hSubset : C ∪ P ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · exact Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (hC _ hn).1, (hC _ hn).2⟩
    · exact Finset.mem_Icc.mpr ⟨(hP _ hn).2.one_lt.le, (hP _ hn).1⟩
  have hStrict : StrictMonoOn Nat.totient ((C ∪ P : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hMono ha hb hab
    · rw [Nat.totient_prime (hP _ hb).2]
      have ht := Nat.totient_lt a (by have := (hC _ ha).1; omega)
      omega
    · rw [Nat.totient_prime (hP _ ha).2]
      have hn : ¬ b.totient < a := fun h =>
        (Finset.mem_sdiff.mp ha).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, b, hb, h, hab⟩)
      have := (hP _ ha).2.two_le
      omega
    · rw [Nat.totient_prime (hP _ ha).2, Nat.totient_prime (hP _ hb).2]
      have := (hP _ ha).2.two_le
      omega
  have hDisjoint : Disjoint C P :=
    Finset.disjoint_left.mpr fun n hn hp => hComposite n hn (hP n hp).2
  have hCards : P.card + (conflictingPrimes N C).card = Nat.primeCounting N :=
    (Finset.card_sdiff_add_card_eq_card (conflictingPrimes_subset N C)).trans (prime_count_card N)
  have hLower := admissible_card_le ⟨hSubset, hStrict⟩
  rw [Finset.card_union_of_disjoint hDisjoint] at hLower
  omega

/-- The primes are maximal at N exactly when every composite chain conflicts with
at least as many primes as it contains members. -/
theorem maximal_iff_composite_chain_control {N : ℕ} (hN : 2 ≤ N) :
    Erdos49.f N = Nat.primeCounting N ↔
      ∀ C : Finset ℕ, C ⊆ Finset.Icc 2 N → (∀ n ∈ C, ¬ n.Prime) →
        StrictMonoOn Nat.totient (C : Set ℕ) → C.card ≤ (conflictingPrimes N C).card := by
  constructor
  · intro h C hC hComposite hMono
    have hBound := composite_chain_lower hC hComposite hMono
    omega
  · intro h
    obtain ⟨B, hB, hMono, hCard⟩ := maximum_attained_from_two hN
    let P := B.filter Nat.Prime
    let C := B.filter (fun n => ¬ n.Prime)
    have hC : C ⊆ B := Finset.filter_subset _ _
    have hBad := h C (hC.trans hB) (fun n hn => (Finset.mem_filter.mp hn).2)
      (hMono.mono hC)
    have hPrimes : P ⊆ Nat.primesLE N \ conflictingPrimes N C := by
      intro p hp
      obtain ⟨hpB, hpPrime⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp (hB hpB)).2, hpPrime⟩, ?_⟩
      intro hpBad
      obtain ⟨_, n, hn, hlt, hpn⟩ := Finset.mem_filter.mp hpBad
      have ht := hMono hpB (hC hn) hpn
      rw [Nat.totient_prime hpPrime] at ht
      omega
    have hPairs := Finset.card_le_card hPrimes
    have hCards := Finset.card_sdiff_add_card_eq_card (conflictingPrimes_subset N C)
    rw [prime_count_card] at hCards
    have hPartition : P.card + C.card = B.card :=
      Finset.card_filter_add_card_filter_not (s := B) Nat.Prime
    have hLow := prime_count_le_f N
    omega

/-- Maximality is equivalent to assigning each member n of every composite chain
a distinct prime strictly between its totient and n. -/
theorem maximal_iff_prime_matching {N : ℕ} (hN : 2 ≤ N) :
    Erdos49.f N = Nat.primeCounting N ↔
      ∀ C : Finset ℕ, C ⊆ Finset.Icc 2 N → (∀ n ∈ C, ¬ n.Prime) →
        StrictMonoOn Nat.totient (C : Set ℕ) →
          ∃ m : C → ℕ, Function.Injective m ∧
            ∀ n : C, (m n).Prime ∧ n.val.totient < m n ∧ m n < n.val := by
  rw [maximal_iff_composite_chain_control hN]
  constructor
  · intro h C hC hComposite hMono
    let options (n : C) :=
      (Nat.primesLE N).filter (fun p => n.val.totient < p ∧ p < n.val)
    have hAll (s : Finset C) : s.card ≤ (s.biUnion options).card := by
      let D := s.image Subtype.val
      have hDC : D ⊆ C := by
        intro n hn
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
        exact i.property
      have hOptions : s.biUnion options = conflictingPrimes N D := by
        ext p
        simp only [Finset.mem_biUnion, options, conflictingPrimes, Finset.mem_filter,
          D, Finset.mem_image]
        constructor
        · rintro ⟨n, hn, hp, hBelow, hAbove⟩
          exact ⟨hp, n, ⟨n, hn, rfl⟩, hBelow, hAbove⟩
        · rintro ⟨hp, _, ⟨n, hn, rfl⟩, hBelow, hAbove⟩
          exact ⟨n, hn, hp, hBelow, hAbove⟩
      have hBound := h D (hDC.trans hC) (fun n hn => hComposite n (hDC hn)) (hMono.mono hDC)
      rw [← hOptions] at hBound
      simpa only [D, Finset.card_image_of_injective _ Subtype.val_injective] using hBound
    obtain ⟨m, hInj, hMem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hAll
    exact ⟨m, hInj, fun n => ⟨Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (hMem n)).1,
      (Finset.mem_filter.mp (hMem n)).2⟩⟩
  · intro h C hC hComposite hMono
    obtain ⟨m, hInj, hm⟩ := h C hC hComposite hMono
    have hBound : (Finset.univ : Finset C).card ≤ (conflictingPrimes N C).card := by
      apply Finset.card_le_card_of_injOn m
      · intro n _
        obtain ⟨hPrime, hBelow, hAbove⟩ := hm n
        have hN' := (Finset.mem_Icc.mp (hC n.property)).2
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hAbove.le.trans hN', hPrime⟩,
          n, n.property, hBelow, hAbove⟩
      · exact hInj.injOn
    simpa using hBound

/-
## Finite extremality

The certificate covers the integers up to the cutoff by buckets ordered by
increasing index and nonincreasing totient. A strict totient chain can use at
most one integer from each bucket. The kernel checks the coverage via bit
masks and the order via the totient product formula.
-/

private theorem only_one_in_bucket {A : Finset ℕ}
    (hA : StrictMonoOn Nat.totient (A : Set ℕ)) :
    ∀ (c : List ℕ), c.Pairwise (fun a b => a < b ∧ b.totient ≤ a.totient) →
      ∀ a ∈ c, a ∈ A → ∀ b ∈ c, b ∈ A → a = b := by
  intro c
  induction c with
  | nil => simp
  | cons x c ih =>
    intro hp a ha haA b hb hbA
    obtain ⟨hx, hc⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with haHead | haTail
    · subst a
      rcases List.mem_cons.mp hb with hbHead | hbTail
      · exact hbHead.symm
      · have hxb := hx b hbTail
        exact (not_lt_of_ge hxb.2 (hA haA hbA hxb.1)).elim
    · rcases List.mem_cons.mp hb with hbHead | hbTail
      · subst b
        have hxa := hx a haTail
        exact (not_lt_of_ge hxa.2 (hA hbA haA hxa.1)).elim
      · exact ih hc a haTail haA b hbTail hbA

private theorem bound_by_cover (N : ℕ) (C : List (List ℕ))
    (hCover : ∀ n ∈ Finset.Icc 1 N, n ∈ C.flatten)
    (hOrder : ∀ c ∈ C, c.Pairwise (fun a b => a < b ∧ b.totient ≤ a.totient)) :
    Erdos49.f N ≤ C.length := by
  classical
  obtain ⟨A, hA, hCard⟩ := maximum_attained N
  have opt (n : ℕ) (hn : n ∈ A) : ∃ c, c ∈ C.toFinset ∧ n ∈ c := by
    obtain ⟨c, hc, hnC⟩ := List.mem_flatten.mp (hCover n (hA.1 hn))
    exact ⟨c, List.mem_toFinset.mpr hc, hnC⟩
  let pick (n : ℕ) : List ℕ := if hn : n ∈ A then (opt n hn).choose else []
  have pick_spec (n : ℕ) (hn : n ∈ A) : pick n ∈ C.toFinset ∧ n ∈ pick n := by
    simpa only [pick, dif_pos hn] using (opt n hn).choose_spec
  have hSize : A.card ≤ C.toFinset.card := by
    apply Finset.card_le_card_of_injOn pick
    · exact fun a ha => (pick_spec a ha).1
    · intro a ha b hb h
      have haPick := pick_spec a ha
      have hbPick := pick_spec b hb
      exact only_one_in_bucket hA.2 (pick a)
        (hOrder _ (List.mem_toFinset.mp haPick.1)) a haPick.2 ha b (h.symm ▸ hbPick.2) hb
  exact hCard ▸ hSize.trans (List.toFinset_card_le C)

private def fastPhi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)

private def checkBucket (bucket : List ℕ) : Bool :=
  decide (bucket.IsChain (fun a b => a < b ∧ fastPhi b ≤ fastPhi a))

private theorem checkBucket_correct (bucket : List ℕ) (h : checkBucket bucket = true) :
    bucket.Pairwise (fun a b => a < b ∧ b.totient ≤ a.totient) := by
  let R (a b : ℕ) := a < b ∧ fastPhi b ≤ fastPhi a
  have : Trans R R R :=
    ⟨fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩
  have hChain : bucket.IsChain R := of_decide_eq_true h
  simpa [R, fastPhi, ← Nat.totient_eq_div_primeFactors_mul] using hChain.pairwise

/-- A bit at index n certifies that n appears in the list. -/
private def indexMask : List ℕ → ℕ
  | [] => 0
  | n :: ns => 2^n ||| indexMask ns

private theorem indexMask_spec (ns : List ℕ) (i : ℕ) :
    (indexMask ns).testBit i = true ↔ i ∈ ns := by
  induction ns with
  | nil => simp [indexMask]
  | cons n ns ih =>
    simp only [indexMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def coverMask : List (List ℕ) → ℕ
  | [] => 0
  | bucket :: buckets => indexMask bucket ||| coverMask buckets

private theorem coverMask_spec (C : List (List ℕ)) (i : ℕ) :
    (coverMask C).testBit i = true ↔ i ∈ C.flatten := by
  induction C with
  | nil => simp [coverMask]
  | cons bucket C ih =>
    simp [coverMask, Nat.testBit_or, indexMask_spec, ih]

private theorem coverMask_append (C D : List (List ℕ)) :
    coverMask (C ++ D) = coverMask C ||| coverMask D := by
  induction C with
  | nil => simp [coverMask]
  | cons c C ih => simp [coverMask, ih, Nat.or_assoc]

private theorem certified_cover (N : ℕ) (C : List (List ℕ))
    (hMask : coverMask C = (2^N - 1) <<< 1)
    (hOrder : C.all checkBucket = true) :
    Erdos49.f N ≤ C.length := by
  apply bound_by_cover N C
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hBit : (coverMask C).testBit n = true := by
      simp [hMask, Nat.testBit_shiftLeft, hn'.1, show n-1 < N by omega]
    exact (coverMask_spec _ _).mp hBit
  · intro c hc
    exact checkBucket_correct c (List.all_eq_true.mp hOrder c hc)

/-- Test primality by trial division with a known upper bound on the square root. -/
private def trialPrime (r n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range' 2 (r-1)).all (fun d => decide (n ≤ d) || decide (n % d ≠ 0))

private theorem trialPrime_spec {r n : ℕ} (hr : n.sqrt ≤ r) :
    trialPrime r n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn, hSmall⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun d hd hs => ?_⟩
    have hMem : d ∈ List.range' 2 (r-1) :=
      List.mem_range'_1.mpr ⟨hd, by have := hs.trans hr; omega⟩
    have hLt : d < n := hs.trans_lt (Nat.sqrt_lt_self (by omega))
    exact fun hDvd => (hSmall d hMem).resolve_left hLt.not_ge (Nat.mod_eq_zero_of_dvd hDvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => or_iff_not_imp_left.mpr fun hGt hZero => ?_⟩
    have hLo := (List.mem_range'_1.mp hd).1
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hZero) with h | h
    · omega
    · exact hGt h.ge

private theorem count_block_trial (r a b : ℕ) (hb : a+b ≤ (r+1)^2) :
    Nat.count (fun n => (a+n).Prime) b =
      (List.range b).countP (fun n => trialPrime r (a+n)) := by
  unfold Nat.count
  apply List.countP_congr
  intro i hi
  have hSqrt : (a+i).sqrt ≤ r := Nat.le_of_lt_succ
    (Nat.sqrt_lt'.mpr ((Nat.add_lt_add_left (List.mem_range.mp hi) a).trans_le hb))
  simpa only [decide_eq_true_eq] using (trialPrime_spec hSqrt).symm

private def buckets_0 : List (List ℕ) := [
  [1, 2],
  [3, 4, 6],
  [5, 8, 10, 12],
  [7, 9, 14, 18],
  [11, 15, 16, 20, 24, 30],
  [13, 21, 22],
  [17, 26, 28, 36, 42],
  [19, 27, 32, 34, 40, 48, 60],
  [23, 25, 33, 38, 54],
  [29, 35, 39, 44, 50, 66],
  [31, 45, 46],
  [37, 51, 52, 56, 70, 72, 78, 84, 90],
  [41, 55, 57, 58],
  [43, 49, 62],
  [47, 63, 64, 68, 80, 96, 102, 120],
  [53, 65, 69, 74, 76, 108, 114, 126],
  [59, 75, 82, 88, 100, 110, 132, 150],
  [61, 77, 81, 86, 98],
  [67, 85, 87, 92, 138],
  [71, 93, 94],
  [73, 91, 95, 99, 104, 105, 112, 130, 140, 144, 156, 168, 180, 210],
  [79, 106],
  [83, 111, 116, 162],
  [89, 115, 117, 118, 174],
  [97, 119, 122, 124, 154, 186, 198],
  [101, 123, 128, 136, 160, 170, 192, 204, 240],
  [103, 125, 129, 134],
  [107, 135, 142],
  [109, 133, 141, 146, 148, 152, 182, 190, 216, 222, 228, 234, 252, 270],
  [113, 121, 147, 158],
  [127, 143, 145, 153, 164, 165, 176, 200, 220, 246, 264, 300, 330],
  [131, 155, 159, 166]
]

private theorem cover_0 : coverMask buckets_0 = 0x4000000100000004100104104105104114144514575df5ff5fffffffffffffffffffffffffffffffffe := by
  decide +kernel

private theorem order_0 : buckets_0.all checkBucket = true := by
  decide +kernel

private def buckets_1 : List (List ℕ) := [
  [137, 161, 171, 172, 196, 258, 294],
  [139, 175, 177, 178, 184, 230, 276],
  [149, 183, 188, 282],
  [151, 185, 189, 194, 195, 208, 224, 238, 260, 280, 288, 306, 312, 336, 360, 390, 420],
  [157, 169, 201, 202, 250],
  [163, 187, 205, 206],
  [167, 207, 212, 318],
  [173, 203, 213, 214],
  [179, 215, 218, 266, 324, 342, 378],
  [181, 209, 217, 219, 225, 226, 232, 242],
  [191, 231, 236, 290, 348],
  [193, 221, 235, 237, 244, 248, 286, 308, 310, 350, 354],
  [197, 243, 254, 366, 372, 396, 450, 462],
  [199, 245, 249, 255, 256, 272, 320, 340, 384, 408, 480, 510],
  [211, 261, 262],
  [223, 247, 259, 265, 267, 268, 322, 402, 414],
  [227, 253, 273, 274],
  [229, 275, 278],
  [233, 279, 284, 426],
  [239, 285, 292, 296, 304, 315, 364, 370, 380, 432, 438, 444, 456, 468, 504, 540, 546, 570, 630],
  [241, 287, 291, 297, 298],
  [251, 295, 302],
  [257, 301, 303, 314, 316, 338, 474],
  [263, 305, 309, 326, 328, 352, 374, 400, 410, 440, 492, 528, 600, 660],
  [269, 299, 321, 332, 486],
  [271, 325, 327, 333, 334, 498],
  [277, 289, 335, 339, 344, 392, 406, 430, 490, 516, 522, 588],
  [281, 319, 329, 345, 346],
  [283, 351, 356, 368, 460, 534, 552, 690],
  [293, 323, 355, 357, 358],
  [307, 341, 343, 362, 418, 434, 558, 594],
  [311, 363, 375, 376, 470, 564]
]

private theorem cover_1 : coverMask buckets_1 = 0x4000000100000004000000104100004104104104104104104144104505104114544144545114115d55d7dd7fdf3ffddffefffffffbeffefbefbefaefbeebebbaeba8a20a00a0000000000000000000000000000000000 := by
  decide +kernel

private theorem order_1 : buckets_1.all checkBucket = true := by
  decide +kernel

private def buckets_2 : List (List ℕ) := [
  [313, 365, 369, 382],
  [317, 371, 381, 385, 386, 388, 416, 442, 448, 476, 520, 560, 576, 582, 612, 624, 672, 714, 720, 780, 840],
  [331, 387, 394],
  [337, 377, 393, 398],
  [347, 361, 395, 399, 404, 500, 550, 606, 750],
  [349, 405, 412, 618],
  [353, 391, 411, 422, 424, 530, 636],
  [359, 413, 415, 417, 423, 428, 642],
  [367, 403, 407, 425, 429, 435, 436, 494, 518, 532, 648, 654, 666, 684, 702, 756, 798, 810],
  [373, 427, 441, 446, 484, 506, 726],
  [379, 445, 447, 452, 464, 580, 678, 696, 870],
  [383, 453, 454],
  [389, 455, 458],
  [397, 437, 459, 465, 466, 472, 590, 708],
  [401, 451, 469, 471, 477, 478],
  [409, 475, 482, 488, 495, 496, 525, 572, 574, 610, 616, 620, 650, 700, 732, 738, 744, 770, 792, 858, 900, 924, 930, 990, 1050],
  [419, 483, 502],
  [421, 473, 485, 489, 507, 508, 602, 762, 774, 882],
  [431, 497, 501, 512, 514, 544, 640, 680, 768, 816, 960, 1020],
  [433, 481, 505, 513, 524, 786],
  [439, 511, 515, 519, 526],
  [443, 531, 536, 598, 644, 670, 804, 828, 966],
  [449, 493, 535, 537, 538],
  [457, 539, 542],
  [461, 517, 543, 548, 578, 822],
  [463, 545, 549, 554, 556, 658, 834, 846],
  [467, 555, 562, 568, 638, 710, 852],
  [479, 553, 561, 566],
  [487, 527, 533, 565, 567, 584, 585, 592, 608, 646, 728, 730, 740, 760, 864, 876, 888, 910, 912, 918, 936, 1008, 1080, 1092, 1110, 1140, 1170, 1260],
  [491, 573, 586],
  [499, 575, 579, 595, 596, 686],
  [503, 581, 591, 604, 682, 894]
]

private theorem cover_2 : coverMask buckets_2 = 0x100000000000000000000004000000100000004000100100000004000000100100004000004100000104104140104104104104104104104104104104104505104114154104505100554144044555500115155459c77df1e71e73cfbcf1ef9efbebbefbafaefbeebabbebbabaeebeea2aa2822802080022000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_2 : buckets_2.all checkBucket = true := by
  decide +kernel

private def buckets_3 : List (List ℕ) := [
  [509, 529, 551, 559, 597, 603, 609, 614, 906],
  [521, 583, 605, 615, 622],
  [523, 621, 626, 628, 632, 676, 742, 790, 942, 948, 954, 1014],
  [541, 589, 623, 625, 627, 634],
  [547, 633, 639, 645, 652, 656, 704, 748, 800, 820, 850, 880, 984, 1056, 1122, 1200, 1230, 1320],
  [557, 611, 635, 637, 651, 662, 664, 830, 972, 978, 1026, 1134],
  [563, 655, 657, 663, 668, 996],
  [569, 665, 674, 688, 735, 754, 784, 812, 860, 980, 1002],
  [571, 669, 675, 692, 722, 1032, 1044, 1176, 1218, 1290, 1470],
  [577, 629, 679, 681, 693, 694, 1038],
  [587, 649, 685, 687, 698, 826, 1062],
  [593, 695, 699, 705, 706, 712, 736, 782, 890, 920, 1068, 1104, 1380],
  [599, 711, 716, 1074],
  [601, 671, 707, 715, 717, 718],
  [607, 723, 724, 806, 814, 836, 854, 868, 950, 1086, 1098, 1116, 1188, 1254, 1302, 1350, 1386],
  [613, 721, 725, 729, 734],
  [617, 667, 741, 746, 752, 940, 1128, 1410],
  [619, 745, 747, 758],
  [631, 689, 753, 759, 764, 1146],
  [641, 697, 749, 755, 765, 766],
  [643, 771, 772, 776, 832, 884, 896, 952, 970, 1040, 1120, 1152, 1158, 1164, 1190, 1224, 1248, 1326, 1344, 1428, 1440, 1530, 1560, 1680],
  [647, 775, 777, 778],
  [653, 703, 763, 783, 788, 1182],
  [659, 785, 789, 794, 796, 874, 938, 1194, 1206, 1242],
  [661, 713, 737, 795, 802, 808, 825, 902, 1000, 1010, 1100, 1212, 1500, 1650],
  [673, 731, 791, 801, 805, 818, 824, 1030, 1236],
  [677, 807, 819, 838, 848, 1060, 1272, 1590],
  [683, 813, 837, 842, 844, 946, 994, 1078, 1266, 1278],
  [691, 815, 831, 855, 856, 1070, 1284],
  [701, 767, 833, 835, 843, 861, 862],
  [709, 781, 845, 849, 866, 872, 945, 962, 988, 1022, 1036, 1064, 1090, 1296, 1308, 1314, 1330, 1332, 1368, 1404, 1482, 1512, 1554, 1596, 1620, 1638, 1710, 1890],
  [719, 847, 867, 878]
]

private theorem cover_3 : coverMask buckets_3 = 0x4000000000000000000000000000000000000000000004000000100000004004000100000104000000104000004000100100004004000000100100004100004100100004100144104104104104104004104104104104104504100104104004105100114044044515100115144404405141114140405565400010004410411451c71c7bc7bc71cf1e71cf3e798f8cf3e63ca3efbafaefbaabebbebbaaaafbeeaeaaaa228820a08a08820020a0020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_3 : buckets_3.all checkBucket = true := by
  decide +kernel

private def buckets_4 : List (List ℕ) := [
  [727, 779, 793, 803, 865, 873, 885, 886, 968, 1012, 1150, 1210, 1452, 1518],
  [733, 875, 879, 891, 892, 1338],
  [739, 799, 895, 897, 898, 904, 928, 986, 1130, 1160, 1356, 1392, 1740],
  [743, 903, 908, 1362],
  [751, 905, 909, 914, 916, 1374],
  [757, 817, 889, 915, 922, 1034],
  [761, 921, 926],
  [769, 925, 927, 932, 944, 1180, 1398, 1416, 1770],
  [773, 931, 933, 934],
  [787, 869, 917, 935, 939, 956, 1106, 1422],
  [797, 851, 871, 951, 957, 958, 1434],
  [809, 955, 963, 964, 975, 976, 992, 1054, 1066, 1144, 1148, 1155, 1220, 1232, 1240, 1300, 1400, 1430, 1446, 1464, 1476, 1488, 1540, 1584, 1716, 1722, 1800, 1830, 1848, 1860, 1950, 1980, 2100, 2310],
  [811, 965, 969, 974, 1458],
  [821, 841, 981, 982],
  [823, 913, 959, 985, 987, 998, 1162, 1494],
  [827, 993, 999, 1004, 1250, 1506],
  [829, 893, 973, 995, 1001, 1005, 1006],
  [839, 901, 1011, 1015, 1016, 1102, 1118, 1204, 1270, 1274, 1524, 1548, 1566, 1764, 1806],
  [853, 899, 923, 1017, 1018, 1058],
  [857, 1023, 1024, 1028, 1088, 1280, 1360, 1536, 1542, 1632, 1920, 2040],
  [859, 1025, 1029, 1035, 1042, 1048, 1166, 1310, 1572],
  [863, 1041, 1046],
  [877, 949, 1045, 1047, 1052, 1578],
  [881, 943, 979, 1053, 1065, 1072, 1196, 1246, 1288, 1340, 1602, 1608, 1610, 1656, 1794, 1932, 2010, 2070],
  [883, 1055, 1059, 1071, 1076, 1614],
  [887, 1075, 1077, 1082, 1084, 1178, 1626, 1674, 1782],
  [907, 1043, 1083, 1089, 1094, 1096, 1156, 1370, 1644, 1734],
  [911, 1057, 1085, 1095, 1108, 1112, 1222, 1316, 1390, 1662, 1668, 1692, 1974],
  [919, 1101, 1107, 1113, 1114],
  [929, 989, 1105, 1119, 1124, 1136, 1276, 1420, 1450, 1686, 1704, 1914, 2130],
  [937, 961, 1003, 1115, 1125, 1126],
  [941, 1007, 1027, 1099, 1127, 1131, 1132, 1698]
]

private theorem cover_4 : coverMask buckets_4 = 0x4000000000000000000000000000000000000000000004000000100000004000000100000004000000104000004000100104000000000000100100004000004104004004100000104004100104104004104100100104004504000104104000105100104004004100100104144004405100014140004405100014000010401001011440000441010050041010001400451851011cf0cf1e69c33c39860ef1ee0c3b8798facb2e69e33af8a1aafbeebebbaebaeaaaa28a28028028a20a08a2080822022080882080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_4 : buckets_4.all checkBucket = true := by
  decide +kernel

private def buckets_5 : List (List ℕ) := [
  [947, 1135, 1137, 1138],
  [953, 1142],
  [967, 1037, 1067, 1143, 1154, 1168, 1184, 1216, 1258, 1292, 1358, 1365, 1456, 1460, 1480, 1520, 1728, 1746, 1752, 1776, 1820, 1824, 1836, 1872, 1938, 2016, 2142, 2160, 2184, 2190, 2220, 2280, 2340, 2520, 2730],
  [971, 1145, 1149, 1161, 1172, 1298],
  [977, 1141, 1165, 1167, 1173, 1174, 1758],
  [983, 1175, 1179, 1185, 1186, 1192, 1372, 2058],
  [991, 1079, 1183, 1191, 1197, 1198, 1490, 1788],
  [997, 1169, 1195, 1202, 1208, 1342, 1364, 1414, 1510, 1550, 1750, 1812, 1818, 2046, 2250],
  [1009, 1073, 1111, 1203, 1209, 1214],
  [1013, 1081, 1205, 1215, 1226, 1228, 1442, 1842, 1854],
  [1019, 1221, 1234, 1334],
  [1021, 1133, 1225, 1227, 1233, 1238],
  [1031, 1235, 1239, 1244, 1866],
  [1033, 1211, 1245, 1252, 1256, 1264, 1352, 1378, 1484, 1570, 1580, 1690, 1878, 1884, 1896, 1908, 2028, 2226, 2370],
  [1039, 1251, 1262],
  [1049, 1121, 1255, 1257, 1268, 1902],
  [1051, 1263, 1269, 1275, 1282, 1312, 1394, 1408, 1496, 1498, 1926],
  [1061, 1139, 1157, 1265, 1281, 1286, 1600, 1640, 1700, 1760, 1870, 1968, 2112, 2244, 2400, 2460, 2550, 2640],
  [1063, 1177, 1285, 1287, 1294],
  [1069, 1253, 1293, 1304, 1406, 1526, 1630, 1944, 1956, 1962, 1998, 2052, 2106, 2268, 2394, 2430],
  [1087, 1147, 1159, 1199, 1267, 1295, 1299, 1305, 1306],
  [1091, 1309, 1311, 1318, 1328, 1660, 1992, 2490],
  [1093, 1315, 1317, 1322, 1324, 1426, 1474, 1694, 1986, 2178],
  [1097, 1323, 1335, 1336, 1670, 2004],
  [1103, 1325, 1329, 1346, 1348, 1376, 1462, 1508, 1568, 1582, 1624, 1666, 1720, 1960, 2022, 2030, 2034, 2064, 2088, 2262, 2352, 2436, 2580, 2610, 2940],
  [1109, 1341, 1353, 1354],
  [1117, 1345, 1347, 1366],
  [1123, 1189, 1207, 1243, 1355, 1359, 1377, 1382, 1384, 1444, 2166],
  [1129, 1371, 1388, 1730, 2076],
  [1151, 1219, 1337, 1375, 1383, 1395, 1396, 1534, 1652, 2082],
  [1153, 1241, 1261, 1351, 1385, 1389, 1402, 1562, 2094, 2124, 2478],
  [1163, 1401, 1407, 1412, 1424, 1472, 1564, 1780, 1840, 2118, 2136, 2208, 2346, 2670, 2760]
]

private theorem cover_5 : coverMask buckets_5 = 0x100000000000000000000000000000000000000000000100000004000000000000004000000100000004000000100000004000000100000004004000100000104000000104000004000104100000000000000100104004100004100100004104004100004100104104004104100104104004504100104104000105100104004000104100104144004005100114100000101100014144000501000010440000441010010041000001000050051400400040410050050411050051001400050051c61c33c79870cf9e63c33c69a70cf0e6083be7b83ace1e29cbace9a78af3aaa6aaeea20a20a08228828228a00a00a2802822002080820880020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_5 : buckets_5.all checkBucket = true := by
  decide +kernel

private def buckets_6 : List (List ℕ) := [
  [1171, 1405, 1413, 1418],
  [1181, 1247, 1379, 1415, 1419, 1425, 1432, 1790, 2148],
  [1187, 1421, 1431, 1436, 2154],
  [1193, 1273, 1393, 1435, 1437, 1438],
  [1201, 1271, 1313, 1443, 1448, 1485, 1558, 1575, 1586, 1606, 1612, 1628, 1672, 1708, 1736, 1810, 1850, 1900, 2002, 2090, 2170, 2172, 2196, 2214, 2232, 2376, 2418, 2442, 2508, 2562, 2574, 2604, 2700, 2772, 2790, 2850, 2970, 3150],
  [1213, 1331, 1445, 1449, 1454],
  [1217, 1455, 1466, 1468, 2202],
  [1223, 1461, 1467, 1478, 1504, 1598, 1880, 2256, 2820],
  [1229, 1339, 1463, 1473, 1479, 1486],
  [1231, 1465, 1475, 1491, 1492, 2238],
  [1237, 1495, 1497, 1502],
  [1249, 1343, 1503, 1514, 1516, 1634, 1778, 1862, 2274, 2286, 2322, 2646],
  [1259, 1505, 1509, 1515, 1522, 1528, 1910, 2292],
  [1277, 1333, 1349, 1397, 1477, 1519, 1521, 1532, 2298],
  [1279, 1357, 1391, 1525, 1527, 1533, 1538, 1544, 1552, 1664, 1768, 1785, 1792, 1904, 1930, 1940, 2080, 2210, 2240, 2304, 2316, 2328, 2380, 2448, 2496, 2652, 2688, 2856, 2880, 2910, 3060, 3120, 3360, 3570],
  [1283, 1535, 1539, 1545, 1546],
  [1289, 1363, 1547, 1551, 1556, 2334],
  [1291, 1555, 1557, 1574, 1576, 1738, 1834, 2358],
  [1297, 1387, 1417, 1563, 1581, 1588, 1592, 1702, 1742, 1748, 1876, 1970, 2364],
  [1301, 1441, 1565, 1569, 1587, 1594, 1990, 2382, 2388, 2412, 2484, 2622, 2814, 2898],
  [1303, 1585, 1593, 1599, 1604, 1616, 1804, 2000, 2020, 2050, 2200, 2406, 2424, 2706, 3000, 3030, 3300],
  [1307, 1595, 1605, 1617, 1618],
  [1319, 1411, 1611, 1622],
  [1321, 1403, 1573, 1615, 1623, 1629, 1635, 1636, 1648, 1682],
  [1327, 1625, 1641, 1642, 1826, 1918, 2060, 2454, 2466, 2472, 3090],
  [1361, 1369, 1561, 1645, 1646],
  [1367, 1469, 1647, 1653, 1654],
  [1373, 1507, 1589, 1655, 1658, 1786, 1946, 2502, 2538],
  [1381, 1457, 1529, 1603, 1659, 1665, 1676, 1696, 1802, 2120, 2544, 3180],
  [1399, 1631, 1671, 1677, 1678, 2514],
  [1409, 1501, 1675, 1683, 1684, 1688, 1798, 1846, 1892, 1988, 2110, 2150, 2156, 2450, 2526, 2532, 2556, 2838, 2982, 3234],
  [1423, 1513, 1685, 1689, 1695, 1706, 1712, 2140, 2568, 3210]
]

private theorem cover_6 : coverMask buckets_6 = 0x4000000000000000000000000000000000000000000000000000100000000000000100000000000000004000004000000100000004000000100000004000000100000004000000100004004000000000000004004000100000104004000104000004000100000000000000004100100000000104000004000100000004104100104104004104100100104004504000104104000105100104000004104100104104004000100014100004405100000140014501000010040000401000010040000001000050050000400000410040040411010011000400440040400041441460401000010450000011441833c79830ce1e61cb2c79878cf3e21e22a798f0cb3a69e2be29860ea3ea2c32a7982aeaa28a28828228a20208828828208a20a08a28008028020a0822002020820080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_6 : buckets_6.all checkBucket = true := by
  decide +kernel

private def buckets_7 : List (List ℕ) := [
  [1427, 1701, 1714],
  [1429, 1673, 1705, 1707, 1718],
  [1433, 1713, 1719, 1724, 2586],
  [1439, 1715, 1725, 1726],
  [1447, 1517, 1687, 1729, 1731, 1732, 1744, 1755, 1898, 1924, 1976, 1995, 2044, 2072, 2128, 2180, 2470, 2590, 2592, 2598, 2616, 2628, 2660, 2664, 2736, 2754, 2808, 2886, 2964, 3024, 3066, 3108, 3192, 3240, 3270, 3276, 3330, 3420, 3510, 3780, 3990],
  [1451, 1735, 1737, 1743, 1754, 1756, 2634],
  [1453, 1541, 1745, 1749, 1762, 1815, 1886, 1936, 1958, 2024, 2300, 2420, 2530, 2904, 3036, 3450, 3630],
  [1459, 1537, 1761, 1766],
  [1471, 1765, 1767, 1772, 2658],
  [1481, 1577, 1771, 1773, 1774],
  [1483, 1639, 1775, 1779, 1784, 2086, 2230, 2676, 2682],
  [1487, 1791, 1796, 1808, 1856, 1972, 2260, 2320, 2694, 2712, 2784, 2958, 3390, 3480],
  [1489, 1795, 1797, 1809, 1814, 1816, 2114, 2718],
  [1493, 1803, 1822, 2270, 2724],
  [1499, 1805, 1821, 1827, 1828, 1832, 2290, 2742, 2748],
  [1511, 1661, 1757, 1825, 1833, 1838],
  [1523, 1591, 1651, 1813, 1835, 1839, 1844, 2068, 2350, 2766, 3102],
  [1531, 1845, 1852, 1978, 2254, 2778],
  [1543, 1633, 1649, 1799, 1851, 1858, 1864, 1888, 2006, 2330, 2360, 2796, 2832, 3540],
  [1549, 1855, 1857, 1863, 1868, 1922],
  [1553, 1865, 1869, 1874, 2014, 2054, 2198, 2212, 2366, 2802],
  [1559, 1875, 1882, 2826, 2844, 2862, 3042, 3318],
  [1567, 1643, 1703, 1727, 1859, 1881, 1894],
  [1571, 1885, 1887, 1905, 1906, 1912, 2390, 2868],
  [1579, 1841, 1893, 1899, 1911, 1916, 2874],
  [1583, 1895, 1917, 1925, 1928, 1952, 1984, 2074, 2108, 2132, 2134, 2145, 2288, 2296, 2410, 2440, 2464, 2480, 2600, 2618, 2800, 2860, 2870, 2892, 2928, 2952, 2976, 3080, 3162, 3168, 3198, 3366, 3432, 3444, 3600, 3660, 3690, 3696, 3720, 3900, 3960, 4200, 4290, 4620],
  [1597, 1679, 1691, 1915, 1923, 1934],
  [1601, 1717, 1929, 1935, 1942],
  [1607, 1941, 1947, 1948, 2282, 2916, 2922, 2934, 3078, 3402],
  [1609, 1883, 1945, 1953, 1954],
  [1613, 1955, 1959, 1964, 2946],
  [1619, 1965, 1966]
]

private theorem cover_7 : coverMask buckets_7 = 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000100000000000000000000000000000000000000000000000000004000000100000000000000100000000000000000000000000000100000000000000100000104000000100000004000000100000000000000100000004000000100000004100100100004004000004000000004004000000000104000000100000000004100000104000000000000104000014004000004100100000000000100104104004104100100104004505000100104000105100104004004104100104100004004100114000004100500014144000000000000040000000000010041000001000010040000400000410040000401000011050400401040000040001000400010000000020051000410000040051000401000010040400801051070cf1a61c33c39860ce1ee0c338f9832cb1a61e328b88108f8e63c23829af0ee0aa008808200200a08820008228220808a08808220a20808208008228a0080082880822800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_7 : buckets_7.all checkBucket = true := by
  decide +kernel

private def buckets_8 : List (List ℕ) := [
  [1621, 1793, 1897, 1971, 1982, 2158, 2324, 2988, 3486],
  [1627, 1711, 1975, 1977, 1989, 1994, 1996, 2338, 2994, 3006],
  [1637, 1751, 1781, 1983, 2001, 2008, 2222, 2500, 2510, 2750, 3012, 3750],
  [1657, 1681, 1985, 2007, 2012, 3018],
  [1663, 1739, 1807, 1939, 2005, 2013, 2018, 2032, 2146, 2204, 2205, 2236, 2408, 2540, 2548, 3010, 3048, 3096, 3132, 3306, 3354, 3528, 3612, 3654, 3810, 3822, 3870, 4410],
  [1667, 1837, 2015, 2019, 2025, 2026, 2116, 2162, 3174],
  [1669, 2023, 2031, 2036, 3054],
  [1693, 1763, 1769, 1967, 2009, 2035, 2037, 2038],
  [1697, 1819, 1981, 2042, 2266],
  [1699, 2043, 2048, 2056, 2176, 2560, 2570, 2720, 3072, 3084, 3264, 3840, 4080],
  [1709, 2045, 2049, 2055, 2062],
  [1721, 1817, 2061, 2066, 2422, 3114],
  [1723, 1903, 2065, 2067, 2078],
  [1733, 1843, 1853, 2073, 2079, 2084, 2096, 2332, 2620, 2650, 3126, 3144, 3498, 3930],
  [1741, 1829, 2075, 2085, 2092, 2242, 3138, 3186],
  [1747, 2091, 2098, 2104, 2630, 3156],
  [1753, 2051, 2093, 2097, 2102],
  [1759, 2095, 2103, 2109, 2115, 2122, 2144, 2278, 2314, 2392, 2415, 2492, 2576, 2680, 2990, 3204, 3216, 3220, 3312, 3588, 3738, 3864, 4020, 4140, 4830],
  [1777, 1937, 2057, 2105, 2121, 2126, 2354],
  [1783, 1969, 2107, 2125, 2127, 2133, 2138, 2506, 3222],
  [1787, 2135, 2139, 2152, 2690, 3228],
  [1789, 2151, 2163, 2164, 2168, 2294, 2318, 2356, 2398, 2534, 2710, 2926, 3246, 3252, 3258, 3294, 3348, 3534, 3564, 3762, 3906, 4050, 4158],
  [1801, 1891, 1919, 1921, 2155, 2157, 2174],
  [1811, 1849, 1909, 1963, 1991, 2165, 2169, 2175, 2182, 2192, 2312, 2740, 2890, 3288, 3468, 4110],
  [1823, 2181, 2186, 2188, 3282],
  [1831, 2185, 2187, 2193, 2194],
  [1847, 1927, 1957, 2149, 2195, 2199, 2206],
  [1861, 1943, 2211, 2216, 2224, 2444, 2632, 2770, 2780, 3290, 3324, 3336, 3384, 3666, 3948, 4170, 4230],
  [1867, 2177, 2215, 2217, 2218],
  [1871, 2223, 2228, 3342],
  [1873, 1961, 2041, 2191, 2225, 2229, 2234],
  [1877, 2233, 2235, 2246, 2248, 2272, 2378, 2414, 2486, 2552, 2810, 2840, 2900, 3190, 3372, 3408, 3828, 4260, 4350]
]

private theorem cover_8 : coverMask buckets_8 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000000000000000000000100000004000000000000004004000100000004000000100000004000000100000000000000000100004000004000000004100000100104004000000000004004004000000000000000004004000000000100000100000100000004100000004004000100000000000000100000100100004104100100104004504000104104000105100100044004000100104104004000100100100004100000004144004500000000000000040000010040000000000010000000400000010040000401000010040000401000000040001401000000000010401011010400000441010400000000010000040c10041000400001400041010450000400041040001441e33c788708f9e63c33c69a50ca0e6182bc7b830ca0e638b2e79868cb3a214a2e28a8a20008a00828020820800228820228820a08a08820228a20208828828200a00a00a2002002882000020082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_8 : buckets_8.all checkBucket = true := by
  decide +kernel

private def buckets_9 : List (List ℕ) := [
  [1879, 2241, 2247, 2252, 3378],
  [1889, 2245, 2253, 2258, 2264, 2830, 3396],
  [1901, 2101, 2219, 2255, 2259, 2265, 2276, 3414],
  [1907, 2261, 2271, 2275, 2277, 2284, 2674, 3426, 3438],
  [1913, 2033, 2283, 2289, 2295, 2302, 2438],
  [1931, 2123, 2285, 2301, 2306, 2308, 2336, 2368, 2432, 2482, 2516, 2522, 2584, 2702, 2716, 2912, 2920, 2960, 3040, 3094, 3230, 3456, 3462, 3474, 3492, 3504, 3552, 3640, 3648, 3672, 3744, 3774, 3876, 3978, 4032, 4074, 4284, 4320, 4368, 4380, 4440, 4560, 4590, 4680, 5040, 5460],
  [1933, 2021, 2303, 2305, 2307, 2313, 2325, 2326, 2596, 2950, 3894],
  [1949, 2047, 2315, 2319, 2331, 2342, 2344, 2930, 3516],
  [1951, 2071, 2119, 2335, 2337, 2343, 2348, 3522],
  [1973, 2059, 2167, 2345, 2349, 2355, 2362, 2494, 2744, 2758, 2842, 3430, 3546, 4116],
  [1979, 2361, 2367, 2372, 2384, 2980, 3558, 3576, 4470],
  [1987, 2077, 2189, 2299, 2317, 2365, 2373, 2374],
  [1993, 2171, 2375, 2379, 2385, 2386, 2546, 2786, 3582, 3618, 3726],
  [1997, 2387, 2391, 2396, 3594],
  [1999, 2395, 2397, 2402, 2404, 2416, 2475, 2542, 2625, 2626, 2684, 2728, 2828, 3020, 3050, 3100, 3250, 3410, 3500, 3606, 3624, 3636, 3850, 4026, 4092, 4242, 4500, 4530, 4650, 4950, 5250],
  [2003, 2403, 2409, 2426, 2428, 2662],
  [2011, 2405, 2421, 2434, 3642],
  [2017, 2117, 2147, 2159, 2359, 2425, 2427, 2445, 2446],
  [2027, 2431, 2433, 2439, 2451, 2452, 2456, 2678, 2884, 3070, 3678, 3684, 3708, 4326],
  [2029, 2197, 2435, 2457, 2458],
  [2039, 2455, 2462],
  [2053, 2463, 2468, 2668, 3702, 4002],
  [2063, 2401, 2465, 2469, 2474, 2476, 3714],
  [2069, 2249, 2481, 2488, 3110, 3732],
  [2081, 2173, 2227, 2429, 2485, 2487, 2493, 2498, 2504, 2512, 2528, 2535, 2686, 2704, 2756, 2968, 3130, 3140, 3160, 3380, 3710, 3756, 3768, 3792, 3816, 4056, 4134, 4452, 4710, 4740, 4770, 5070],
  [2083, 2495, 2499, 2505, 2518],
  [2087, 2511, 2524, 2666, 2698, 2794, 2954, 3038, 3786, 3798, 3834],
  [2089, 2183, 2443, 2515, 2517, 2523, 2536, 3170, 3804],
  [2099, 2525, 2529, 2541, 2554, 2714, 2782, 2996, 3852, 4494],
  [2111, 2201, 2321, 2527, 2545, 2547, 2553, 2558],
  [2113, 2231, 2471, 2555, 2559, 2564, 2624, 2788, 2805, 2816, 2992, 3200, 3280, 3400, 3520, 3740, 3846, 3936, 4182, 4224, 4488, 4800, 4920, 5100, 5280, 5610],
  [2129, 2565, 2566]
]

private theorem cover_9 : coverMask buckets_9 = 0x4000000000000000000000000000000000000100000000000000000000000000000000000000000000100000004000000000000000000000000000000000000100000004000000100000000000000000000004000000100000000000000000000000000000100000004000000100000004000000100000004000000000000004000000100000004000000104100004000100100000000000000100100000000004100000000100000000004000100000000004000000000004000100000100004000100000104000004000004000000000100000000004000100000144004000100104104004100100110104004504000104100000105100104004004004100004104000005100110100004004100004044004401100014000000000000000000000001000000040000400000010000000401000010040000401040000040000401400010000011001001010440000401010000001000000000040050010020041440000050010001001401440050441440000000070000001001000070ce0e6183bc79830ce1a61cb2c79868cfbe21023e388f08f1a68833c38862aa1ee8823838832cb2a2008808000220208028808008000208a28028028a20a08820808228220808a20808200000a0002800020820020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_9 : buckets_9.all checkBucket = true := by
  decide +kernel

private def buckets_10 : List (List ℕ) := [
  [2131, 2571, 2572, 3858],
  [2137, 2327, 2575, 2577, 2578, 2726],
  [2141, 2582],
  [2143, 2583, 2588, 3882],
  [2153, 2513, 2585, 2589, 2594, 2608, 2774, 2812, 2834, 2835, 3052, 3260, 3458, 3888, 3912, 3924, 3942, 3996, 4104, 4212, 4218, 4446, 4536, 4578, 4662, 4788, 4860, 4890, 4914, 5130, 5670],
  [2161, 2257, 2263, 2353, 2595, 2602, 2882],
  [2179, 2209, 2601, 2606],
  [2203, 2279, 2291, 2329, 2605, 2607, 2612, 3918],
  [2207, 2323, 2569, 2597, 2613, 2614],
  [2213, 2363, 2615, 2619, 2636, 2656, 2822, 3320, 3984, 4980],
  [2221, 2453, 2631, 2637, 2638, 3954],
  [2237, 2611, 2635, 2642, 2644, 2648, 2806, 2852, 2948, 3146, 3310, 3350, 3388, 3542, 3966, 3972, 4278, 4356, 4422, 4554, 5082],
  [2239, 2639, 2643, 2654],
  [2243, 2645, 2649, 2655, 2672, 3340, 4008, 5010],
  [2251, 2369, 2661, 2667, 2685, 2692, 2696, 2738, 3122, 4014],
  [2267, 2497, 2665, 2673, 2691, 2708, 2752, 2924, 2938, 3016, 3045, 3136, 3164, 3248, 3332, 3370, 3440, 3770, 3920, 4038, 4044, 4060, 4068, 4128, 4176, 4386, 4524, 4704, 4746, 4872, 4998, 5160, 5220, 5880, 6090],
  [2269, 2413, 2653, 2675, 2679, 2709, 2715, 2722, 3014, 3178, 4062],
  [2273, 2695, 2697, 2703, 2732, 4086],
  [2281, 2483, 2519, 2705, 2717, 2721, 2727, 2734, 4098],
  [2287, 2725, 2733, 2739, 2745, 2746, 2888, 3206, 3610, 4122, 4332],
  [2293, 2681, 2735, 2737, 2751, 2762, 2764, 2768, 3460, 4152, 5190],
  [2297, 2407, 2755, 2757, 2763, 2769, 2775, 2776, 2914, 3058, 4146],
  [2309, 2509, 2765, 2781, 2792, 3068, 3262, 3304, 3470, 4164],
  [2311, 2785, 2787, 2793, 2798, 3490, 4130, 4188, 4194, 4248, 4602, 4956, 5310],
  [2333, 2419, 2563, 2795, 2799, 2804, 3124, 3550, 4206, 4686],
  [2339, 2461, 2723, 2811, 2817, 2818, 2824, 2848, 2944, 3002, 4266],
  [2341, 2449, 2489, 2815, 2821, 2823, 2829, 2836, 3026, 3128, 3530, 3560, 3680, 3910, 4236, 4272, 4416, 4692, 5340, 5520],
  [2347, 2825, 2841, 2846, 4254],
  [2351, 2845, 2847, 2854, 2864, 3580, 4296, 5370],
  [2357, 2561, 2849, 2853, 2858, 3346, 4302],
  [2371, 2533, 2855, 2859, 2865, 2866, 2872, 3590, 4308],
  [2377, 2479, 2507, 2587, 2779, 2871, 2876, 4314]
]

private theorem cover_10 : coverMask buckets_10 = 0x4000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000004000000100000004000000000000000000000100000004000000100000004000000000004000000000000000004004000100000100000000004000004000100100000000000000000100000000004000000000100104000004000000000000004000004000004000100100000000000000000004000004100000004000000100000100004104100004104004100100004104004100100100104000504000104004000105000104000004100100100104004004000114140000104000004000000000000000000000400000000000000000000010000000000000000040000401000010040400400000000040000401400010000000000001000040000441010010041000000000050010000000000400000040010000401011400000000000010041020000401400400000000000011040010040000010411870cf3e21c23e69850cb0a29c33c29860ef0ee28328398228b0a21e33cf88008f9e62c3ac69a0a00000020008228020208800020220000000820800000020a08228828228800a00228828228820808a00020228800000800020200a2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_10 : buckets_10.all checkBucket = true := by
  decide +kernel

private def buckets_11 : List (List ℕ) := [
  [2381, 2629, 2875, 2877, 2878],
  [2383, 2883, 2894, 2896, 2925, 3003, 3034, 3116, 3135, 3172, 3212, 3224, 3255, 3256, 3344, 3374, 3416, 3465, 3472, 3620, 3650, 3700, 3800, 4004, 4030, 4070, 4180, 4270, 4338, 4340, 4344, 4392, 4428, 4464, 4550, 4674, 4752, 4758, 4818, 4836, 4884, 5016, 5124, 5148, 5166, 5208, 5400, 5430, 5490, 5544, 5550, 5580, 5700, 5850, 5940, 6006, 6270, 6300, 6510, 6930],
  [2389, 2885, 2889, 2895, 2902],
  [2393, 2491, 2901, 2906, 2908, 3082, 4362],
  [2399, 2905, 2907, 2918, 3074],
  [2411, 2501, 2567, 2651, 2807, 2913, 2919, 2932, 2936, 3670, 4374],
  [2417, 2915, 2931, 2937, 2942, 4398, 4404],
  [2423, 2783, 2935, 2943, 2955, 2956, 3008, 3196, 3760, 4512, 4794, 5640],
  [2437, 2537, 2891, 2945, 2949, 2961, 2962, 3154, 4434, 4482],
  [2441, 2965, 2966, 3278],
  [2447, 2967, 2972, 4458],
  [2459, 2603, 2863, 2973, 2974],
  [2467, 2573, 2975, 2978, 2984, 3730, 4476],
  [2473, 2581, 2599, 2979, 2985, 2986],
  [2477, 2991, 2997, 2998],
  [2503, 2641, 2995, 3004, 3322, 3514, 4506, 4518],
  [2521, 2623, 2627, 2669, 2873, 3005, 3009, 3015, 3022],
  [2531, 2743, 2761, 3021, 3028, 3032, 3182, 3268, 3302, 3556, 3626, 3724, 3790, 4542, 4548, 4572, 4644, 4698, 4902, 5292, 5334, 5418, 5586],
  [2539, 2933, 3025, 3027, 3033, 3044, 3056, 3820, 4566, 4584, 5730],
  [2543, 2947, 2989, 3035, 3039, 3046],
  [2549, 3051, 3062, 3064, 3830, 4596],
  [2551, 3055, 3057, 3069, 3075, 3076, 3088, 3104, 3298, 3315, 3328, 3536, 3584, 3598, 3808, 3860, 3880, 4160, 4420, 4480, 4608, 4614, 4626, 4632, 4656, 4760, 4896, 4992, 5304, 5376, 5712, 5760, 5790, 5820, 6120, 6240, 6630, 6720, 7140],
  [2557, 3059, 3063, 3081, 3086, 3266],
  [2579, 2827, 3065, 3087, 3092, 4638],
  [2591, 3017, 3085, 3093, 3098],
  [2593, 2701, 2771, 3031, 3095, 3099, 3105, 3106, 3112, 3890, 4668],
  [2609, 3111, 3118],
  [2617, 3115, 3117, 3123, 3129, 3134, 3286, 3406, 3454, 3476, 3668, 3718, 3950, 4716, 5214, 5502],
  [2621, 2893, 3125, 3141, 3142, 3152, 3940, 4728, 5910],
  [2633, 3073, 3145, 3147, 3148, 3682, 4722, 4734],
  [2647, 2747, 2759, 3153, 3158],
  [2657, 2839, 3101, 3155, 3157, 3159, 3165, 3166]
]

private theorem cover_11 : coverMask buckets_11 = 0x100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000100000000000000000000004000000000000000000000000000004000000000000000000000000000000000000000000000000000100000004000000100000000000000000000000000000100000000000000000000000000004000000000000000100000004000000000000004000000100000004000000100000004000100100000000000000100000000000004100000004100000000004004000000000000004004000100000100000000004000000100100000000000000000004100000000004000100000100000000000000000000000000100000100000000000000000000004100100000000000100004000004000000014100004104100004000004100100104104004100100100104000504000004104000005100104000004101000104100004004000114000000000000000040000000000000000000001000010000000000000000000000400000000040000010000000000000401000000000000401000010000000401001010040000001000000041040001000040050000400000410000040010000001000010000040000000011020040000000010040000000400000010001040800440040401401800000010010001000401060ef1a60c22879872cb1e61e23cb88508f9a62833868a70cf0e6182ac3b820ca1e61ea286a00800000800800008000008008028008800000000020000000200208820228a20208828028208020a08a08020000a00800220808008220008208008220a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_11 : buckets_11.all checkBucket = true := by
  decide +kernel

private def buckets_12 : List (List ℕ) := [
  [2659, 3171, 3176, 3184, 3358, 3382, 3404, 3484, 3496, 3752, 3970, 3980, 4186, 4370, 4690, 4764, 4776, 4806, 4824, 4968, 5106, 5226, 5244, 5382, 5628, 5796, 5970, 6030, 6210],
  [2663, 3175, 3177, 3185, 3188, 4782],
  [2671, 2773, 2831, 2899, 3183, 3194],
  [2677, 3189, 3195, 3202, 3208, 3232, 3434, 3608, 4000, 4010, 4040, 4100, 4250, 4400, 4510, 4812, 4848, 5412, 6000, 6060, 6150, 6600],
  [2683, 2959, 3201, 3213, 3214],
  [2687, 3205, 3207, 3218, 3766, 4842],
  [2689, 2813, 3143, 3215, 3219, 3225, 3226],
  [2693, 3231, 3236, 4854],
  [2699, 3235, 3237, 3238],
  [2707, 2869, 2981, 3242, 3244, 3586, 3794, 4866, 4878, 5022, 5346],
  [2711, 3243, 3254, 3364, 3422, 5046],
  [2713, 2951, 3245, 3249, 3267, 3272, 3296, 3502, 3562, 3836, 4046, 4090, 4120, 4908, 4932, 4944, 5202, 5754, 6180],
  [2719, 3261, 3274],
  [2729, 3179, 3265, 3273, 3284, 3362, 3652, 4150, 4926, 5478],
  [2731, 3275, 3279, 3285, 3292, 4938],
  [2741, 2977, 3199, 3289, 3291, 3297, 3308, 4962],
  [2749, 3295, 3303, 3314, 3316, 3478, 3572, 3614, 3878, 3892, 4974, 4986, 5004, 5076, 5358, 5838, 5922],
  [2753, 2941, 3305, 3309, 3321, 3325, 3326, 3674],
  [2767, 2809, 3311, 3327, 3333, 3334, 3392, 3604, 4240, 5088, 5406, 6360],
  [2777, 2867, 3047, 3227, 3335, 3338],
  [2789, 2881, 2921, 3241, 3283, 3339, 3345, 3352, 4190, 5028],
  [2791, 3029, 3351, 3356, 5034],
  [2797, 3269, 3355, 3357, 3363, 3368, 3376, 3526, 3538, 3596, 3675, 3692, 3784, 3934, 3976, 4018, 4210, 4220, 4300, 4312, 4466, 4730, 4900, 4970, 5052, 5058, 5064, 5112, 5390, 5394, 5538, 5676, 5742, 5964, 6330, 6390, 6450, 6468, 7350],
  [2801, 2911, 2929, 3091, 3365, 3367, 3369, 3375, 3386, 3962, 5094],
  [2803, 3381, 3394, 3424, 3638, 4280, 5136, 6420],
  [2819, 2923, 2983, 3211, 3385, 3387, 3393, 3398],
  [2833, 3113, 3395, 3399, 3405, 3412, 5118],
  [2837, 3411, 3417, 3418],
  [2843, 3415, 3423, 3428, 5142],
  [2851, 3043, 3425, 3429, 3435, 3436, 3634, 5154],
  [2857, 2987, 3107, 3441, 3442, 3448, 3806, 4310, 5172],
  [2861, 3013, 3445, 3446]
]

private theorem cover_12 : coverMask buckets_12 = 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000100004000000100000004000000100000004000000000000000000000000000004000000100000004000000000000000000000100000004000000100000004100000000004000000000000000000004000000000100000000004004000000000000000100000000000100000000000000000000004000000000000004000000000000000104004404000004004000000000000000000000000100004000004000000100004004100004104004100100104104004104000100004004504000104104000101000004004004104000100104000004100100000000400000000040000000000000000000000000000000000000000000040000000000400000000000000010000000400000000000001401000010000000401000010040000440000000040000001000010040000000000410000040401000011040400000040000000001000400000000010000000400401000040010000000000000010000c00001000440000411010040010040000040040000041001040000001661c33c69830cf0e6183bc79820ce0e214b2839a388f2a20423e798e0ce9a68c338b880000008000000208000800000000008800200020000008a20000808020020a00800800020028220808228008220a20a00220800220200a0082880822882080880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_12 : buckets_12.all checkBucket = true := by
  decide +kernel

private def buckets_13 : List (List ℕ) := [
  [2879, 3353, 3447, 3452, 5178],
  [2887, 2993, 3007, 3077, 3133, 3451, 3453, 3464, 3488, 3686, 3705, 3706, 3796, 3848, 3885, 3952, 4088, 4095, 4144, 4256, 4330, 4360, 4522, 4810, 4940, 5110, 5180, 5184, 5196, 5232, 5238, 5256, 5320, 5328, 5472, 5508, 5616, 5694, 5772, 5814, 5928, 6048, 6132, 6216, 6384, 6426, 6480, 6540, 6552, 6570, 6660, 6840, 7020, 7410, 7560, 7770, 7980, 8190],
  [2897, 3455, 3459, 3466],
  [2903, 3471, 3482, 3658],
  [2909, 3475, 3477, 3494],
  [2917, 3097, 3409, 3483, 3495, 3506, 3508, 3512, 4102, 4390, 5262, 5268, 5274],
  [2927, 3223, 3485, 3489, 3507, 3518],
  [2939, 3501, 3519, 3524, 3772, 3795, 3872, 3916, 4048, 4114, 4450, 4600, 4840, 5060, 5286, 5658, 5808, 5874, 6072, 6900, 7260, 7590],
  [2953, 3053, 3437, 3479, 3505, 3513, 3525, 3532, 4214, 5298, 6174],
  [2957, 3071, 3515, 3531, 3544, 4430, 5316],
  [2963, 3535, 3537, 3548, 5322],
  [2969, 3103, 3543, 3549, 3554, 3568, 3874, 4172, 4460, 5352, 5364, 6258, 6690],
  [2971, 3545, 3555, 3566, 3938],
  [2999, 3151, 3173, 3493, 3553, 3561, 3567, 3574],
  [3001, 3131, 3263, 3565, 3573, 3578],
  [3011, 3575, 3579, 3585, 3592, 3616, 3712, 3842, 3944, 4490, 4520, 4640, 4930, 5388, 5424, 5568, 5916, 6780, 6960],
  [3019, 3127, 3521, 3591, 3602, 3782, 3838, 3926, 3982, 4228, 4750, 4774, 5436, 5454, 6138, 6342, 6750],
  [3023, 3595, 3597, 3615, 3622, 3632, 3698, 3818],
  [3037, 3139, 3161, 3577, 3603, 3609, 3621, 3627, 3628, 4540, 5448, 6810],
  [3041, 3149, 3197, 3605, 3633, 3644, 5442],
  [3049, 3247, 3619, 3639, 3645, 3646, 5466],
  [3061, 3193, 3377, 3563, 3625, 3651, 3656, 3664, 4570, 4580, 5484, 5496, 6870],
  [3067, 3635, 3655, 3657, 3662],
  [3079, 3281, 3341, 3663, 3676, 3914, 4298, 5514, 5526, 5562],
  [3083, 3509, 3665, 3669, 3688, 3854, 4136, 4610, 4700, 5170, 5532, 6204, 7050],
  [3089, 3681, 3694],
  [3109, 3287, 3685, 3687, 3699, 3704, 3886, 3956, 4508, 4630, 5556, 5934, 6762],
  [3119, 3421, 3689, 3693, 3716, 3728, 3776, 4012, 4660, 4720, 5574, 5592, 5664, 6018, 6990, 7080],
  [3121, 3233, 3239, 3443, 3647, 3695, 3711, 3717, 3722, 3844, 4354, 5598, 5766],
  [3137, 3277, 3349, 3661, 3703, 3715, 3723, 3729, 3734, 3736, 4670, 5604],
  [3163, 3419, 3725, 3731, 3735, 3742],
  [3167, 3487, 3741, 3746, 3748, 3922, 4028, 4082, 4108, 4382, 4396, 4424, 4732, 5530, 5622, 5634, 5652, 5688, 5724, 6042, 6084, 6162, 6594, 6636, 6678, 7098, 7110]
]

private theorem cover_13 : coverMask buckets_13 = 0x4000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000100000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000004004000100000004000000100000004000000100000000000000100000004000000100000004000000100004004000000000000004004000100000100000000004000004000100100000000000000100000000000004000000000100000000004000000000000000000004000000000100100000004004000004100000000000100100000104000004000000000000000000004100100000000004000000000000004100000000104000000000100000004100000104100004004100104100004104100000144004100100100104004104100100000000100000100100000105100004004004104100004100000000100114040000000000000040000000000010000000000000000000000000000010040000000000000000000001000000040000000040000040001001000010000000401000010040000401000010040000001000050010000400000010040000410000001040400001040000040000000400000000010000001000400000000010000001010000041040810400000001000010001000000040000011010400441400000060050000411440000400001800411000001461cb2c39878ce3e21023e788f08b1a69822c29820ee1ea0e33829832cb3e20e3aca88508b888200028020000000200000220200000000000008220008000808200800000220000208a00a00a28828020820208a08820220220008808828200000a0822000800802020820080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_13 : buckets_13.all checkBucket = true := by
  decide +kernel

private def buckets_14 : List (List ℕ) := [
  [3169, 3293, 3383, 3745, 3747, 3753, 3754],
  [3181, 3317, 3755, 3758],
  [3187, 3759, 3764, 5646],
  [3191, 3765, 3778],
  [3203, 3771, 3783, 3788, 5682],
  [3209, 3401, 3773, 3777, 3801, 3802, 4202, 4438, 5706],
  [3217, 3497, 3775, 3789, 3807, 3812, 3824, 4780, 5718, 5736, 7170],
  [3221, 3337, 3785, 3813, 3814],
  [3229, 3805, 3815, 3819, 3825, 3826, 3832, 4066, 5778],
  [3251, 3379, 3439, 3523, 3787, 3831, 3843, 3855, 3856, 3904, 3927, 3968, 4148, 4216, 4246, 4264, 4268, 4305, 4576, 4592, 4790, 5748],
  [3253, 3835, 3837, 3861, 3862, 4820, 4850, 4862, 4880, 4928, 4960, 5200, 5236, 5270, 5330, 5600, 5720, 5740, 5784, 5856, 5904, 5950, 5952, 6160, 6222, 6324, 6336, 6396, 6402, 6732, 6864, 6888, 7200, 7230, 7320, 7380, 7392, 7440, 7650, 7800, 7854, 7920, 8400, 8580, 8610, 9240],
  [3257, 3427, 3845, 3849, 3866, 3868, 4042, 4606, 5802],
  [3259, 3857, 3867, 3884, 4094],
  [3271, 3757, 3865, 3873, 3879, 3896, 4142, 4238, 4564, 4870, 5826],
  [3299, 3397, 3829, 3871, 3875, 3891, 3897, 3898, 5832, 5844, 5868, 5886, 5994, 6156, 6318, 6804, 6846, 7182, 7290],
  [3301, 3403, 3895, 3902],
  [3307, 3473, 3641, 3751, 3903, 3908, 5862],
  [3313, 3431, 3601, 3905, 3909, 3915, 3928, 4118, 4334, 4910, 5892],
  [3319, 3913, 3921, 3932, 5898],
  [3323, 3925, 3933, 3945, 3946, 4316, 4648, 5810, 5976, 6474, 6972, 7470],
  [3329, 3935, 3939, 3958],
  [3331, 3951, 3964, 4154, 4378, 4598, 4634, 5946, 5958, 6534],
  [3343, 3899, 3955, 3957, 3969, 3974],
  [3347, 3963, 3975, 3986, 3988, 3992, 4342, 4676, 4990, 5982, 5988, 6012, 7014],
  [3359, 3965, 3981, 3987, 3993, 3994],
  [3361, 3503, 3587, 3653, 3707, 3985, 3995, 3998],
  [3371, 3999, 4005, 4006, 4016, 4125, 4444, 5000, 5020, 5050, 5500, 6024, 6666, 7500, 7530, 8250],
  [3373, 3941, 4011, 4022, 4024, 5030, 6036],
  [3389, 3679, 4015, 4017, 4034, 4036, 4064, 4234, 4292, 4294, 4318, 4408, 4472, 4515, 4718, 4816, 5080, 5096, 5278, 5510, 5590, 6020, 6054, 6066, 6096, 6102, 6192, 6264, 6370, 6438, 6612, 6708, 6786, 7056, 7224, 7308, 7620, 7644, 7740, 7830, 8820, 9030],
  [3391, 4023, 4025, 4029, 4035, 4052, 4232, 4324, 5290, 6078, 6348, 6486],
  [3407, 4041, 4047, 4053, 4054],
  [3413, 3983, 4045, 4058, 4394]
]

private theorem cover_14 : coverMask buckets_14 = 0x100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000004000004000000100000000000000100000000000000000000004100000100000000000000000000004000000100000004000000100000000000100100000000000000100100004000000000000004100000100004004000000000000000000000000000100000000004000000000100000000000000000000100000100004000000000100004000000000000100000100000000004000000000000100000000000000000004000000000004004000000004000000004100000040000100100104000000000000100000000004000000100000001100000000000004100004004004000100110100004104100004144000000000104104000104100100104000404000104000000101100014004000004000000004000000000010040000000000000000000401000000000000000000000000000000000000000000400000000040040400000001000000001000000000000000000000000010001000000040000401000010040000001000000010000400000010040400400000011000000401000000000000000400000000010000001000400000040410001001000000000000800000000010000001040000001000400040000000040401050020050000011000040450001000400000000000410400020400000400000050470a61c23c38860cf1ea0c338688628b1a20a33cf88108a9e63822829a708f0a6003a86a830ee8a0000000008000000800000200200000000020008000000000000000800008200000200000000808800208a20a08828028008820a08a20828200000800a2800002022020800882002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_14 : buckets_14.all checkBucket = true := by
  decide +kernel

private def buckets_15 : List (List ℕ) := [
  [3433, 3481, 3629, 3971, 3997, 4055, 4059, 4065, 4072, 5090, 6108],
  [3449, 3551, 3611, 3887, 4071, 4076, 6114],
  [3457, 3569, 4067, 4075, 4077, 4078],
  [3461, 3589, 3667, 4039, 4081, 4083, 4084, 4532, 5150, 6126, 6798],
  [3463, 3817, 4085, 4089, 4096, 4112, 4352, 5120, 5140, 5440, 6144, 6168, 6528, 7680, 7710, 8160],
  [3467, 4101, 4106, 5054, 6498],
  [3469, 4105, 4107, 4124, 4802],
  [3491, 3599, 3839, 4113, 4126, 6186],
  [3499, 4115, 4119, 4131, 4132, 4498, 4844, 6198, 6228, 7266],
  [3511, 3809, 4123, 4137, 4138],
  [3517, 4109, 4135, 4143, 4149, 4155, 4156, 4858, 6234, 6246],
  [3527, 3649, 3883, 4145, 4161, 4162, 4168, 4192, 4346, 4454, 4664, 5210, 5240, 5300, 5830, 6252, 6288, 6996, 7860, 7950],
  [3529, 3683, 3743, 4147, 4165, 4166],
  [3533, 4167, 4173, 4174],
  [3539, 4175, 4178, 4184, 4366, 4484, 4886, 5230, 6276, 6282, 6372, 6726, 7434],
  [3541, 4179, 4185, 4196, 4208, 5260, 6294, 6312, 7890],
  [3547, 4191, 4198],
  [3557, 3791, 4151, 4195, 4197, 4203, 4204, 4402, 4642, 6306],
  [3559, 4199, 4205, 4209, 4215, 4222],
  [3571, 3749, 3781, 4221, 4226, 4288, 4462, 4485, 4556, 4628, 4784, 4942, 4984, 5152, 5360, 5474, 5980, 6230, 6354, 6408, 6432, 6440, 6624, 6834, 6942, 7038, 7176, 7476, 7728, 8010, 8040, 8280, 8970, 9660],
  [3581, 3949, 4225, 4227, 4233, 4244, 4708, 5350, 6366, 7062],
  [3583, 4235, 4245, 4252, 6378],
  [3593, 3713, 4193, 4239, 4251, 4257, 4258],
  [3607, 3737, 4207, 4255, 4262],
  [3613, 4263, 4274, 4276, 4654, 5012, 6414, 6444, 7518],
  [3617, 3859, 4265, 4269, 4275, 4282],
  [3623, 4277, 4281, 4286],
  [3631, 4285, 4287, 4293, 4304, 5380, 6456, 8070],
  [3637, 4249, 4295, 4299, 4306, 5026, 6462],
  [3643, 3763, 3799, 4301, 4311, 4322, 4328, 4336, 4389, 4455, 4514, 4526, 4588, 4636, 4706, 4712, 4725, 4796, 5068, 5410, 5420, 5434, 5450, 5642, 5698, 5852, 5890, 6492, 6504, 6516, 6588, 6642, 6650, 6696, 6882, 6954, 7068, 7128, 7194, 7254, 7326, 7524, 7602, 7686, 7722, 7812, 8100, 8130, 8316, 8370, 8550, 8778, 8910, 9450],
  [3659, 3841, 3893, 4315, 4317, 4323, 4329, 4335, 4348, 4418],
  [3671, 3721, 4037, 4325, 4341, 4347, 4358, 4384, 4624, 4658, 5480, 5780, 6522]
]

private theorem cover_15 : coverMask buckets_15 = 0x100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000000000000000000000000000000004000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000004000000000000100000000100000000000000000000000000000100000004000000100000004000000100000004000000000000004000000000000004000000100000000000100000000000000000000104004000004100000000000000000004000000000000000000104000000000100000000004000000000000000000000000004000000000000004004000000000000004000100000000000100000000000000104000004000000000100000000004004000000000000004000000000004000000004000000000000000004000000100000000000404000100000000100000000000000104100104100000004100110100004100000004104004000000000104004104100000104004500000004004000100000100004004100000000000000000000000000000001000000000000000000000040000000010000040000000000010000000000000000000040000000000000400000000000000000000000000000000000000010400000401040010040000001000010040000000000010000000001000010040000400000000000001401000010000000400001000400000040010000001000000000040000000000000400000040010000000000410010000000000000020011400000000010440041011000000001000000010000010400400040030000040c00000000400040021000040411c21832c288528a1e63c22c69a308a0e6083b8fb830ce1e618aa8698588b2e21023a798a088000a00000000020000008000020000000000000208800000800028000020200808020000800208200020200000008008808020820a08228808220a00a00a08828228020800808020028a2020002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_15 : buckets_15.all checkBucket = true := by
  decide +kernel

private def buckets_16 : List (List ℕ) := [
  [3673, 3811, 3991, 4291, 4345, 4353, 4364, 6546, 6576, 6936, 8220, 8670],
  [3677, 4355, 4359, 4365, 4372, 4376, 4558, 4582, 5194, 5470, 6558, 6564],
  [3691, 4371, 4388, 6582],
  [3697, 3827, 4319, 4361, 4375, 4377, 4383, 4395, 4406, 4646, 5138, 6606],
  [3701, 4385, 4401, 4407, 4412, 5750, 6050],
  [3709, 4333, 4403, 4413, 4414, 6618],
  [3719, 3961, 4405, 4419, 4425, 4426, 4432, 4448, 4726, 4888, 4935, 5264, 5540, 5560, 6110, 6580, 6648, 6672, 6768, 7332, 7896, 8310, 8340, 8460, 9870],
  [3727, 4043, 4103, 4415, 4431, 4436, 6654],
  [3733, 4433, 4435, 4437, 4442, 4906],
  [3739, 4443, 4456, 5570, 6684],
  [3761, 3869, 4069, 4445, 4449, 4468, 5222, 6702, 6714],
  [3767, 4459, 4461, 4473, 4474],
  [3769, 4465, 4467, 4478],
  [3779, 3901, 4475, 4479, 4486, 4496, 4544, 4756, 4785, 4828, 4972, 5104, 5620, 5650, 5680, 5800, 6380, 6744, 6816, 7134, 7242, 7458, 7656, 8430, 8520, 8700, 9570],
  [3793, 3937, 4009, 4169, 4417, 4491, 4492, 4738, 6738],
  [3797, 3979, 4495, 4497, 4502, 4504, 5630, 6756],
  [3803, 4121, 4503, 4516, 4528, 5660, 6774, 6792, 8490],
  [3821, 3959, 3973, 4063, 4505, 4509, 4521, 4534, 4994],
  [3823, 4213, 4525, 4527, 4538, 4826, 5306, 6822, 6858, 6966, 7938],
  [3833, 3953, 4533, 4539, 4545, 4546, 4552, 5690, 6828],
  [3847, 3977, 4097, 4487, 4535, 4543, 4551, 4557, 4562, 4568, 4966, 5038, 5348, 5710, 6852, 6876, 8022],
  [3851, 4555, 4563, 4574],
  [3853, 4501, 4565, 4569, 4575, 4586, 4876, 7314],
  [3863, 4581, 4587, 4594, 4814, 5362, 6894],
  [3877, 4031, 4585, 4593, 4599, 4604, 6906],
  [3881, 4279, 4529, 4595, 4605, 4612, 4616, 4641, 4672, 4736, 4845, 4864, 4964, 5018, 5032, 5044, 5168, 5355, 5404, 5432, 5770, 5824, 5840, 5920, 6080, 6188, 6290, 6460, 6790, 6912, 6918, 6924, 6948, 6984, 7008, 7104, 7280, 7296, 7344, 7446, 7488, 7548, 7566, 7752, 7956, 8064, 8106, 8148, 8568, 8640, 8730, 8736, 8760, 8880, 9120, 9180, 9282, 9360, 9690],
  [3889, 4033, 4611, 4618],
  [3907, 4061, 4615, 4617, 4622],
  [3911, 4623, 4635, 4652, 4838, 5126, 5192, 5900, 6490, 7788, 8850],
  [3917, 4117, 4571, 4625, 4629, 4653, 4665, 4666, 4922, 5446, 6978],
  [3919, 4645, 4647, 4655, 4678, 4688, 5860, 7002],
  [3923, 4659, 4671, 4682, 4684, 4898, 4978, 7026, 7032, 8790]
]

private theorem cover_16 : coverMask buckets_16 = 0x40000000000000000000000000000000000000000000040000000000000000000000000000040000000000000000000000000000000000000000000000000001000000000000000000040000000000000000000000001000000000000001000000000000000000000000000000000000000000000000000000000001000000040000000000000040000001000001040000001000000040000001000000000000000001000000000001000000040000001000000040000000000000000000001000000040000000000000000000001000000000000000001000000000040000000001000000000040000000000000001000040000000001000000000000000000000000001000000001000000000000000000000001000000000000000000000040001000000000000001000000040040000000000000000000000001001000040001000100000000040000000000000000000000000040000001000000000000000001040001040001040040001001001041040040001000041000001041000001400041001001040000040040001001000041000000040040000051001040040000000000000400000010000000000000000000100000000000000000000004000000000000000000000000100000000000000000004000000100000004000000000000000000000000000000010000100000000010000100010000010000000400004000000000400004010000100400004010000000000004010000100000000000000000400000400100000010000000000408100000000004000000000100000000004000000500000100000004004000010000000000000010410004000004000410500000008004000404010010010000204014004000000200000010000500400000000114418608b0e20822c798308e0e60cb2c69878ce3a21023e398c0ce1a29032c3b860af0ea08128398328a020020008000000800800000000000000020000000000200000000000220008200000020a00008028000020000800a20028200020008a08820020220208028800208a0080822000802820000082080802022080022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_16 : buckets_16.all checkBucket = true := by
  decide +kernel

private def buckets_17 : List (List ℕ) := [
  [3929, 4669, 4675, 4677, 4683, 4694, 4696, 5870, 7044, 7074],
  [3931, 4685, 4689, 4695, 4702],
  [3943, 4697, 4701, 4707, 4714, 4988, 5122, 5145, 5488, 5516, 5684, 6860, 7092, 7482, 8232, 8274, 8526],
  [3947, 4705, 4713, 4719, 4724, 7086],
  [3967, 4087, 4163, 4303, 4367, 4477, 4613, 4715, 4731, 4742, 4744, 4768, 5066, 5930, 5960, 7116, 7152, 8940],
  [3989, 4627, 4735, 4737, 4743, 4748, 7122],
  [4001, 4141, 4237, 4745, 4749, 4754, 4958, 5014, 5092, 5174, 5558, 5572, 6118, 7146, 7164, 7236, 7452, 7638, 7866, 8358, 8442, 8694],
  [4003, 4267, 4411, 4755, 4762, 5258],
  [4007, 4761, 4766],
  [4013, 4765, 4767, 4772, 7158],
  [4019, 4773, 4778],
  [4021, 4775, 4779, 4786, 4792, 4982, 5990, 7188],
  [4027, 4791, 4797, 4798],
  [4049, 4171, 4181, 4381, 4711, 4753, 4795, 4803, 4804, 4808, 4832, 4875, 5002, 5084, 5115, 5134, 5252, 5302, 5368, 5456, 5614, 5656, 5775, 6010, 6040, 6100, 6200, 6314, 6500, 6710, 6820, 7000, 7070, 7150, 7206, 7212, 7218, 7248, 7272, 7626, 7700, 7878, 8052, 8118, 8184, 8484, 9000, 9060, 9090, 9150, 9300, 9750, 9900],
  [4051, 4183, 4805, 4809, 4815, 4822],
  [4057, 4187, 4739, 4807, 4821, 4833, 4834],
  [4073, 4189, 4823, 4827, 4846, 5324, 5566, 7986],
  [4079, 4313, 4825, 4839, 4851, 4852, 4856, 6070, 7278, 7284],
  [4091, 4223, 4247, 4499, 4835, 4857, 4868, 7302],
  [4093, 4781, 4855, 4863, 4869, 4874, 5074, 5782],
  [4099, 4369, 4865, 4881, 4882],
  [4111, 4351, 4693, 4879, 4887, 4892, 7338],
  [4127, 4885, 4893, 4894],
  [4129, 4895, 4899, 4904, 4912, 5206, 5356, 5726, 5768, 6130, 6140, 7210, 7356, 7362, 7368, 7398, 7416, 8034, 8652, 9210, 9270],
  [4133, 4905, 4916, 7374],
  [4139, 4911, 4917, 4918],
  [4153, 4309, 4837, 4915, 4921, 4923, 4924, 5146, 7386],
  [4157, 4321, 4925, 4929, 4934, 4936, 5162, 5198, 5336, 6170, 6670, 7404, 8004],
  [4159, 4511, 4941, 4946, 4948, 4952, 6190, 7422, 7428],
  [4177, 4307, 4427, 4537, 4945, 4947, 4953, 4954],
  [4201, 4331, 4343, 4379, 4393, 4609, 4955, 4959, 4965, 4976, 6220, 7464, 9330],
  [4211, 4471, 4971, 4977, 4995, 4996, 5008, 5024, 5056, 5282, 7506, 7614]
]

private theorem cover_17 : coverMask buckets_17 = 0x100000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000004000000000000004000000000000004000000000000004000000100000000000000100000000000000100000000000000000000000000000000000000000000000000000000000004000000000100000000000000000000000000000004000000000100000000004000000000000000000004000000000000000000004000000000100000000000100000000000000004000000000000000100004000000100004000000000000000000000000004004000000000000000000000000000000000000000010000000000000004004004000000000000000000000000004000004000100100000104100104004004104100004000000004000104100000100100004144000100000104144000004100000104004400000100000000001000000000000000000000000000000000010000000001000000000000000000000000000400000000040000000000000000000000000000000000000000010000000000000000000000000000000000000000000000400000000000000000000001000010040000400000010040040001000000040000001000000040000400000010000000400000000000000400000000000000000000040810000000000400000000010000001000000000040000000001040400000000010000001000000010000000000000000000001001000010010000040000400000410000000000040400000400400060040040800001010040401000000010041041810430820cf1e21423a798308f0a68c32839840af0ae083b869842cb1e60e33ca88108e8a63e2282820000000000800220000000000000000020000008008000020800000000008000800020028028000808008020228800000000800008020008008020028a20808a20028228000800828808200020a00000828208a00200000800008800a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_17 : buckets_17.all checkBucket = true := by
  decide +kernel

private def buckets_18 : List (List ℕ) := [
  [4217, 4631, 4907, 4949, 4975, 4983, 5005, 5006, 5338, 5372, 5408, 5512, 5565, 5746, 5936, 6260, 6280, 6320, 6760, 6890, 7420, 7494, 7512, 7536, 7584, 7632, 8058, 8112, 8268, 8904, 9390, 9420, 9480, 9540],
  [4219, 4985, 4989, 5019, 5025, 5036, 5522, 6250],
  [4229, 4439, 4589, 4991, 5001, 5031, 5042, 5048, 5246, 5254, 5332, 5396, 5486, 5588, 5866, 7542],
  [4231, 5007, 5013, 5037, 5049, 5055, 5062, 5072, 5894, 5908, 5978, 6076, 6310, 6350, 6622, 7554],
  [4241, 4387, 5015, 5043, 5061, 5078, 6340, 7572, 7578, 7596, 7668, 7998, 8094, 8382, 8514, 8862, 8946, 9114, 9702],
  [4243, 5035, 5067, 5073, 5085, 5086, 7608, 9510],
  [4253, 4963, 5045, 5075, 5098, 5564, 5992, 7490, 7704, 8346, 8988, 9630],
  [4259, 5065, 5079, 5102],
  [4261, 5083, 5091, 5103, 5108, 5428, 7662, 8142],
  [4271, 4399, 5095, 5097, 5109, 5114, 5116, 7674],
  [4273, 5105, 5117, 5121, 5128, 5248, 5576, 5632, 5654, 5984, 6400, 6410, 6560, 6800, 6970, 7040, 7480, 7692, 7872, 8364, 8448, 8976, 9600, 9840],
  [4283, 5125, 5127, 5132, 7698],
  [4289, 4429, 4541, 5047, 5133, 5144, 6430, 7716],
  [4297, 4573, 5135, 5139, 5151, 5156, 5452, 7734, 8178],
  [4327, 4453, 4469, 4531, 4667, 5155, 5157, 5158],
  [4337, 4579, 4607, 4741, 5159, 5163, 5164, 6034, 7746, 7758],
  [4339, 4763, 5033, 5165, 5169, 5175, 5176, 6470, 7764],
  [4349, 5181, 5182],
  [4357, 4577, 5089, 5185, 5186, 5187, 5188, 5216, 5265, 5402, 5542, 5548, 5624, 5668, 5985, 6062, 6104, 6520, 6734, 6916, 7030, 7630, 7776, 7782, 7794, 7824, 7848, 7884, 7992, 8208, 8262, 8322, 8424, 8436, 8502, 8658, 8892, 9072, 9156, 9198, 9324, 9576, 9720, 9780, 9810, 9828, 9990],
  [4363, 5193, 5204, 5764, 6550, 7806, 8646],
  [4373, 4553, 4901, 5195, 5199, 5205, 5212, 7818],
  [4391, 4829, 5211, 5217, 5218, 5224, 6530, 7836],
  [4397, 4771, 5131, 5215, 5223, 5228, 7842],
  [4409, 4961, 5225, 5229, 5234],
  [4421, 4559, 4709, 5235, 5242, 5786],
  [4423, 4489, 4873, 5241, 5247, 5266, 5272, 5312, 5644, 6640, 7968, 8466, 9960],
  [4441, 4619, 5173, 5245, 5253, 5271, 5276, 6146, 7902],
  [4447, 5255, 5259, 5284, 5288, 5296, 5313, 5445, 5494, 5518, 5612, 5704, 5896, 6292, 6578, 6590, 7908],
  [4451, 5275, 5277, 5283, 5289, 5294, 6610, 6620, 6700, 6776, 7084, 7130, 7370, 7914],
  [4457, 4601, 5201, 5243, 5285, 5295, 5308, 6202, 7926, 7932, 7944, 8050, 8418, 8470, 8556, 8712, 8844, 9108, 9438, 9930],
  [4463, 5291, 5301, 5314, 5344, 5678, 6680, 7962, 7974],
  [4481, 4633, 4777, 4849, 5305, 5307, 5318, 8016]
]

private theorem cover_18 : coverMask buckets_18 = 0x4000000100000004000000000000000000000100100004000000100000000000000100004000000000000000004000000100000100000000100000004000000100000000004000100000004000000000000000100000000000000000000000000000004000000000100000000004100000000100000000000000000000100100000004000000000100100000004000100000000000000000000000000000000100000000000004004000000000000000000000100000000004004000000044000100100104000000004000100004000004000000000000104000000000000100000004000000004000000100004000000004040000000100004100004104000100104004104000100100000104100104004004004100104004004000100104100004104000000140000100100104100004004100000100004401000000000000001000000000000400000000000000000000000000000000000000000000000000000000000400000000001000000000010040000000000000040000000000001000000400000000000000000000010000010001000000400000001000010000000001000050040000400400010040000401000000000000400000000040000401000000000000401000010040001001000010040000000000040000000000000400000000010000001000400000040000000001030400000000010000001001400000040000000000000000000400001000040000000001000000401000401001010010000010010030001040000441000040400000001020001000010410000010000001041000471a21cb38398608e1ee0c338798328a1e61a238f88108b9a23432c68a68cb0a6083ac3a8208a0e200a280800a00200000000008200000020000020000200000000000020808000020000000200000000008000000028008008200200a20008200200800000000020200208228828020a00200a08800200820200a00800000020208028028200a00a00a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_18 : buckets_18.all checkBucket = true := by
  decide +kernel

private def buckets_19 : List (List ℕ) := [
  [4483, 4939, 5315, 5319, 5325, 5326],
  [4493, 5331, 5337, 5342, 5476, 5662, 5798, 6244, 8028, 8046, 8214, 9366],
  [4507, 4681, 4769, 5257, 5335, 5343, 5354, 5546],
  [4513, 4811, 5345, 5349, 5366, 5918],
  [4517, 5361, 5373, 5374],
  [4519, 5365, 5367, 5378, 5384, 5392, 5504, 5626, 5655, 5848, 5876, 6032, 6272, 6286, 6328, 6496, 6664, 6730, 6740, 6880, 6902, 7310, 7540, 7840, 7910, 8076, 8082, 8088, 8120, 8136, 8256, 8330, 8352, 8772, 8814, 8874, 9048, 9408, 9492, 9744, 9996],
  [4523, 5369, 5379, 5385, 5386],
  [4547, 4661, 5375, 5391, 5397, 5398],
  [4549, 4687, 4699, 4727, 4927, 5299, 5341, 5395, 5403, 5409, 5414, 5416, 5738, 5962, 8154],
  [4561, 5027, 5327, 5405, 5415, 5422, 6770, 8124],
  [4567, 5421, 5426, 5902, 6356, 8172, 9534],
  [4583, 4717, 5423, 5425, 5427, 5438],
  [4591, 4979, 5433, 5439, 5444, 6028, 6358, 6850, 8166, 9042],
  [4597, 5435, 5451, 5457, 5458, 5464, 6830, 8196],
  [4603, 4747, 5071, 5453, 5462],
  [4621, 4757, 4853, 4883, 5383, 5455, 5463, 5468, 8202],
  [4637, 4913, 5093, 5203, 5465, 5467, 5469, 5475, 5482, 5776, 5954, 6398, 6412, 7220, 8226, 8244, 8664, 9618],
  [4639, 5411, 5481, 5492, 8238],
  [4643, 5485, 5487, 5498],
  [4649, 4843, 5493, 5499, 5505, 5506, 5536, 5882, 6920, 8304],
  [4651, 5495, 5511, 5523, 5524, 5528, 5618],
  [4657, 5057, 5515, 5517, 5529, 5534, 5734, 5828, 6094, 6116, 6454, 6910, 6950, 7238, 8286, 8292, 8298, 8742, 9174, 9306],
  [4663, 5137, 5525, 5535, 5552, 6940, 8328],
  [4673, 4981, 5541, 5547, 5554, 5762, 5842, 6482, 6566, 8334],
  [4679, 5545, 5551, 5553, 5559, 5577, 5578, 5584, 6058, 6136, 6195, 6524, 6608, 6980, 7670, 8260, 8376, 8388, 8496, 9204, 9786, 9912],
  [4691, 4819, 4847, 4867, 5239, 5555, 5571, 5582],
  [4703, 4841, 5575, 5583, 5589, 5594, 5596, 6538, 8394, 8406],
  [4721, 4859, 5537, 5585, 5593, 5595, 5602, 5608, 5822, 5858, 6182, 6248, 7010, 7100, 7250, 7810, 8412, 9372],
  [4723, 4997, 5509, 5601, 5606],
  [4729, 5605, 5607, 5625, 5636, 5648, 5696, 5846, 5966, 6004, 6422, 8478, 8532, 8586, 9006, 9126, 9954],
  [4733, 5613, 5635, 5638, 5865, 5888, 6052, 6256, 7060, 7120, 7360, 7820, 8454, 8472, 8544, 8832, 9078, 9384],
  [4751, 5615, 5619, 5643, 5649, 5666, 5672, 6226]
]

private theorem cover_19 : coverMask buckets_19 = 0x100000000004000000000100000000000000000000000000000004000000000100000000000000000000000000000004000000000000000000004000000000100000000000000000000100000100104000000000000004000000000000000000000000100000004000000000004000000000004000000104000000004000000000000000000000000000000004000000000100004000000000100000004000000000000000000100000000000000000004000000000100100000000100004100004000000000104004100100000100004500000104104000001100104004004004100000104004000100110000000104100000004000100000000000000000000000000000400000000000000001000010040000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000000000000000000001000000000000400000000000000400400010000000000000000000000001000010000000001000000000000400000010000000401000010040400001000000040000400000000000000400000010040000000000000001000000000000010000000000400000040010000001000400000040000000401000400000000050000001000000000040010001011000040000000800400000000001000010000040000000041000011000001000000000440400000000400040010410020401440010400000400001000400000440000000010000010440830858060ca1e61e23c688008f8e23c33828a70cb0a6183bc6a810ca0ee1ca2869878ce2e20422e288e088000800000000020000800000000800000000000000020000000000200000800200000008000000200028000000000800800200000008000808208a00000808000000000200208800228a20008808828200a20a08a00020000820808000820028000008a2080020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_19 : buckets_19.all checkBucket = true := by
  decide +kernel

private def buckets_20 : List (List ℕ) := [
  [4759, 4891, 5161, 5621, 5631, 5661, 5674, 7090, 8508],
  [4783, 4897, 5637, 5673, 5685, 5686],
  [4787, 5269, 5579, 5645, 5665, 5667, 5691, 5692, 8538],
  [4789, 5675, 5679, 5697, 5702, 5728, 6086, 7160, 8592],
  [4793, 5681, 5695, 5703, 5708, 8562],
  [4799, 5705, 5709, 5714, 5716, 5974, 6214, 6692, 8574, 8604],
  [4801, 5213, 5715, 5722, 6026],
  [4813, 5719, 5721, 5727, 5732, 5744, 7180, 8598, 8616],
  [4817, 5017, 5725, 5733, 5752, 6706, 8622],
  [4831, 5111, 5735, 5739, 5745, 5756, 7190, 8628],
  [4861, 5053, 5149, 5357, 5663, 5751, 5757, 5758, 8634],
  [4871, 5677, 5755, 5763, 5774, 5792, 5986, 6014, 6045, 6068, 6105, 6154, 6232, 6266, 6344, 6405, 6424, 6435, 6448, 6512, 6688, 6748, 6825, 6832, 6944, 7106, 7240, 7300, 7378, 7400, 7462, 7600, 7790, 7930, 8008, 8030, 8060, 8140, 8360, 8540, 8676, 8680, 8688, 8784, 8856, 8928, 9100, 9102, 9348, 9486, 9504, 9516, 9594, 9636, 9672, 9768],
  [4877, 5029, 5765, 5769, 5781, 5788, 8682],
  [4889, 5129, 5785, 5787, 5794],
  [4903, 5069, 5219, 5317, 5491, 5793, 5804, 8706],
  [4909, 5401, 5795, 5799, 5805, 5806],
  [4919, 5797, 5811, 5812, 5816, 6164, 7270, 8718, 8724, 9246],
  [4931, 5063, 5747, 5815, 5817, 5818],
  [4933, 5761, 5823, 5829, 5834, 5836, 6148, 9222],
  [4937, 5825, 5835, 5854, 6194, 6818, 8748, 8754, 8766, 8802, 9234],
  [4943, 5831, 5841, 5859, 5864, 5872, 6446],
  [4951, 5845, 5847, 5871, 5878, 7330, 7340, 8796, 8808],
  [4957, 5789, 5853, 5883, 5884, 6106, 6874, 6958, 7546, 8826, 8838],
  [4967, 5287, 5855, 5875, 5877, 5889, 5895, 5906, 5912, 6016, 6392, 7520, 7990, 9024, 9588],
  [4969, 5123, 5143, 5263, 5803, 5863, 5885, 5901, 5914, 6142, 6308, 7390, 8868, 8964, 9462],
  [4973, 5041, 5887, 5905, 5907, 5924, 6556, 7450, 8886, 9834],
  [4987, 5177, 5221, 5913, 5915, 5925, 5926],
  [4993, 5141, 5191, 5489, 5919, 5932, 8898],
  [4999, 5321, 5929, 5931, 5938, 5944, 6206, 7430, 8916],
  [5003, 5935, 5937, 5942],
  [5009, 5943, 5948, 8922],
  [5011, 5945, 5949, 5955, 5956, 5968, 7460, 8934, 8952]
]

private theorem cover_20 : coverMask buckets_20 = 0x4000000000000000100000000000000000000000100000000100000000004100000000000000000100100004000004000000000000000000000000000100000000000000000000000004004004000000000000000000000000000005000000000000000000100000000000000100100004104100004004000100100004004000104100100004004100000104004000105100000000004104100104100004004000014000000100000000000000000000000000000000000010000000000000000000000000000000000000000000000000000001000000000000000000010000000400001000040000000000000040000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000040000010000000000000050040000400000010040040000000010040000001000000040000001000000000000401000010000000000000400040000000000000000000000000000000040010000000000000000040000000001020400000000000000001000000000040011000000000000000000000000000000001000000000010000000000000001400801000020010000000000010000000010000000000400000001000040400400000010041040000000060000400010000020000401400000040041001833c69a708f0e2082b8698188e0a21ca2879878af3a20422a798b08b1a69c32c29862ae0aa000202080200000000008000000000000000000000a00000000000000000000020000000000200000000220000000800020800000000028200000800200020020a00208008000000000208020020020020a08820800228020808228008020820a0020802000000080022002822880000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_20 : buckets_20.all checkBucket = true := by
  decide +kernel

private def buckets_21 : List (List ℕ) := [
  [5021, 5267, 5447, 5957, 5961, 5967, 5972, 8958],
  [5023, 5533, 5965, 5973, 5996, 6302, 6346, 6986, 8982, 9018],
  [5039, 5873, 5975, 5979, 5998, 8994],
  [5051, 5183, 5207, 5249, 5339, 5473, 5991, 6002, 6008, 6262, 6526, 6644, 7028, 7510, 7550, 7750, 8750, 9012, 9036, 9966],
  [5059, 5389, 5995, 5997, 6003, 6015, 6022],
  [5077, 5377, 5687, 5819, 6005, 6009, 6021, 6027, 6038, 6254, 7042, 9054],
  [5081, 5599, 6025, 6033, 6039, 6044, 9066],
  [5087, 6035, 6046],
  [5099, 6051, 6056, 6064, 6278, 6322, 6364, 6536, 6604, 6615, 7112, 7154, 7252, 7448, 7570, 7580, 7714, 7826, 8170, 8890, 9084, 9096, 9144, 9288, 9310, 9396, 9546, 9804, 9906, 9918],
  [5101, 6055, 6057, 6063, 6069, 6074, 6298, 6394, 7406, 9522],
  [5107, 5251, 5359, 6061, 6065, 6075, 6082, 6088, 6112, 6494, 7610, 7640, 9132, 9168],
  [5113, 5971, 6081, 6092, 9138],
  [5119, 6083, 6087, 6093, 6098, 7126, 9162],
  [5147, 5999, 6085, 6095, 6099, 6111, 6122, 6124, 6128, 7660, 9192],
  [5153, 5293, 6013, 6097, 6117, 6123, 6134, 6386, 6754, 9186],
  [5167, 5311, 6115, 6125, 6129, 6135, 6152, 6176, 6208, 6562, 6596, 6656, 6682, 7072, 7168, 7196, 7616, 7690, 7720, 7760, 8320, 8840, 8960, 9216, 9228, 9252, 9264, 9312, 9520, 9792, 9894, 9984],
  [5171, 5363, 5603, 6141, 6153, 6158],
  [5179, 6041, 6145, 6147, 6165, 6166, 6532, 7018, 9798],
  [5189, 5629, 6149, 6155, 6159, 6171, 6172, 9258],
  [5197, 6175, 6177, 6178, 6184, 7730, 9276],
  [5209, 5353, 5371, 5731, 6183, 6196, 6574, 9294, 9342],
  [5227, 5753, 6185, 6189, 6201, 6212, 6224, 6842],
  [5231, 6205, 6207, 6213, 6218, 7780, 9318, 9336],
  [5233, 6215, 6219, 6225, 6236, 9354],
  [5237, 5497, 6231, 6237, 6238],
  [5261, 5329, 5567, 5707, 6139, 6235, 6242, 6466, 6478, 6572, 6812, 6886, 6908, 6952, 7294, 7336, 7436, 7850, 7900, 8162, 8450, 8690, 9170, 9378, 9432, 9858],
  [5273, 6243, 6255, 6268, 7322, 9402, 9414, 9558],
  [5279, 6245, 6249, 6273, 6274, 6304, 6554, 6698, 7880, 9456],
  [5281, 5429, 5543, 5627, 6167, 6251, 6261, 6279, 6284, 9426],
  [5297, 5461, 6181, 6223, 6265, 6267, 6285, 6296, 6838, 7364, 7870, 9444, 9468],
  [5303, 6275, 6291, 6303, 6315, 6316, 9474],
  [5309, 5459, 5759, 6293, 6295, 6297, 6321, 6326, 6974]
]

private theorem cover_21 : coverMask buckets_21 = 0x100004000000000004004004000000004000000000000104100000000000000000000000000000000000000000000000000000000004004000005000000000004100100100104004004100004000004004100004140004100100104100000100100000104000504000104100000000100100004004000100004100004004000014000000000000000040000000000010000000000000000000000400000000000000400000000000000000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000000000000040400000000000000000000000000000000000000000000000000000000000000001000010040000400000400000000001000010040000401040000040000001000010000010400000010040000400000000040000000000000010010000000400000000010000001000400000040000000001000000000000010000001000400000040010000000001000000040010040000000400400001000000000010000040000000000440000010000000000000040000000000000400040000010010000000801010000050040400011040000000400040040000000000000000040400001000040000461801c7a830ce1a60ca2c78838cb1a21023a798e0cb2a28c33c29800eb1ae0c23a38852ca0a60a32cf88008b8a2200000000000000000000200000000000008000000000000008200000800000800008000000000000028000008800000008000008020000000020000020028008000200000000020020808820008020000a08220028208200a00228800028020208808800208000000820828008220000808008000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_21 : buckets_21.all checkBucket = true := by
  decide +kernel

private def buckets_22 : List (List ℕ) := [
  [5323, 5539, 6209, 6305, 6309, 6327, 6332, 9498],
  [5333, 5513, 6307, 6325, 6333, 6334],
  [5347, 5549, 6335, 6338, 6352, 6368, 6555, 6586, 6716, 6764, 6766, 6808, 6968, 6992, 7035, 7245, 7504, 7940, 7960, 8372, 8510, 8710, 8740, 9380, 9528, 9552, 9612, 9648, 9936],
  [5351, 6339, 6345, 6362, 6634],
  [5381, 5597, 5729, 5837, 6351, 6357, 6363, 6374, 6376, 7970, 9564],
  [5387, 6355, 6365, 6369, 6375, 6382],
  [5393, 6381, 6388, 9582],
  [5399, 6385, 6387, 6399, 6404, 6416, 6464, 6765, 6868, 7216, 8000, 8020, 8080, 8200, 8500, 8800, 9020, 9350, 9606, 9624, 9696],
  [5407, 5587, 5611, 5951, 6391, 6393, 6406],
  [5413, 5561, 6395, 6411, 6417, 6418, 6802, 9666],
  [5417, 6409, 6415, 6423, 6428, 9642],
  [5419, 6425, 6429, 6434, 6436, 6994, 7532, 9654, 9684],
  [5431, 6441, 6442, 6674],
  [5437, 6349, 6445, 6447, 6452, 9678],
  [5441, 5617, 6453, 6458],
  [5443, 6455, 6459, 6465, 6472, 8090, 9708],
  [5449, 6461, 6471, 6476, 9714],
  [5471, 5609, 5633, 6017, 6377, 6419, 6475, 6477, 6484, 6488, 6758, 6878, 7046, 7172, 7574, 7588, 8110, 8150, 8246, 9726, 9732, 9738, 9756, 9774, 9882],
  [5477, 5941, 6137, 6479, 6483, 6489, 6495, 6502, 6728, 6844, 8410],
  [5479, 6485, 6501, 6506, 6508, 9762],
  [5483, 6505, 6507, 6513, 6514, 6854],
  [5501, 5713, 6515, 6518],
  [5503, 5773, 6517, 6519, 6525, 6542, 6544, 6592, 7004, 7124, 7514, 7672, 8092, 8180, 8240, 9590, 9816, 9864, 9888],
  [5507, 6531, 6548, 9822],
  [5519, 5671, 5833, 6433, 6535, 6537, 6543, 6545, 6568, 6724, 6794, 7658, 7742, 9846],
  [5521, 5699, 5993, 6549, 6567, 6573, 6584, 6806, 7304, 8210, 8300, 9130, 9852],
  [5527, 6561, 6579, 6585, 6598, 8230, 9876],
  [5531, 6565, 6591, 6602, 6946, 7282, 7502],
  [5557, 5771, 5899, 6575, 6597, 6603, 6614, 6616, 8270, 9924],
  [5563, 6019, 6595, 6609, 6626, 6628, 6632, 6862, 6956, 7144, 7202, 7228, 7756, 7784, 8290, 8554, 8930, 9730, 9942, 9948, 9972],
  [5569, 5723, 5933, 6127, 6601, 6605, 6621, 6627, 6633, 6638],
  [5573, 6503, 6625, 6639, 6645, 6646, 7348, 8350]
]

private theorem cover_22 : coverMask buckets_22 = 0x100000104100100000000104100100104000004100000000004004100004144004100100104004004104000100104000404000100100000100000004000000000000000000000000000010000000400000000000000000000000000000000000000000000000000000040000000000000000000000000010000000000000000000000400000000000000000000000000000001000000000000001000000040000000000000000000000000000000000000040000000000401000000000000000000000040000000010000040000000000010040000400000410040000401000010000000400000000040001401000000000000001000010000000401000010000000000000000000000000000000000000010000001000400000000000000001000400000000000000001000400000000010000401400000000000000000000000000000000000001000000000010000040000000020001001000400000010000001000010000000000000000000400800000010050000010010040000000000000000401040401000000001440400000070400000011010000000000400000060c71e21422e698708a1a20833c28820ee1ee08338b9832cb0a616328f8a508a9a63c32c29a20cf0a0002a00000000000000000000000200000000000000000200800000000000000000000000000a00000200000000008020200000000800000000000000220000000000000028000000000208020008000000800000000200020a00200800220a20200808828208a00008a08000020a20800a2080820820000000880020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_22 : buckets_22.all checkBucket = true := by
  decide +kernel

private def buckets_23 : List (List ℕ) := [
  [5581, 5909, 6635, 6643, 6651, 6652, 9978],
  [5591, 6655, 6657, 6658, 6784, 7208, 8480, 9010],
  [5623, 5767, 5777, 5809, 5947, 6071, 6662],
  [5639, 5911, 6001, 6193, 6253, 6559, 6663, 6668],
  [5641, 6587, 6665, 6669, 6675, 6676, 7798],
  [5647, 6681, 6686],
  [5651, 6685, 6687, 6693, 6694, 6704, 8380],
  [5653, 6695, 6699, 6712, 8390],
  [5657, 6705, 6718],
  [5659, 6711, 6722, 6736, 6752, 7006, 7052, 7076, 7095, 7174, 7192, 7306, 7384, 7414, 7455, 7568, 7868, 7952, 8036, 8085, 8294, 8420, 8440, 8600, 8624, 8932, 8990, 9230, 9460, 9800, 9940],
  [5669, 6715, 6717, 6723, 6735, 6742],
  [5683, 6259, 6629, 6721, 6725, 6729, 6741, 6746, 7882],
  [5689, 6023, 6727, 6745, 6747, 6772, 7358, 7924],
  [5693, 6753, 6759, 6771, 6778],
  [5701, 5921, 6281, 6755, 6777, 6782],
  [5711, 6775, 6783, 6788, 6848, 7276, 8560],
  [5717, 5891, 6671, 6713, 6785, 6789, 6795, 6796],
  [5737, 6103, 6413, 6801, 6814],
  [5741, 5893, 6227, 6805, 6807, 6813, 6824, 7966, 8530],
  [5743, 6815, 6819, 6826],
  [5749, 6831, 6836],
  [5779, 5917, 5983, 6347, 6835, 6837, 6855, 6856, 6962, 7258, 7942, 7994],
  [5783, 6049, 6843, 6849, 6866, 6872, 7102, 7222, 7268, 7774, 8570],
  [5791, 6845, 6853, 6861, 6867, 6884, 6896, 7612, 8590],
  [5801, 5959, 5969, 5977, 6769, 6811, 6851, 6865, 6873, 6885, 6892, 7138, 8134, 8620, 8650],
  [5807, 6875, 6879, 6897, 6898, 6904, 8630],
  [5813, 5963, 6891, 6903, 6909, 6914, 6928, 6976, 7178, 7215, 7334, 7372, 7412, 7592, 7665, 7696, 7904, 8078, 8176, 8288, 8398, 8512, 8660, 8720, 8806, 9044, 9490, 9620, 9880],
  [5821, 6797, 6895, 6915, 6922, 7634],
  [5827, 5989, 6905, 6921, 6926],
  [5839, 6031, 6331, 6919, 6923, 6925, 6927, 6932],
  [5843, 6933, 6934],
  [5849, 6935, 6938]
]

private theorem cover_23 : coverMask buckets_23 = 0x40000000010000000000000010000000000000000000100000000000000000000000000000000000000000000100000000000000000000000000000000400000010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000100000000400004000000000000010000000000000000000000000000000400000000000000000000100000000000000100400004110000100400004010000000400010000000100000000010000100000404010000000000000000000004100000000000000000000000000010000000000400000000000204000000000100000000004000000400100400010000100000400100000000000000000400000400000000000000000010000000200000004000010000100000100000000000000000000000000008000000000500000010010004000004000000400000010100400000000408100010004400000000400000000408000100000100000000000400000010004000004f1ee8c238798308b0e21ab28388508e8a23833c69a008b0e6182ae6b8308e0e218b2c6980808200000000008000000800000000000000000000000000000000000200000000000000008000800000000000200000820000008000000020000000000000000000000800000008000020000808000020020820208800800000220a00028000000000208800820228200808a00800020a20000208020220800200a2882800080000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_23 : buckets_23.all checkBucket = true := by
  decide +kernel

private def buckets_24 : List (List ℕ) := [
  [5851, 6939, 6945, 6964, 7198, 7316, 7678, 9086],
  [5857, 6239, 6839, 6951, 6975, 6982],
  [5861, 6457, 6955, 6957, 6963, 6988],
  [5867, 6965, 6969, 6981, 6993, 6998],
  [5869, 6985, 6987, 7005, 7012, 7016, 7024, 7618, 8204, 8770, 8780],
  [5879, 6995, 6999, 7011, 7022],
  [5881, 6107, 6119, 6383, 7007, 7017, 7029, 7034, 7036, 8218],
  [5897, 6187, 6881, 7015, 7023, 7047, 7048, 7298, 7544, 7744, 7766, 7832, 8096, 8228, 8602, 8810, 8900, 9200, 9430, 9680, 9790],
  [5903, 7021, 7041, 7054],
  [5923, 6059, 7025, 7053, 7058, 7064, 7366, 7486, 8428, 8830, 8918],
  [5927, 6077, 7045, 7049, 7055, 7059, 7065, 7066],
  [5939, 6109, 6523, 7071, 7077, 7078, 7088, 8860],
  [5953, 6169, 6233, 6289, 6937, 7075, 7082],
  [5981, 6157, 6179, 6341, 7083, 7089, 7094, 7096, 8870],
  [5987, 6487, 6979, 7085, 7101, 7105, 7107, 7108, 7136, 7582, 7748, 8302, 8344, 8920],
  [6007, 6161, 6191, 6589, 7113, 7114],
  [6011, 6611, 6647, 7115, 7118],
  [6029, 6539, 7119, 7125, 7132, 7498, 7562, 7876, 8950],
  [6037, 7131, 7137, 7142],
  [6043, 7135, 7143, 7148],
  [6047, 7145, 7149, 7155, 7156],
  [6053, 6403, 6443, 7063, 7161, 7162, 7898],
  [6067, 6677, 7163, 7165, 7166],
  [6073, 6371, 6877, 7091, 7167, 7173, 7184, 7232, 7395, 7424, 7684, 7888, 8980, 9040, 9280, 9860],
  [6079, 7175, 7179, 7185, 7186, 7426, 8386],
  [6089, 7189, 7191, 7203, 7204, 7425, 7474, 7564, 7676, 7852, 7875, 7964, 8414, 8456, 8866, 9050, 9250, 9394, 9500, 9548],
  [6091, 7195, 7197, 7209, 7214],
  [6101, 6617, 7205, 7221, 7226, 7396, 7636],
  [6113, 6511, 7133, 7225, 7227, 7234, 7264, 7718, 9080],
  [6121, 6283, 6743, 7147, 7233, 7239, 7244],
  [6131, 7235, 7246],
  [6133, 7251, 7256, 9070]
]

private theorem cover_24 : coverMask buckets_24 = 0x100000000000000000400000000000000000000000000100000000000000000000000000000000100000000000100000000000000000400000000400000000000000000000000000010000000400000000000100000000000000000000000000004100400004010000000000000010000000400000014000100000004410000000400004000000100400000000000000000000000000000000000000000400000000000000000000000000000000000100000010004000000400000000010000000000400000000000000000100400100000000000000000000000000100000000000000000000000000000000100000000000000004010018000010000100000000000000004000110000004000000010500000000010000400000000400014000100000000000400400400000000000700000018000000400000000000100004000000010108508f0e20423868a708a0ee183ac3b820ce1a214b2c68878ce3a21423e398a0ca1a68823828820a0000000000000220000000008000000000000000000000008000000000000000200000008000000208000020000000000008000800800000800000020008000000000800008008000000200000000000020800000000008200000000008808020220000028028228200a00a2080820882020000880000820000002000800880000820002802822080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_24 : buckets_24.all checkBucket = true := by
  decide +kernel

private def buckets_25 : List (List ℕ) := [
  [6143, 7255, 7257, 7262],
  [6151, 6313, 7259, 7263, 7274, 8498],
  [6163, 6241, 6319, 6463, 6787, 7265, 7269, 7275, 7286, 7288, 7526, 7598, 9110],
  [6173, 7281, 7287, 7292],
  [6197, 6401, 6809, 7217, 7285, 7293, 7312, 7328, 7786, 9140, 9160],
  [6199, 7231, 7295, 7299, 7305, 7318, 7682],
  [6203, 7311, 7315, 7324, 7442, 8074],
  [6211, 6509, 7317, 7329, 7335, 7342],
  [6217, 6407, 6467, 6613, 7323, 7346, 7352, 7622, 7828, 7982, 8582, 8596, 9190],
  [6221, 7301, 7325, 7341, 7347, 7353, 7354],
  [6229, 6593, 7273, 7337, 7345, 7359, 7365, 7371, 7376, 7708, 7755, 8272, 9220, 9400],
  [6247, 6437, 6773, 6929, 7355, 7375, 7377, 7382],
  [6257, 6439, 7383, 7388],
  [6263, 7385, 7389, 7394, 7408, 7654, 7772, 7912, 8638, 8722, 9016, 9260, 9338, 9890],
  [6269, 6431, 6631, 6799, 7401, 7402],
  [6271, 7405, 7407, 7413, 7418, 8666],
  [6277, 7415, 7419, 7432, 7456, 7552, 7922, 8024, 9290, 9320, 9440],
  [6287, 7431, 7437, 7438],
  [6299, 7343, 7435, 7443, 7444, 7688, 8086, 8206, 8708, 9610],
  [6301, 6493, 6541, 6941, 7357, 7399, 7445, 7449, 7454],
  [6311, 7461, 7466, 7468, 7472, 9340],
  [6317, 7465, 7467, 7478],
  [6323, 7469, 7473, 7484],
  [6329, 6583, 7475, 7479, 7485, 7492, 7496, 7605, 7738, 7844, 8056, 8138, 8164, 8216, 8295, 8764, 8792, 8848, 9370, 9464, 9646],
  [6337, 6497, 6499, 6707, 6749, 7429, 7491, 7497, 7508],
  [6343, 7495, 7503, 7515, 7516],
  [6353, 6533, 7505, 7509, 7521, 7522, 7528, 9410],
  [6359, 7511, 7525, 7527, 7534],
  [6361, 6527, 7427, 7533, 7538],
  [6367, 7535, 7539, 7545, 7556, 7802],
  [6373, 7441, 7551, 7557, 7558],
  [6379, 7553, 7563, 7569, 7575, 7576, 7874, 8018, 8338, 8834]
]

private theorem cover_25 : coverMask buckets_25 = 0x400000000000000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000010000010000000401000000040000001400010000000400000010000000001000000040000001000010000000400000000000000000000001000000000000000000000000000000000000000001000400000000010000001000000000040010000000000400000040000000001000400000000000000000000400000000000000000000000000000000000000040000000000800001000000000000010040000000001000000400000000000040040001000000010400000000400000000000000401000000000400000010001000000400040010000800040000001000010400000040000000400020400001820873820ce1e618b2839830cb3e21423e69a80ca1a68432c38820af0ee28338698228b1e20e22ca800000800200000000000000000000000000000000000000000000000000000000000000000000200200000000000000000000000000000200800800200000200000000008000000000000000000800020000200800000000020208000200a20000008800000a08000008200000820828200820208a28028008020a08200820020220808a0000020080080800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_25 : buckets_25.all checkBucket = true := by
  decide +kernel

private def buckets_26 : List (List ℕ) := [
  [6389, 6641, 7139, 7555, 7565, 7581, 7586, 7958, 9470],
  [6397, 6557, 7567, 7585, 7587, 7594, 8242, 8876],
  [6421, 6623, 6817, 7051, 7579, 7593, 7595, 7599, 7604, 8404, 9550],
  [6427, 6739, 7073, 7483, 7606],
  [6449, 6821, 7611, 7623, 7624, 7648, 7946, 8126, 9530, 9560],
  [6451, 7615, 7617, 7628],
  [6469, 7117, 7625, 7629, 7635, 7642, 7918, 8132],
  [6473, 7641, 7646, 8426],
  [6481, 6649, 6683, 6697, 7033, 7645, 7647, 7652, 7664, 9580],
  [6491, 7653, 7659, 7666, 7906],
  [6521, 6667, 6757, 7655, 7671, 7677, 7683, 7689, 7694, 7712, 7808, 7905, 7936, 7954, 7995, 8194, 8296, 8415, 8432, 8492, 8528, 8536, 8925, 8974, 9152, 9184, 9640, 9650, 9700, 9724, 9758, 9760, 9856, 9920],
  [6529, 6859, 7657, 7667, 7675, 7685, 7695, 7702],
  [6547, 6953, 7183, 7609, 7701, 7706, 9002],
  [6551, 7637, 7705, 7707, 7724],
  [6553, 6731, 6751, 7111, 7267, 7651, 7693, 7713, 7719, 7725, 7726],
  [6563, 7715, 7731, 7732, 7736, 8062, 8084, 9212, 9670],
  [6569, 7733, 7735, 7749, 7754, 8188],
  [6571, 7737, 7743, 7761, 7762, 7768, 8558, 9058],
  [6577, 7679, 7745, 7767, 7778, 7792, 8066, 8284, 8476, 8505, 9128, 9710],
  [6581, 7249, 7765, 7773, 7785, 7796, 9740, 9842],
  [6599, 6973, 7775, 7777, 7779, 7791, 7804, 8122],
  [6607, 6767, 7271, 7381, 7795, 7797, 7803, 7809, 7814, 7816, 9770],
  [6619, 7721, 7805, 7815, 7822],
  [6637, 7821, 7833, 7834, 8234, 9142],
  [6653, 6847, 7825, 7827, 7838],
  [6659, 7763, 7835, 7839, 7845, 7846, 7856, 8236, 8668, 9820, 9850],
  [6661, 6913, 7843, 7847, 7851, 7857, 7858, 7864, 9830],
  [6673, 6931, 7855, 7862],
  [6679, 7241, 7863, 7869, 7881, 7886, 8632, 8715, 9296],
  [6689, 7123, 7865, 7887, 7892],
  [6691, 7885, 7893, 7894],
  [6701, 7087, 7819, 7889, 7895, 7899, 7911, 7916, 9226]
]

private theorem cover_26 : coverMask buckets_26 = 0x100000000000000010404004010000000000004014000100010004010000000400004010000000000000010000100400004000000000000004000000000000000000000000000000000000000000100000000000000000400100000010000000100400100000000000000000400000000000004000000400000000000200000000000100000000000000000000000000000000000000008000000000010000000010000000000000000004000010100000200100010000000000104008010000000000000000000000000010010000000000414000000000410000000000000104400000000100004400000000000000008000000004404010000508608f2e20023c788e8ce0a69c33839820ea1ae042283b8728b0e60e228a88d0ab9e62833828a508e0e2800a00800000000000000000800000000000000000000000020000000000000000000000000008800020200000000000000800000000008000820800000800200000800020000000000000020000200000800020000000000000800800000220000000000008020800808000000220a08820828220220008800808000220a08228800020200000008020220000a0000082000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_26 : buckets_26.all checkBucket = true := by
  decide +kernel

private def buckets_27 : List (List ℕ) := [
  [6703, 7915, 7917, 7928, 8174, 8308, 8326, 8606, 8734, 8756, 8954, 9196, 9254, 9268, 9614, 9910, 9950, 9982],
  [6709, 7923, 7934],
  [6719, 7925, 7929, 7935, 7948],
  [6733, 6887, 6893, 6989, 7157, 7403, 7931, 7941, 7947, 7953, 7959, 7965, 7972, 7976, 7984, 8684, 9352, 9970, 9980],
  [6737, 6901, 7061, 7861, 7945, 7971, 7978],
  [6761, 6943, 7319, 7955, 7975, 7977, 7983, 7988],
  [6763, 7447, 7973, 7989, 7996, 8474],
  [6779, 7903, 7985, 8001, 8002, 8032, 8282, 8534, 8822, 8888, 10000],
  [6781, 7037, 8005, 8006],
  [6791, 8007, 8012],
  [6793, 8013, 8014],
  [6803, 8015, 8019, 8025, 8026],
  [6823, 6889, 7009, 7201, 7987, 8029, 8031, 8037, 8038, 8048],
  [6827, 7003, 8035, 8042, 8044],
  [6829, 7153, 7397, 8041, 8043, 8054],
  [6833, 7513, 8045, 8049, 8055, 8068, 8072, 8128, 8265, 8342, 8362, 8385, 8468, 8584, 8588, 8636, 8762, 8816, 8944, 9135, 9422, 9436, 9506, 9555, 9632],
  [6841, 7067, 7099, 7423, 8061, 8073, 8098, 8104, 8366, 8464, 8648],
  [6857, 8065, 8067, 8091, 8102],
  [6863, 8075, 8079, 8103, 8108],
  [6869, 7031, 7199, 8095, 8097, 8109, 8114, 8116, 8374, 8788, 9478],
  [6871, 8099, 8115, 8144, 8378],
  [6883, 7093, 7277, 8105, 8113, 8121, 8127, 8145, 8146, 8152, 8626],
  [6899, 7327, 8125, 8133, 8151, 8156],
  [6907, 7097, 7601, 8057, 8135, 8139, 8158],
  [6911, 8155, 8157, 8163, 8168, 8446, 8494, 8998, 9064],
  [6917, 7081, 7141, 7361, 7501, 8071, 8165, 8169, 8175, 8182],
  [6947, 8177, 8181, 8186, 9562],
  [6949, 8185, 8187, 8192, 8224, 8704, 8738],
  [6959, 7291, 8193, 8198],
  [6961, 7223, 8195, 8199, 8205, 8211, 8212, 8702, 9386],
  [6967, 8215, 8217, 8222],
  [6971, 8223, 8229, 8235, 8248, 9604]
]

private theorem cover_27 : coverMask buckets_27 = 0x1000050040000400000000040000000000000000000000000000000000000000000000000000000000000000000010000401000000000040800000000000400000040000000001000400000000400000001000000000000000000001000400000000000001000000000000000800000000000000001000000000000000040000000000401000000000000010000000000000000410000001000000410000440000001400010000000010010040000400011000000000000400000000040000411000040000000000000020440440000400040001000000400020001000821c29820cb0e62c328798708a1a21e33ce88008b9a22c33e69a608f0e6103b87b8208a1a20cb282800800000000020000000000000000000000000000000000000000000000000000000000000000200000000000000000000020020000000000000800000800008200000000200000000808000000800200000000000008000028000000000220020000000000a20020008200000208000020800200008828028800000208828228800a08200020228800008028028000a0000022000802080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_27 : buckets_27.all checkBucket = true := by
  decide +kernel

private def buckets_28 : List (List ℕ) := [
  [6977, 7181, 8141, 8183, 8225, 8241, 8252],
  [6983, 8239, 8245, 8247, 8253, 8254],
  [6991, 7391, 8255, 8258, 8264, 8996, 9688],
  [6997, 7169, 8259, 8266],
  [7001, 7171, 7279, 7711, 8271, 8276],
  [7013, 7463, 8275, 8277, 8278],
  [7019, 8281, 8283, 8306, 8312, 8618, 9674],
  [7027, 8197, 8285, 8289, 8307, 8314, 8642],
  [7039, 7631, 8301, 8313, 8318, 9022, 9716],
  [7043, 8305, 8319, 8324, 8336, 8384, 8692, 8745, 8908, 9328],
  [7057, 7289, 8315, 8325, 8332],
  [7069, 8323, 8331, 8337, 8348],
  [7079, 7261, 7531, 8335, 8343, 8349, 8354, 8356, 8368, 8614, 8732, 8854, 8968, 9074, 9772],
  [7103, 7799, 8267, 8345, 8355, 8392, 8416, 8786, 9218],
  [7109, 7709, 8361, 8379, 8396, 8942],
  [7121, 7339, 8309, 8365, 8367, 8402, 8408, 8662, 8686, 8758, 8804, 9262, 9284, 9814, 9898],
  [7127, 8373, 8397, 8421, 8422],
  [7129, 7303, 7363, 7543, 8375, 8391, 8427, 8434],
  [7151, 7313, 7409, 8393, 8395, 8403, 8438],
  [7159, 8351, 8405, 8409, 8439, 8444],
  [7177, 7367, 7379, 7453, 7633, 8425, 8433, 8445, 8452, 8576, 8878, 8924, 9112, 9178, 9256, 9345, 9568, 9884, 9968],
  [7187, 7787, 7943, 8435, 8451, 8458],
  [7193, 7909, 8437, 8449, 8455, 8457, 8462],
  [7207, 7373, 7421, 7471, 7619, 7813, 8407, 8463, 8482, 8488, 8774, 9416],
  [7211, 8465, 8469, 8475, 8486],
  [7213, 8481, 8504, 9926],
  [7219, 7387, 8485, 8487, 8506],
  [7229, 7439, 8477, 8493, 8516],
  [7237, 8495, 8499, 8517, 8518],
  [7243, 8511, 8522, 8524],
  [7247, 8515, 8523, 8535, 8542, 8798],
  [7253, 8525, 8529, 8541, 8546, 8548, 8552, 9308]
]

private theorem cover_28 : coverMask buckets_28 = 0x10000000000400000040010000000000000000040000000001000000000000010000001000400000000000000000000000001000000000000000000000000000000000000010000000000000000020001000010000010000041000000000400000000040000000000000001000000000400000000000040000010000001000000400010001000000040000040000000000010400400400040020010000000001040000040000400000440000000010000011460823c788508a1e62822c69a30ee0a6103ac3b8108a1a21cb2839838cf2e20022a788d0cf0a2800200000020008000000000200000000000000000000000000000000000000000000000008000000020000000000000000000000020008008000000000000000000a00000000000000000028008000000000000000000800800000000000000808020008000200200008808208800000800000200800200800020208820200828800208220a0080800002820020800000802002000880080820022080820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_28 : buckets_28.all checkBucket = true := by
  decide +kernel

private def buckets_29 : List (List ℕ) := [
  [7283, 7613, 7997, 8107, 8533, 8545, 8547, 8564],
  [7297, 7769, 7891, 8491, 8553, 8559, 8565, 8566],
  [7307, 8519, 8555, 8571, 8572, 8858, 9082],
  [7309, 7493, 8569, 8575, 8577, 8578, 8608, 9146],
  [7321, 8063, 8583, 8589, 8594, 9334],
  [7331, 8585, 8595, 8612, 9482],
  [7333, 8561, 8601, 8607, 8613, 8619, 8625, 8644, 8656, 8672, 8775, 8835, 8906, 8938, 9009, 9028, 9052, 9062],
  [7349, 7519, 7627, 8605, 8631, 8654, 8836, 9158, 9176, 9214, 9272, 9405, 9412, 9424, 9526, 9592, 9765, 9975],
  [7351, 7771, 7969, 8615, 8635, 8637, 8643, 8645, 8655, 8674],
  [7369, 7837, 8649, 8673, 8678],
  [7393, 7571, 7751, 7871, 8021, 8129, 8603, 8661, 8667, 8679, 8685, 8696],
  [7411, 8617, 8665, 8675, 8687, 8691, 8697, 8698],
  [7417, 8047, 8659, 8671, 8695, 8703, 8714, 8716, 8768, 9248, 9316],
  [7433, 7597, 8173, 8701, 8709, 8721, 8726, 8728, 9154],
  [7451, 8705, 8725, 8727, 8733, 8744, 8752, 9106, 9116, 9164, 9802],
  [7457, 7661, 8723, 8729, 8735, 8739, 8746],
  [7459, 7939, 8751, 8757, 8776, 9658],
  [7477, 7697, 8755, 8763, 8782],
  [7481, 8765, 8769, 8787, 8794, 9542],
  [7487, 8771, 8781, 8799, 8805, 8812, 9075, 9292, 9922],
  [7489, 7663, 8743, 8785, 8793, 8811, 8818, 8824],
  [7499, 8789, 8795, 8815, 8817, 8823, 8828],
  [7507, 7781, 8261, 8825, 8827, 8829, 8841, 8842, 8864, 8896, 9118, 9165, 9418, 9452, 9776],
  [7517, 7801, 8845, 8846, 8978, 9746],
  [7523, 8847, 8852],
  [7529, 7961, 8303, 8853, 8855, 8865, 8872],
  [7537, 8859, 8877, 8882, 8884, 9238, 9812],
  [7541, 7729, 8871, 8883, 8894],
  [7547, 8875, 8889, 8895, 8902, 8912],
  [7549, 8813, 8885, 8901, 8914, 9202],
  [7559, 8897, 8905, 8907, 8926],
  [7561, 7739, 7747, 7783, 7807, 7859, 7999, 8203, 8327, 8869, 8911, 8913, 8919, 8931, 8936, 9698]
]

private theorem cover_29 : coverMask buckets_29 = 0x800000000000040000000000000000000000000010040000010020000400000000000400000000040000000000000001000000000000400040000000000400000010000001041020000000000000000040001000001000010000010040000040040000010030440400000050040000040800401000001000020000000400000000050840878e63c23c29a30cb0e6183b86b8208e2a618b28298588a3ea1422a788a0cf8a29c23828820ab1aa0c22869a728a0a0020008000000800000000000000000000000000000000000000008000008000000000200000000000000800000020000000000200000800000000008000800000200000a00000020200000800000000000800008008000020000000820000a00a00008808020000000200000000a00000000800200020000008028028220208a00808228220000a08000200020800020000020000a0002802002802000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_29 : buckets_29.all checkBucket = true := by
  decide +kernel

private def buckets_30 : List (List ℕ) := [
  [7573, 8915, 8937, 8943, 8948],
  [7577, 8935, 8949, 8955, 8956],
  [7583, 8945, 8961, 8962, 8992, 9088, 9266, 9512, 9554, 9656, 9878, 9944],
  [7589, 8965, 8966],
  [7591, 8967, 8972],
  [7603, 7831, 8371, 8973, 8979, 8984, 9476],
  [7607, 8975, 8985, 8986],
  [7621, 7981, 8987, 8991, 9004, 9008],
  [7639, 7811, 8381, 8995, 8997, 9014, 9362, 9538],
  [7643, 7849, 9003, 9015, 9026, 9032, 9056, 9622],
  [7649, 8143, 9005, 9021, 9027, 9034],
  [7669, 8027, 8939, 9025, 9033, 9038],
  [7673, 8953, 9035, 9039, 9045, 9046, 9988],
  [7681, 7913, 7967, 8333, 8459, 9051, 9068, 9322],
  [7687, 9055, 9057, 9063, 9076, 9374, 9398, 9454, 9652, 9854],
  [7691, 9061, 9065, 9069, 9087, 9092, 9104],
  [7699, 7897, 8981, 9081, 9093, 9094],
  [7703, 8591, 9085, 9095, 9098],
  [7717, 8359, 9099, 9105, 9122, 9124, 9136, 9932],
  [7723, 8503, 9111, 9117, 9129, 9134],
  [7727, 9115, 9123, 9141, 9148],
  [7741, 8033, 9023, 9125, 9145, 9147, 9153, 9159, 9166, 9434, 9752],
  [7753, 8119, 8189, 9037, 9155, 9163, 9171, 9172, 9958],
  [7757, 8411, 9175, 9177, 9182],
  [7759, 9183, 9188, 9628],
  [7789, 7957, 8227, 8279, 9079, 9139, 9185, 9189, 9194],
  [7793, 9191, 9195, 9206, 9208, 9494],
  [7817, 7979, 7991, 8003, 9107, 9201, 9207, 9219, 9224, 9232, 9344, 9435, 9472, 9728, 9766, 9928, 9945],
  [7823, 9121, 9205, 9213, 9225, 9236],
  [7829, 8489, 9215, 9231, 9242, 9244, 9514, 9706],
  [7841, 7921, 9235, 9237, 9243, 9255, 9274, 9826],
  [7853, 8023, 8077, 8149, 8347, 9149, 9245, 9249, 9261, 9278]
]

private theorem cover_30 : coverMask buckets_30 = 0x1000000040030011000000000000400000400000040000000000000040010000010000040000000000011000001040000000000000000400040000050000400011000040000c00000000400000400400010000040000000000440420823c398308a1e20cb2c298488a3a29423e288b0cf1a29032a38860ef0ea0c138298f28b0e61a328a800008000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000800200000008000000000008000000200800800800200000000000008000000000000800000000200000000020800000800000000020000000000208800008008028008020000000020200020000000000220200a08208000220000000a20020008820008808820220000208800020008800a0822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_30 : buckets_30.all checkBucket = true := by
  decide +kernel

private def buckets_31 : List (List ℕ) := [
  [7867, 8153, 8657, 9265, 9267, 9273, 9285, 9286, 9676, 9735],
  [7873, 8051, 9275, 9279, 9291, 9298, 9304, 9686],
  [7877, 8257, 9295, 9297, 9302],
  [7879, 9303, 9314],
  [7883, 9305, 9309, 9315, 9326],
  [7901, 8083, 8341, 9317, 9321, 9332, 9844],
  [7907, 8207, 8567, 9325, 9327, 9333, 9339, 9346, 9376, 9962],
  [7919, 8131, 9233, 9331, 9335, 9351, 9356],
  [7927, 8159, 8593, 8833, 9247, 9269, 9355, 9357, 9358],
  [7933, 9361, 9363, 9364, 9368, 9638, 9694, 9734, 9796, 9956],
  [7937, 9365, 9369, 9375, 9382, 9392],
  [7949, 9373, 9381, 9387, 9388, 9682],
  [7951, 9385, 9393, 9399, 9404],
  [7963, 8137, 8417, 9289, 9395, 9401, 9406],
  [7993, 8213, 8483, 8767, 9411, 9417, 9428, 9718, 9976],
  [8009, 8201, 8251, 9359, 9415, 9423, 9429, 9442, 9448, 9994],
  [8011, 9425, 9441, 9446],
  [8017, 9443, 9445, 9447, 9453, 9458],
  [8039, 8551, 9455, 9459, 9465, 9466],
  [8053, 8339, 9471, 9484, 9488, 9536],
  [8059, 8441, 9475, 9477, 9495, 9496],
  [8069, 8249, 8299, 8531, 8749, 9367, 9457, 9483, 9502],
  [8081, 8899, 9485, 9489, 9508, 9782, 9916],
  [8087, 9499, 9501, 9513, 9518, 9794],
  [8089, 9503, 9505, 9507, 9519, 9524],
  [8093, 9515, 9525, 9532],
  [8101, 8401, 8921, 8993, 9531, 9537, 9544],
  [8111, 9535, 9543, 9549, 9556],
  [8117, 8321, 8801, 8957, 9541, 9545, 9561, 9566],
  [8123, 9251, 9565, 9567, 9572, 9584, 9964],
  [8147, 8399, 8653, 9573, 9574],
  [8161, 8357, 8959, 9527, 9575, 9578]
]

private theorem cover_31 : coverMask buckets_31 = 0x40001001410000000001000000000000000001000000000001400400000000000c000400000404410000000004000000000000104f0e21023a398b0ca1ae9833828860ea1ee00328288528b1a61a3baf88408b8e22c23c68a608a2a0008800200000000000000000000000000000000000000000000000000000000000200000000a00000000200000800000000000000020000000200000000800020000000000000000000000220000000000000020000008000800008000000000008000000000200000200028000000000200028000200000800000000020a00000000208200000000028208020808208020228a00200828008000020a00020000000800a00220808008200008a2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_31 : buckets_31.all checkBucket = true := by
  decide +kernel

private def buckets_32 : List (List ℕ) := [
  [8167, 9579, 9585, 9586],
  [8171, 9581, 9591, 9596],
  [8179, 8497, 9583, 9595, 9597, 9598],
  [8191, 8413, 8579, 8879, 9602, 9608, 9616, 9664],
  [8209, 8383, 9031, 9569, 9603, 9615, 9626],
  [8219, 8473, 8683, 9605, 9609, 9625, 9633, 9634],
  [8221, 9053, 9621, 9639, 9644],
  [8231, 9627, 9645, 9662],
  [8233, 8471, 9611, 9635, 9651, 9657, 9668],
  [8237, 9653, 9655, 9663, 9669, 9675, 9692],
  [8243, 9665, 9681, 9704, 9712],
  [8263, 9097, 9685, 9687, 9693, 9699, 9705, 9722],
  [8269, 8453, 9695, 9711, 9723, 9736],
  [8273, 9709, 9715, 9717, 9729, 9742],
  [8287, 8479, 8507, 8587, 8759, 8983, 9119, 9667, 9725, 9737, 9741, 9748],
  [8291, 9745, 9747, 9754],
  [8293, 9753, 9764],
  [8297, 9755, 9759, 9778, 9784],
  [8311, 9771, 9788],
  [8317, 8509, 8557, 8717, 8797, 9751, 9775, 9777, 9783, 9789, 9795, 9806, 9808, 9824],
  [8329, 8857, 9779, 9785, 9801, 9807, 9818],
  [8353, 8621, 8891, 9805, 9813, 9819, 9825, 9832],
  [8363, 9815, 9831, 9836],
  [8369, 8549, 9821, 9835, 9837, 9838],
  [8377, 9823, 9843, 9848],
  [8387, 9229, 9845, 9849, 9855, 9862, 9872],
  [8389, 8873, 9793, 9861, 9866, 9868],
  [8419, 8651, 8711, 9113, 9865, 9867, 9874],
  [8423, 8809, 9873, 9879, 9885, 9886],
  [8429, 8611, 8639, 9875, 9891, 9892, 9896, 9904],
  [8431, 9877, 9897, 9902],
  [8443, 9889, 9895, 9903, 9908]
]

private theorem cover_32 : coverMask buckets_32 = 0x11c39a60af1e6083287983aca1e20a338e88108e9a63022c29a308b0a2083bc2a8308e0e218b2c7886a80200000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000008200020000000000200000800000000000800000000000000000000008008200020000000000020020000000008000000000208000000800000008008000200800000808000020200000000028020000828000200800a0882000002882020802000002002080022880022080000822802802000080080880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_32 : buckets_32.all checkBucket = true := by
  decide +kernel

private def buckets_33 : List (List ℕ) := [
  [8447, 9905, 9909, 9914],
  [8461, 8633, 9863, 9911, 9915, 9933, 9934, 9952],
  [8467, 8773, 9919, 9921, 9927, 9938],
  [8501, 9217, 9925, 9939, 9946],
  [8513, 9935, 9951, 9974],
  [8521, 9383, 9947, 9955, 9957, 9963, 9986, 9992],
  [8527, 9965, 9969, 9998],
  [8537, 8947, 9961, 9981, 9999],
  [8539, 9985, 9987],
  [8543, 9993],
  [8563, 9427, 9989, 9995],
  [8573, 8843, 8903],
  [8581, 8777, 9449, 9559],
  [8597, 8791],
  [8599],
  [8609, 9101],
  [8623, 9347],
  [8627, 9493],
  [8629],
  [8641, 8851],
  [8647, 8917, 9197],
  [8663],
  [8669],
  [8677],
  [8681, 9019],
  [8689],
  [8693, 8881],
  [8699],
  [8707, 8909],
  [8713, 9131, 9451],
  [8719],
  [8731]
]

private theorem cover_33 : coverMask buckets_33 = 0xcb2e20422a298c0ce0a28ca200000000008000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000020000000000a00000800000000008000000008000000000000000000000000000000020000200000000000000008000000200000000000000000000800000000000000000800000020208000020000000808000000000000800220000000000800820808220220208000820228800200a00020200800008a0082020020000000082000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_33 : buckets_33.all checkBucket = true := by
  decide +kernel

private def buckets_34 : List (List ℕ) := [
  [8737, 8927, 9077, 9299],
  [8741, 8977],
  [8747],
  [8753, 9253],
  [8761, 9083, 9647],
  [8779],
  [8783],
  [8803, 8989, 9223, 9529],
  [8807, 9691],
  [8819],
  [8821, 9017, 9073, 9329, 9713],
  [8831],
  [8837, 9071],
  [8839],
  [8849, 9193],
  [8861, 9047, 9607],
  [8863, 9757],
  [8867],
  [8887, 9089, 9143],
  [8893],
  [8923, 9469],
  [8929, 9659],
  [8933],
  [8941],
  [8951, 9169],
  [8963],
  [8969, 9481],
  [8971],
  [8999, 9167, 9179, 9407],
  [9001, 9211, 9287, 9571],
  [9007, 9763],
  [9011]
]

private theorem cover_34 : coverMask buckets_34 = 0x820000000000200000800000008008000000000800000000800000000020000000000020020000000000000008000000000000000000200000008008000000020000000800800020008028000008000000000000208228000008000000208828020020a08008020228800000020800008a00200a0802800880000880002020822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_34 : buckets_34.all checkBucket = true := by
  decide +kernel

private def buckets_35 : List (List ℕ) := [
  [9013],
  [9029, 9259],
  [9041, 9307, 9557],
  [9043],
  [9049, 9263, 9971],
  [9059],
  [9067, 9977],
  [9091, 9271, 9841],
  [9103, 9301, 9673],
  [9109, 9313, 9353],
  [9127, 9389, 9707, 9893],
  [9133],
  [9137],
  [9151, 9671],
  [9157],
  [9161],
  [9173],
  [9181, 9517],
  [9187, 9379],
  [9199, 9637],
  [9203],
  [9209],
  [9221, 9509, 9809, 9997],
  [9227],
  [9239],
  [9241, 9599, 9683],
  [9257, 9487],
  [9277],
  [9281, 9553],
  [9283],
  [9293],
  [9311, 9641]
]

private theorem cover_35 : coverMask buckets_35 = 0x20000208000000000000000000200000000000020000000200000000000000000000000008000008028000000220000000008000000000220000000020200000800000000000000000000000200800000200000000028820200a20808a00028008200208800820200220800220800020800800000808020a0020002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_35 : buckets_35.all checkBucket = true := by
  decide +kernel

private def buckets_36 : List (List ℕ) := [
  [9319, 9409],
  [9323],
  [9337, 9523, 9589],
  [9341],
  [9343],
  [9349],
  [9371, 9563, 9577, 9593, 9703, 9899],
  [9377, 9979],
  [9391],
  [9397, 9617, 9937],
  [9403],
  [9413, 9773],
  [9419],
  [9421],
  [9431],
  [9433, 9731],
  [9437],
  [9439],
  [9461, 9913],
  [9463],
  [9467],
  [9473],
  [9479],
  [9491, 9827],
  [9497, 9761],
  [9511, 9701, 9959],
  [9521, 9727, 9799],
  [9533],
  [9539],
  [9547],
  [9551],
  [9587, 9847]
]

private theorem cover_36 : coverMask buckets_36 = 0x800008000020000020008000000000000800008000000800000200200000008800000a00000000000000000000200000228020008008808200a00800208008208a00000a28028220820800208000020a2000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_36 : buckets_36.all checkBucket = true := by
  decide +kernel

private def buckets_37 : List (List ℕ) := [
  [9601, 9797, 9881],
  [9613],
  [9619],
  [9623],
  [9629, 9853],
  [9631],
  [9643],
  [9649, 9953],
  [9661, 9869, 9917],
  [9677],
  [9679],
  [9689],
  [9697],
  [9719],
  [9721, 9943],
  [9733],
  [9739],
  [9743],
  [9749],
  [9767],
  [9769, 9983],
  [9781],
  [9787],
  [9791],
  [9803, 9991],
  [9811],
  [9817],
  [9829],
  [9833],
  [9839],
  [9851],
  [9857]
]

private theorem cover_37 : coverMask buckets_37 = 0x808000000200800000200000000200200228008220020808208820028000208820028000020200a00020020800a0882002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_37 : buckets_37.all checkBucket = true := by
  decide +kernel

private def buckets_38 : List (List ℕ) := [
  [9859],
  [9871],
  [9883],
  [9887],
  [9901],
  [9907],
  [9923],
  [9929],
  [9931],
  [9941],
  [9949],
  [9967],
  [9973]
]

private theorem cover_38 : coverMask buckets_38 = 0x20800020200a0800082000880080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

private theorem order_38 : buckets_38.all checkBucket = true := by
  decide +kernel

private def buckets : List (List ℕ) :=
  (((((buckets_0 ++ buckets_1) ++ (buckets_2 ++ buckets_3)) ++ ((buckets_4 ++ buckets_5) ++ (buckets_6 ++ (buckets_7 ++ buckets_8)))) ++ (((buckets_9 ++ buckets_10) ++ (buckets_11 ++ (buckets_12 ++ buckets_13))) ++ ((buckets_14 ++ buckets_15) ++ (buckets_16 ++ (buckets_17 ++ buckets_18))))) ++ ((((buckets_19 ++ buckets_20) ++ (buckets_21 ++ (buckets_22 ++ buckets_23))) ++ ((buckets_24 ++ buckets_25) ++ (buckets_26 ++ (buckets_27 ++ buckets_28)))) ++ (((buckets_29 ++ buckets_30) ++ (buckets_31 ++ (buckets_32 ++ buckets_33))) ++ ((buckets_34 ++ buckets_35) ++ (buckets_36 ++ (buckets_37 ++ buckets_38))))))

private theorem append_cover {C D : List (List ℕ)} {a b : ℕ}
    (hC : coverMask C = a) (hD : coverMask D = b) :
    coverMask (C ++ D) = a ||| b :=
  (coverMask_append C D).trans (congrArg₂ (· ||| ·) hC hD)

private theorem append_order {C D : List (List ℕ)}
    (hC : C.all checkBucket = true) (hD : D.all checkBucket = true) :
    (C ++ D).all checkBucket = true := by
  simp only [List.all_append, hC, hD, Bool.and_self]

set_option maxHeartbeats 2000000 in
private theorem buckets_cover : coverMask buckets = (2^10000 - 1) <<< 1 := by
  have h :=
    (append_cover
      (append_cover
        (append_cover
          (append_cover
            (append_cover cover_0 cover_1)
            (append_cover cover_2 cover_3))
          (append_cover
            (append_cover cover_4 cover_5)
            (append_cover
              cover_6
              (append_cover cover_7 cover_8))))
        (append_cover
          (append_cover
            (append_cover cover_9 cover_10)
            (append_cover
              cover_11
              (append_cover cover_12 cover_13)))
          (append_cover
            (append_cover cover_14 cover_15)
            (append_cover
              cover_16
              (append_cover cover_17 cover_18)))))
      (append_cover
        (append_cover
          (append_cover
            (append_cover cover_19 cover_20)
            (append_cover
              cover_21
              (append_cover cover_22 cover_23)))
          (append_cover
            (append_cover cover_24 cover_25)
            (append_cover
              cover_26
              (append_cover cover_27 cover_28))))
        (append_cover
          (append_cover
            (append_cover cover_29 cover_30)
            (append_cover
              cover_31
              (append_cover cover_32 cover_33)))
          (append_cover
            (append_cover cover_34 cover_35)
            (append_cover
              cover_36
              (append_cover cover_37 cover_38))))))
  exact h.trans (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem buckets_order : buckets.all checkBucket = true :=
  (append_order
    (append_order
      (append_order
        (append_order
          (append_order order_0 order_1)
          (append_order order_2 order_3))
        (append_order
          (append_order order_4 order_5)
          (append_order
            order_6
            (append_order order_7 order_8))))
      (append_order
        (append_order
          (append_order order_9 order_10)
          (append_order
            order_11
            (append_order order_12 order_13)))
        (append_order
          (append_order order_14 order_15)
          (append_order
            order_16
            (append_order order_17 order_18)))))
    (append_order
      (append_order
        (append_order
          (append_order order_19 order_20)
          (append_order
            order_21
            (append_order order_22 order_23)))
        (append_order
          (append_order order_24 order_25)
          (append_order
            order_26
            (append_order order_27 order_28))))
      (append_order
        (append_order
          (append_order order_29 order_30)
          (append_order
            order_31
            (append_order order_32 order_33)))
        (append_order
          (append_order order_34 order_35)
          (append_order
            order_36
            (append_order order_37 order_38))))))

private theorem buckets_length : buckets.length = 1229 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_256 : Nat.count Nat.Prime 256 = 54 := by
  have h := count_block_trial 100 0 256 (by decide)
  simp only [Nat.zero_add] at h
  rw [h]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_512 : Nat.count Nat.Prime 512 = 97 := by
  rw [show 512 = 256 + 256 by rfl, Nat.count_add, primes_below_256,
    count_block_trial 100 256 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_768 : Nat.count Nat.Prime 768 = 135 := by
  rw [show 768 = 512 + 256 by rfl, Nat.count_add, primes_below_512,
    count_block_trial 100 512 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_1024 : Nat.count Nat.Prime 1024 = 172 := by
  rw [show 1024 = 768 + 256 by rfl, Nat.count_add, primes_below_768,
    count_block_trial 100 768 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_1280 : Nat.count Nat.Prime 1280 = 207 := by
  rw [show 1280 = 1024 + 256 by rfl, Nat.count_add, primes_below_1024,
    count_block_trial 100 1024 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_1536 : Nat.count Nat.Prime 1536 = 242 := by
  rw [show 1536 = 1280 + 256 by rfl, Nat.count_add, primes_below_1280,
    count_block_trial 100 1280 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_1792 : Nat.count Nat.Prime 1792 = 278 := by
  rw [show 1792 = 1536 + 256 by rfl, Nat.count_add, primes_below_1536,
    count_block_trial 100 1536 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_2048 : Nat.count Nat.Prime 2048 = 309 := by
  rw [show 2048 = 1792 + 256 by rfl, Nat.count_add, primes_below_1792,
    count_block_trial 100 1792 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_2304 : Nat.count Nat.Prime 2304 = 342 := by
  rw [show 2304 = 2048 + 256 by rfl, Nat.count_add, primes_below_2048,
    count_block_trial 100 2048 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_2560 : Nat.count Nat.Prime 2560 = 375 := by
  rw [show 2560 = 2304 + 256 by rfl, Nat.count_add, primes_below_2304,
    count_block_trial 100 2304 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_2816 : Nat.count Nat.Prime 2816 = 409 := by
  rw [show 2816 = 2560 + 256 by rfl, Nat.count_add, primes_below_2560,
    count_block_trial 100 2560 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_3072 : Nat.count Nat.Prime 3072 = 439 := by
  rw [show 3072 = 2816 + 256 by rfl, Nat.count_add, primes_below_2816,
    count_block_trial 100 2816 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_3328 : Nat.count Nat.Prime 3328 = 468 := by
  rw [show 3328 = 3072 + 256 by rfl, Nat.count_add, primes_below_3072,
    count_block_trial 100 3072 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_3584 : Nat.count Nat.Prime 3584 = 502 := by
  rw [show 3584 = 3328 + 256 by rfl, Nat.count_add, primes_below_3328,
    count_block_trial 100 3328 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_3840 : Nat.count Nat.Prime 3840 = 532 := by
  rw [show 3840 = 3584 + 256 by rfl, Nat.count_add, primes_below_3584,
    count_block_trial 100 3584 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_4096 : Nat.count Nat.Prime 4096 = 564 := by
  rw [show 4096 = 3840 + 256 by rfl, Nat.count_add, primes_below_3840,
    count_block_trial 100 3840 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_4352 : Nat.count Nat.Prime 4352 = 594 := by
  rw [show 4352 = 4096 + 256 by rfl, Nat.count_add, primes_below_4096,
    count_block_trial 100 4096 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_4608 : Nat.count Nat.Prime 4608 = 623 := by
  rw [show 4608 = 4352 + 256 by rfl, Nat.count_add, primes_below_4352,
    count_block_trial 100 4352 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_4864 : Nat.count Nat.Prime 4864 = 651 := by
  rw [show 4864 = 4608 + 256 by rfl, Nat.count_add, primes_below_4608,
    count_block_trial 100 4608 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_5120 : Nat.count Nat.Prime 5120 = 685 := by
  rw [show 5120 = 4864 + 256 by rfl, Nat.count_add, primes_below_4864,
    count_block_trial 100 4864 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_5376 : Nat.count Nat.Prime 5376 = 708 := by
  rw [show 5376 = 5120 + 256 by rfl, Nat.count_add, primes_below_5120,
    count_block_trial 100 5120 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_5632 : Nat.count Nat.Prime 5632 = 739 := by
  rw [show 5632 = 5376 + 256 by rfl, Nat.count_add, primes_below_5376,
    count_block_trial 100 5376 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_5888 : Nat.count Nat.Prime 5888 = 775 := by
  rw [show 5888 = 5632 + 256 by rfl, Nat.count_add, primes_below_5632,
    count_block_trial 100 5632 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_6144 : Nat.count Nat.Prime 6144 = 801 := by
  rw [show 6144 = 5888 + 256 by rfl, Nat.count_add, primes_below_5888,
    count_block_trial 100 5888 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_6400 : Nat.count Nat.Prime 6400 = 834 := by
  rw [show 6400 = 6144 + 256 by rfl, Nat.count_add, primes_below_6144,
    count_block_trial 100 6144 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_6656 : Nat.count Nat.Prime 6656 = 857 := by
  rw [show 6656 = 6400 + 256 by rfl, Nat.count_add, primes_below_6400,
    count_block_trial 100 6400 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_6912 : Nat.count Nat.Prime 6912 = 889 := by
  rw [show 6912 = 6656 + 256 by rfl, Nat.count_add, primes_below_6656,
    count_block_trial 100 6656 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_7168 : Nat.count Nat.Prime 7168 = 916 := by
  rw [show 7168 = 6912 + 256 by rfl, Nat.count_add, primes_below_6912,
    count_block_trial 100 6912 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_7424 : Nat.count Nat.Prime 7424 = 941 := by
  rw [show 7424 = 7168 + 256 by rfl, Nat.count_add, primes_below_7168,
    count_block_trial 100 7168 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_7680 : Nat.count Nat.Prime 7680 = 973 := by
  rw [show 7680 = 7424 + 256 by rfl, Nat.count_add, primes_below_7424,
    count_block_trial 100 7424 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_7936 : Nat.count Nat.Prime 7936 = 1002 := by
  rw [show 7936 = 7680 + 256 by rfl, Nat.count_add, primes_below_7680,
    count_block_trial 100 7680 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_8192 : Nat.count Nat.Prime 8192 = 1028 := by
  rw [show 8192 = 7936 + 256 by rfl, Nat.count_add, primes_below_7936,
    count_block_trial 100 7936 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_8448 : Nat.count Nat.Prime 8448 = 1057 := by
  rw [show 8448 = 8192 + 256 by rfl, Nat.count_add, primes_below_8192,
    count_block_trial 100 8192 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_8704 : Nat.count Nat.Prime 8704 = 1084 := by
  rw [show 8704 = 8448 + 256 by rfl, Nat.count_add, primes_below_8448,
    count_block_trial 100 8448 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_8960 : Nat.count Nat.Prime 8960 = 1113 := by
  rw [show 8960 = 8704 + 256 by rfl, Nat.count_add, primes_below_8704,
    count_block_trial 100 8704 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_9216 : Nat.count Nat.Prime 9216 = 1142 := by
  rw [show 9216 = 8960 + 256 by rfl, Nat.count_add, primes_below_8960,
    count_block_trial 100 8960 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_9472 : Nat.count Nat.Prime 9472 = 1173 := by
  rw [show 9472 = 9216 + 256 by rfl, Nat.count_add, primes_below_9216,
    count_block_trial 100 9216 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_9728 : Nat.count Nat.Prime 9728 = 1199 := by
  rw [show 9728 = 9472 + 256 by rfl, Nat.count_add, primes_below_9472,
    count_block_trial 100 9472 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_9984 : Nat.count Nat.Prime 9984 = 1229 := by
  rw [show 9984 = 9728 + 256 by rfl, Nat.count_add, primes_below_9728,
    count_block_trial 100 9728 256 (by decide)]
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem primes_below_10001 : Nat.count Nat.Prime 10001 = 1229 := by
  rw [show 10001 = 9984 + 17 by rfl, Nat.count_add, primes_below_9984,
    count_block_trial 100 9984 17 (by decide)]
  decide +kernel

/-- Exact extremality of primes through 10000. -/
theorem maximal_through_10000 {N : ℕ} (h2 : 2 ≤ N) (hN : N ≤ 10000) :
    Erdos49.f N = Nat.primeCounting N := by
  have hUpper := certified_cover 10000 buckets buckets_cover buckets_order
  have hPi : Nat.primeCounting 10000 = 1229 := primes_below_10001
  rw [buckets_length, ← hPi] at hUpper
  have hDiff : Erdos49.f N - Nat.primeCounting N ≤
      Erdos49.f 10000 - Nat.primeCounting 10000 :=
    excess_mono h2 (by decide : 2 ≤ 10000) hN
  have hLow := prime_count_le_f N
  omega

end OMA.TotientExtremality
