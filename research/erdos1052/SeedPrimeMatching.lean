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

open scoped BigOperators

/-!
# Large prime divisors of a binary seed force distinct smaller primes

For any cutoff K, every prime p dividing 2^a + 1 above 4 c times the primorial of K
has a different successor divisor q > K. The prime q lies in the simple support,
does not divide 2^a + 1, and satisfies 2q ≤ p+1. The matching follows from the
divisibility of (2^a+1) times the odd successor product by c times the product
of the simple primes. @ubuwaits proved that divisibility from the unitary-perfect
balance equation in Erdos1052.erdos_1052.R2.H2.R2.lean.
-/

namespace OMA.SeedPrimeMatching

/-- The supplementary law for 2 excludes the residue 7 modulo 8 at every exponent. -/
theorem seed_prime_ne_seven {a p : ℕ} (hp : p.Prime) (hd : p ∣ 2^a + 1) :
    p % 8 ≠ 7 := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have sq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h)
  have hzero := (ZMod.natCast_eq_zero_iff (2^a + 1) p).mpr hd
  push_cast at hzero
  have hneg : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hzero
  have hsq := sq.pow a
  rw [hneg] at hsq
  have hn := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

theorem successor_bound {a p : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1) :
    1 + p ≤ 4 * ordCompl[2] (1 + p) := by
  have hnot := seed_prime_ne_seven hp hd
  have hn : ¬ 8 ∣ 1 + p := by omega
  have hval : (1+p).factorization 2 ≤ 2 := by
    by_contra! h
    exact hn ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p ≠ 0)).mpr h)
  have hh : 2 ^ (1+p).factorization 2 ≤ 4 := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hval
  calc
    1 + p = 2 ^ (1+p).factorization 2 * ordCompl[2] (1+p) :=
      (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hh

/-- Remove every copy of a simple prime already accounted for by the seed. -/
theorem remaining_support {F c Q : ℕ} (hF : 0 < F) (S : Finset ℕ)
    (prime : ∀ p ∈ S, p.Prime) (budget : F * Q ∣ c * ∏ p ∈ S, p) :
    Q ∣ c * ∏ p ∈ S.filter (fun p => ¬ p ∣ F), p := by
  classical
  let roots := S.filter (fun p => p ∣ F)
  have sub : roots ⊆ F.primeFactors := by
    intro p hp
    obtain ⟨hS, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime p hS, hd, hF.ne'⟩
  have hroot := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans
    (Nat.prod_primeFactors_dvd F)
  have pos : 0 < ∏ p ∈ roots, p := Finset.prod_pos fun p hp =>
    (prime p (Finset.mem_filter.mp hp).1).pos
  have h := (Nat.mul_dvd_mul_right hroot Q).trans budget
  have split := Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ F) (fun p => p)
  rw [← split] at h
  apply Nat.dvd_of_mul_dvd_mul_left pos
  simpa only [roots, mul_left_comm] using h

/-- If a divisor exceeds the core times the small primorial, some supporting prime
above the cutoff must divide it. -/
theorem large_factor {D c K : ℕ} (hc : 0 < c) (T : Finset ℕ)
    (prime : ∀ p ∈ T, p.Prime) (hd : D ∣ c * ∏ p ∈ T, p)
    (hbig : c * primorial K < D) : ∃ q ∈ T, K < q ∧ q ∣ D := by
  classical
  by_contra none
  let L := T.filter (fun p => p ≤ K)
  let H := T.filter (fun p => ¬ p ≤ K)
  have hcop : D.Coprime (∏ q ∈ H, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨ht, hnot⟩ := Finset.mem_filter.mp hq
    exact ((prime q ht).coprime_iff_not_dvd.mpr
      (fun dvd => none ⟨q, ht, by omega, dvd⟩)).symm
  have split : (∏ p ∈ L, p) * (∏ p ∈ H, p) = ∏ p ∈ T, p :=
    Finset.prod_filter_mul_prod_filter_not T _ _
  rw [← split, ← mul_assoc] at hd
  have dsmall := hcop.dvd_of_dvd_mul_right hd
  have sub : L ⊆ (Finset.range (K+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨ht, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), prime p ht⟩
  have bound : D ∣ c * primorial K := dsmall.trans
    (Nat.mul_dvd_mul_left c (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub))
  exact hbig.not_ge (Nat.le_of_dvd (Nat.mul_pos hc (primorial_pos K)) bound)


private theorem mem_of_dvd_product {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (prime : ∀ s ∈ S, s.Prime) (dvd : p ∣ ∏ s ∈ S, s) : p ∈ S := by
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp dvd
  have eq := ((prime s hs).dvd_iff_eq hp.ne_one).mp hps
  simpa only [eq] using hs

private theorem no_shared_child {a c : ℕ} {S : Finset ℕ}
    (prime : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ c)
    (budget : (2^a+1) * (∏ s ∈ S, ordCompl[2] (1+s)) ∣ c * ∏ s ∈ S, s)
    {p r q : ℕ} (hp : p ∈ S) (hr : r ∈ S) (hq : q ∈ S)
    (hqp : q ∣ ordCompl[2] (1+p)) (hqr : q ∣ ordCompl[2] (1+r)) : p = r := by
  classical
  by_contra ne
  have sub : ({p,r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have pw := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => ordCompl[2] (1+s)) sub
  simp only [Finset.mem_singleton, ne, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton] at pw
  have dup : q*q ∣ c * ∏ s ∈ S, s :=
    (Nat.mul_dvd_mul hqp hqr).trans (pw.trans ((dvd_mul_left _ _).trans budget))
  have hcop := ((prime q hq).1.coprime_iff_not_dvd.mpr (prime q hq).2)
  have hfree : Squarefree (∏ s ∈ S, s) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun s hs t ht hst => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime s hs).1 (prime t ht).1).mpr hst))
    (fun s hs => (prime s hs).1.squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp hfree q (prime q hq).1)
    ((hcop.mul_left hcop).dvd_of_dvd_mul_left dup)

/-- For every cutoff, large seed primes have distinct, smaller, off-seed prime divisors
of their successors. The cutoff is uniform in the exponent and the set of primes. -/
theorem matching_of_budget {a c : ℕ} (hc : 0 < c) (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ c ∧ q ≠ 2)
    (budget : (2^a+1) * (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ q ∈ S, q)
    (K : ℕ) :
    let roots := (2^a+1).primeFactors.filter (fun p => 4*c*primorial K < p)
    ∃ f : ℕ → ℕ, Set.InjOn f (roots : Set ℕ) ∧
      ∀ p ∈ roots, f p ∈ S ∧ K < f p ∧ ¬ f p ∣ 2^a+1 ∧
        f p ∣ 1+p ∧ 2 * f p ≤ 1+p := by
  classical
  intro roots
  let T := S.filter (fun q => ¬ q ∣ 2^a+1)
  have hF : 0 < 2^a+1 := by positivity
  have full := remaining_support hF S (fun q hq => (prime q hq).1) budget
  have rootData (p : ℕ) (hp : p ∈ roots) :
      p ∈ S ∧ p.Prime ∧ p ∣ 2^a+1 ∧ 4*c*primorial K < p := by
    obtain ⟨hmem, big⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hmin := primorial_pos K
    have hpc : c < p := by nlinarith [Nat.mul_le_mul_left c hmin]
    have prod : p ∣ c * ∏ q ∈ S, q := (dvd_mul_of_dvd_left hpd _).trans budget
    have hin := mem_of_dvd_product hpp (fun q hq => (prime q hq).1)
      ((hpp.dvd_mul.mp prod).resolve_left (Nat.not_dvd_of_pos_of_lt hc hpc))
    exact ⟨hin, hpp, hpd, big⟩
  have child (p : ℕ) (hp : p ∈ roots) :
      ∃ q ∈ T, K < q ∧ q ∣ ordCompl[2] (1+p) := by
    obtain ⟨hin, hpp, hpd, big⟩ := rootData p hp
    have oddbound := successor_bound hpp hpd
    have sz : c * primorial K < ordCompl[2] (1+p) := by nlinarith
    exact large_factor hc T (fun q hq => (prime q (Finset.mem_filter.mp hq).1).1)
      ((Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (1+q)) hin).trans full) sz
  choose! f hT hK hdiv using child
  refine ⟨f, ?_, ?_⟩
  · intro p hp r hr hsame
    have d := hdiv r hr
    rw [← hsame] at d
    exact no_shared_child (fun s hs => ⟨(prime s hs).1, (prime s hs).2.1⟩) budget
      (rootData p hp).1 (rootData r hr).1 (Finset.mem_filter.mp (hT p hp)).1 (hdiv p hp) d
  · intro p hp
    obtain ⟨hq, hnot⟩ := Finset.mem_filter.mp (hT p hp)
    have qdvd := (hdiv p hp).trans (Nat.ordCompl_dvd (1+p) 2)
    have odp := (rootData p hp).2.1.odd_of_ne_two (prime p (rootData p hp).1).2.2
    have odq := (prime (f p) hq).1.odd_of_ne_two (prime (f p) hq).2.2
    have twod : 2 ∣ 1+p := by obtain ⟨k,hk⟩ := odp; omega
    have twoqd := (Nat.coprime_two_left.mpr odq).mul_dvd_of_dvd_of_dvd twod qdvd
    exact ⟨hq, hK p hp, hnot, qdvd, Nat.le_of_dvd (by omega) twoqd⟩


/-- The bound holds simultaneously at every rank. -/
theorem tail_count {a c : ℕ} (hc : 0 < c) (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ c ∧ q ≠ 2)
    (budget : (2^a+1) * (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ q ∈ S, q)
    (K : ℕ) :
    ((2^a+1).primeFactors.filter (fun p => 4*c*primorial K < p)).card ≤
    (S.filter (fun q => K < q ∧ ¬ q ∣ 2^a+1)).card := by
  obtain ⟨f, inj, arrows⟩ := matching_of_budget hc S prime budget K
  apply Finset.card_le_card_of_injOn f _ inj
  intro p hp
  obtain ⟨hm, hK, hF, _⟩ := arrows p hp
  exact Finset.mem_filter.mpr ⟨hm, hK, hF⟩

end OMA.SeedPrimeMatching

