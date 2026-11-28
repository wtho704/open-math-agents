import OMAStatements.S_oeis_a179875
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consecutive equal antiharmonic means

The first two power sums over reduced residues follow by sieving the
polynomials 1, 2x−1, and 6x²−6x+1 on the rational grid k/n.
The resulting correction to 2n/3 attains its endpoints precisely at the
squarefree integers. Hasler's 2010 program in A175505 gives the closed form.
-/

namespace ReducedMeans

open Finset OMA.S_oeis_a179875

def positions (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun k => ∀ p ∈ s, ¬p ∣ k)

def grid (s : Finset ℕ) (n : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ k ∈ positions s n, f ((k : ℚ)/n)

lemma skip_mul {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hps : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (j : ℕ) :
    (∀ q ∈ s, ¬q ∣ p*j) ↔ ∀ q ∈ s, ¬q ∣ j := by
  constructor
  · intro h q hq hd
    exact h q hq (hd.trans (dvd_mul_left j p))
  · intro h q hq hd
    rcases (hs q hq).dvd_mul.mp hd with hqp | hqj
    · exact hps (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp) ▸ hq)
    · exact h q hq hqj

lemma remove_prime {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hps : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (m : ℕ) (f : ℚ → ℚ) :
    grid (insert p s) (p*m) f = grid s (p*m) f - grid s m f := by
  classical
  have branch : positions (insert p s) (p*m) =
      (positions s (p*m)).filter (fun k => ¬p ∣ k) := by
    ext k
    simp [positions, and_assoc, and_left_comm, and_comm]
  have multiples : (positions s (p*m)).filter (fun k => p ∣ k) =
      (positions s m).image (p*·) := by
    ext k
    simp only [positions, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨⟨hk, hkm⟩, h⟩, j, rfl⟩
      exact ⟨j, ⟨⟨by by_contra! hj; simp_all, Nat.le_of_mul_le_mul_left hkm hp.pos⟩,
        (skip_mul hp hps hs j).mp h⟩, rfl⟩
    · rintro ⟨j, ⟨⟨hj, hjm⟩, h⟩, rfl⟩
      exact ⟨⟨⟨Nat.mul_pos hp.pos hj, Nat.mul_le_mul_left p hjm⟩,
        (skip_mul hp hps hs j).mpr h⟩, dvd_mul_right p j⟩
  have part := sum_filter_add_sum_filter_not (positions s (p*m)) (fun k => p ∣ k)
    (fun k : ℕ => f ((k : ℚ)/(p*m : ℕ)))
  rw [multiples, sum_image] at part
  · have scale (j : ℕ) : ((p*j : ℕ) : ℚ)/(p*m : ℕ) = (j : ℚ)/m := by
      push_cast
      exact mul_div_mul_left _ _ (by exact_mod_cast hp.ne_zero)
    simp only [scale] at part
    unfold grid
    rw [branch]
    linarith
  · exact fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h

/-- Multiplicative sieving for a function whose complete grid sum scales exactly. -/
lemma grid_product (f : ℚ → ℚ) (F c : ℕ → ℚ)
    (base : ∀ n, 0 < n → grid ∅ n f = F n)
    (scale : ∀ p m : ℕ, p.Prime → 0 < m → F m = c p * F (p*m))
    (s : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hs : ∀ q ∈ s, q.Prime ∧ q ∣ n) :
    grid s n f = F n * ∏ p ∈ s, (1-c p) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using base n hn
  | @insert p s hps ih =>
    obtain ⟨hp, m, rfl⟩ := hs p (mem_insert_self ..)
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have ht (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have htm (q) (hq : q ∈ s) : q.Prime ∧ q ∣ m := by
      refine ⟨(ht q hq).1, Or.resolve_left ((ht q hq).1.dvd_mul.mp (ht q hq).2) ?_⟩
      intro h
      exact hps (((Nat.prime_dvd_prime_iff_eq (ht q hq).1 hp).mp h) ▸ hq)
    rw [remove_prime hp hps (fun q hq => (ht q hq).1), ih _ hn ht, ih _ hm htm,
      scale p m hp hm, prod_insert hps]
    ring

lemma usual_sums (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k : ℚ)) = n*(n+1)/2 ∧
    (∑ k ∈ Icc 1 n, (k : ℚ)^2) = n*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), sum_Icc_succ_top (by omega : 1 ≤ n+1),
      ih.1, ih.2]
    push_cast
    constructor <;> ring

lemma grid_one (s : Finset ℕ) (n : ℕ) :
    grid s n (fun _ => 1) = (positions s n).card := by simp [grid]

lemma grid_linear (s : Finset ℕ) (n : ℕ) :
    grid s n (fun x => 2*x-1) =
      2/(n : ℚ)*(∑ k ∈ positions s n, (k : ℚ)) - (positions s n).card := by
  change (∑ k ∈ positions s n, (2*((k : ℚ)/n)-1)) = _
  conv_lhs => arg 2; intro k; rw [show 2*((k : ℚ)/n)-1 = 2/(n : ℚ)*k-1 by ring]
  rw [sum_sub_distrib, ← mul_sum]
  simp

lemma grid_quadratic (s : Finset ℕ) (n : ℕ) :
    grid s n (fun x => 6*x^2-6*x+1) =
      6/(n : ℚ)^2*(∑ k ∈ positions s n, (k : ℚ)^2) -
      6/(n : ℚ)*(∑ k ∈ positions s n, (k : ℚ)) + (positions s n).card := by
  change (∑ k ∈ positions s n, (6*((k : ℚ)/n)^2-6*((k : ℚ)/n)+1)) = _
  conv_lhs => arg 2; intro k; rw [show 6*((k : ℚ)/n)^2-6*((k : ℚ)/n)+1 =
      6/(n : ℚ)^2*k^2-6/(n : ℚ)*k+1 by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp

lemma empty_positions (n : ℕ) : positions ∅ n = Icc 1 n := by
  simp [positions]

lemma residue_positions (n : ℕ) (hn : 0 < n) : positions n.primeFactors n = residues n := by
  ext k
  simp only [positions, residues, mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact Nat.coprime_of_dvd fun p hp hpk hpn => h p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩) hpk
  · intro h q hq hqk
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, (Nat.mem_primeFactors.mp hq).1, hqk, (Nat.mem_primeFactors.mp hq).2.1⟩) h

noncomputable def signedProduct (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, -(p : ℚ)

/-- Three times the antiharmonic mean is 2n plus a signed radical divided by n. -/
theorem closed_form (n : ℕ) (hn : 0 < n) :
    3*mean n = 2*(n : ℚ) + signedProduct n/n := by
  classical
  by_cases h1 : n = 1
  · subst n
    norm_num [mean, residues, signedProduct]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs (q) (hq : q ∈ n.primeFactors) :=
    And.intro (Nat.mem_primeFactors.mp hq).1 (Nat.mem_primeFactors.mp hq).2.1
  have z := grid_product (fun _ => 1) (fun j => (j : ℚ)) (fun p => 1/(p : ℚ))
    (by intro m _; simp [grid_one, empty_positions, Nat.card_Icc])
    (by intro p m hp _; push_cast; field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero])
    n.primeFactors n hn hs
  have a := grid_product (fun x => 2*x-1) (fun _ => 1) (fun _ => 1)
    (by intro m hm; rw [grid_linear, empty_positions, (usual_sums m).1]; simp [Nat.card_Icc];
        field_simp [show (m : ℚ) ≠ 0 by exact_mod_cast hm.ne']; ring)
    (by simp) n.primeFactors n hn hs
  have b := grid_product (fun x => 6*x^2-6*x+1) (fun m => 1/(m : ℚ)) (fun p => (p : ℚ))
    (by intro m hm; rw [grid_quadratic, empty_positions, (usual_sums m).1, (usual_sums m).2]
        simp only [Nat.card_Icc, Nat.add_sub_cancel]
        field_simp [show (m : ℚ) ≠ 0 by exact_mod_cast hm.ne']; ring)
    (by intro p m hp _; push_cast; field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero])
    n.primeFactors n hn hs
  have prod_id : (∏ p ∈ n.primeFactors, (1-(p : ℚ))) =
      signedProduct n * ∏ p ∈ n.primeFactors, (1-1/(p : ℚ)) := by
    unfold signedProduct
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    field_simp [show (p : ℚ) ≠ 0 by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero]
    ring
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
  have vanishes : (∏ _q ∈ n.primeFactors, (1-(1 : ℚ))) = 0 :=
    prod_eq_zero hp (by norm_num)
  rw [grid_one, residue_positions _ hn] at z
  rw [grid_linear, residue_positions _ hn, vanishes, mul_zero] at a
  rw [grid_quadratic, residue_positions _ hn, prod_id] at b
  have member : 1 ∈ residues n := by simp [residues]; omega
  have den_pos : 0 < ∑ k ∈ residues n, (k : ℚ) :=
    sum_pos' (fun k _ => by positivity) ⟨1, member, by norm_num⟩
  let V := ∏ p ∈ n.primeFactors, (1-1/(p : ℚ))
  change _ = (n : ℚ)*V at z
  change _ = 1/(n : ℚ)*(signedProduct n*V) at b
  unfold mean
  field_simp [hnq, den_pos.ne'] at a b ⊢
  linear_combination (n : ℚ)/2 * b + (n : ℚ)^2/2 * a -
    ((n : ℚ)*signedProduct n/2) * z - signedProduct n/2 * a

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma radical_squarefree (n : ℕ) : Squarefree (radical n) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hpq
  · intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.squarefree

lemma signed_abs (n : ℕ) : |signedProduct n| = (radical n : ℚ) := by
  simp [signedProduct, radical, Finset.abs_prod]

lemma signed_squarefree {n : ℕ} (hs : Squarefree n) :
    signedProduct n = (ArithmeticFunction.moebius n : ℚ)*n := by
  have hc : n.primeFactors.card = n.primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have hr : (∏ p ∈ n.primeFactors, (p : ℚ)) = (n : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [signedProduct, Finset.prod_neg, hr, ArithmeticFunction.moebius_apply_of_squarefree hs,
    ArithmeticFunction.cardFactors_apply, hc]
  push_cast
  rfl

lemma correction_bound {n : ℕ} (hn : 0 < n) : |signedProduct n/n| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℚ)), signed_abs,
    div_le_one (by exact_mod_cast hn : 0 < (n : ℚ))]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma correction_endpoint {n : ℕ} (hn : 0 < n) {z : ℚ} (hz : |z| = 1) :
    signedProduct n/n = z ↔ (ArithmeticFunction.moebius n : ℚ) = z := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hs : Squarefree n
  · rw [signed_squarefree hs, mul_div_cancel_right₀ _ hnq]
  · have hrad : radical n < n := by
      apply lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
      intro h
      exact hs (h ▸ radical_squarefree n)
    have hlt : |signedProduct n/n| < 1 := by
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℚ)), signed_abs,
        div_lt_one (by exact_mod_cast hn : 0 < (n : ℚ))]
      exact_mod_cast hrad
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero]
    constructor
    · intro h
      rw [h,hz] at hlt
      exact (lt_irrefl _ hlt).elim
    · intro h
      rw [← h] at hz
      norm_num at hz

end ReducedMeans

theorem OMA.solution : type_of% @OMA.S_oeis_a179875.main := by
  intro n hn
  have hn' : 0 < n+1 := by omega
  have x := ReducedMeans.closed_form n hn
  have y := ReducedMeans.closed_form (n+1) hn'
  have high := (abs_le.mp (ReducedMeans.correction_bound hn)).2
  have low := (abs_le.mp (ReducedMeans.correction_bound hn')).1
  have right := ReducedMeans.correction_endpoint (n := n) hn (z := 1) (by norm_num)
  have left := ReducedMeans.correction_endpoint (n := n+1) hn' (z := -1) (by norm_num)
  push_cast at y low left
  constructor
  · intro h
    rw [h] at x
    have h1 := right.mp (by linarith)
    have h2 := left.mp (by linarith)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    have u := right.mpr (by exact_mod_cast h1)
    have v := left.mpr (by exact_mod_cast h2)
    linarith
