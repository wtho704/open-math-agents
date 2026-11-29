import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Sort

/-!
# Unitary perfect numbers with small odd prime support

For an ordered list of odd components, the smallest remaining component is
bounded above by Bernoulli's inequality and below by the target ratio. These
bounds justify an exhaustive search in finite intervals. Product bounds then
classify the case with at most three odd prime divisors of exponent one and
constrain the case with four.
-/

namespace OMA.Erdos1052BoundedValuation

open OMA.R_Erdos1052_erdos_1052_R1
  (card_odd_primeFactors_le prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

private def weight (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

private def productWeight (xs : List ℕ) : ℚ := (xs.map weight).prod

private def candidates (k : ℕ) (target : ℚ) (lower : ℕ) : List ℕ :=
  let start := max lower ⌊1 / (target - 1)⌋₊
  let stop := ⌊(k : ℚ) * target / (target - 1)⌋₊
  (List.range' start (stop + 1 - start)).filter fun q =>
    decide (q % 2 = 1 ∧ target ≤ weight q ^ k ∧ weight q ≤ target)

private def enumerate : ℕ → ℚ → ℕ → ℕ → List (List ℕ)
  | 0, target, _, _ => if target = 1 then [[]] else []
  | k + 1, target, lower, used =>
    if target = 1 then [[]]
    else if 1 < target then
      ((candidates (k + 1) target lower).filter fun q => decide (Nat.Coprime q used)).flatMap fun q =>
        (enumerate k (target / weight q) (q + 1) (used * q)).map (q :: ·)
    else []

private theorem weight_one_lt {q : ℕ} (hq : 0 < q) : 1 < weight q := by
  have hqQ : 0 < (q : ℚ) := by exact_mod_cast hq
  unfold weight
  linarith [one_div_pos.mpr hqQ]

private theorem weight_antitone {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : weight q ≤ weight p := by
  have hpQ : 0 < (p : ℚ) := by exact_mod_cast hp
  have hpqQ : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq
  simpa only [weight, add_comm] using add_le_add_left (one_div_le_one_div_of_le hpQ hpqQ) 1

private theorem one_le_productWeight {xs : List ℕ} (h : ∀ q ∈ xs, 0 < q) :
    1 ≤ productWeight xs := by
  induction xs with
  | nil => simp [productWeight]
  | cons q tail ih =>
    have hq := (weight_one_lt (h q (by simp))).le
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    change 1 ≤ weight q * productWeight tail
    exact one_le_mul_of_one_le_of_one_le hq ht

private theorem productWeight_le_pow {q : ℕ} {xs : List ℕ} (hq : 0 < q)
    (hmin : ∀ p ∈ xs, q ≤ p) : productWeight xs ≤ weight q ^ xs.length := by
  induction xs with
  | nil => simp [productWeight]
  | cons p tail ih =>
    have hp := hmin p (by simp)
    have htail := ih (fun r hr => hmin r (List.mem_cons_of_mem _ hr))
    have hpos := (one_le_productWeight (xs := tail) fun r hr =>
      hq.trans_le (hmin r (List.mem_cons_of_mem _ hr)))
    change weight p * productWeight tail ≤ weight q ^ (tail.length + 1)
    rw [pow_succ']
    exact mul_le_mul (weight_antitone hq hp) htail (zero_le_one.trans hpos)
      (zero_le_one.trans (weight_one_lt hq).le)

private theorem in_lower_bound {q : ℕ} {target : ℚ} (hq : 0 < q) (ht : 1 < target)
    (h : weight q ≤ target) : ⌊1 / (target - 1)⌋₊ ≤ q := by
  have hqQ : 0 < (q : ℚ) := by exact_mod_cast hq
  have ht' : 0 < target - 1 := sub_pos.mpr ht
  have hd : 1 / (q : ℚ) ≤ target - 1 := by unfold weight at h; linarith
  have hqLower : 1 / (target - 1) ≤ (q : ℚ) := by
    apply (div_le_iff₀ ht').mpr
    simpa only [mul_comm (q : ℚ)] using (div_le_iff₀ hqQ).mp hd
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 1 / (target - 1))).trans hqLower

private theorem in_upper_bound {q k : ℕ} {target : ℚ} (hq : 0 < q) (ht : 1 < target)
    (h : target ≤ weight q ^ k) : q ≤ ⌊(k : ℚ) * target / (target - 1)⌋₊ := by
  have hqQ : 0 < (q : ℚ) := by exact_mod_cast hq
  have hq1 : 0 < (q : ℚ) + 1 := by positivity
  have ht0 : 0 < target := by linarith
  have hBernoulli : -(2 : ℚ) ≤ -(1 / ((q : ℚ) + 1)) := by
    rw [neg_le_neg_iff]
    exact (div_le_iff₀ hq1).mpr (by linarith)
  have hrecipBase : 1 + -(1 / ((q : ℚ) + 1)) = (weight q)⁻¹ := by
    unfold weight
    field_simp
    ring
  have hrecip : (1 + -(1 / ((q : ℚ) + 1))) ^ k = 1 / weight q ^ k := by
    rw [hrecipBase, inv_pow, one_div]
  have hBern := one_add_mul_le_pow hBernoulli k
  rw [hrecip] at hBern
  have hle : 1 - (k : ℚ) / ((q : ℚ) + 1) ≤ 1 / target := by
    simpa only [div_eq_mul_inv, mul_one, one_mul, sub_eq_add_neg, mul_neg] using
      hBern.trans (one_div_le_one_div_of_le ht0 h)
  have hfrac : (target - 1) / target ≤ (k : ℚ) / ((q : ℚ) + 1) := by
    rw [sub_div, div_self ht0.ne']
    linarith
  have hcross := (div_le_div_iff₀ ht0 hq1).mp hfrac
  apply Nat.le_floor
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  nlinarith

private theorem enumerate_complete {k lower used : ℕ} {target : ℚ} {xs : List ℕ}
    (hlen : xs.length ≤ k) (hgt : 0 < lower)
    (hsmall : ∀ q ∈ xs, lower ≤ q) (hodd : ∀ q ∈ xs, q % 2 = 1)
    (hsort : xs.Pairwise (· < ·)) (hcop : xs.Pairwise Nat.Coprime)
    (hused : ∀ q ∈ xs, Nat.Coprime q used) (hprod : productWeight xs = target) :
    xs ∈ enumerate k target lower used := by
  induction k generalizing xs target lower used with
  | zero =>
    have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [enumerate, ← hprod, productWeight]
  | succ k ih =>
    cases xs with
    | nil => simp [enumerate, ← hprod, productWeight]
    | cons q tail =>
      have hqmem : q ∈ q :: tail := by simp
      have hqMin := hsmall q hqmem
      have hqPos := hgt.trans_le hqMin
      obtain ⟨hfirst, htailSort⟩ := List.pairwise_cons.mp hsort
      obtain ⟨hfirstCop, htailCop⟩ := List.pairwise_cons.mp hcop
      have hleW : weight q ≤ target := by
        rw [← hprod]
        change weight q ≤ weight q * productWeight tail
        apply le_mul_of_one_le_right (zero_le_one.trans (weight_one_lt hqPos).le)
        exact one_le_productWeight (fun x hx => hgt.trans_le (hsmall x (by simp [hx])))
      have ht := (weight_one_lt hqPos).trans_le hleW
      have hlenTail : tail.length ≤ k := by simpa using hlen
      have hpow : target ≤ weight q ^ (k + 1) := by
        rw [← hprod]
        have hbase := productWeight_le_pow (xs := q :: tail) hqPos (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact (hfirst x hx).le)
        exact hbase.trans (pow_le_pow_right₀ (weight_one_lt hqPos).le hlen)
      have hlower := in_lower_bound hqPos ht hleW
      have hupper := in_upper_bound hqPos ht hpow
      have hmem : q ∈ candidates (k + 1) target lower := by
        unfold candidates
        apply List.mem_filter.mpr
        refine ⟨?_, by simp [hodd q hqmem, hpow, hleW]⟩
        apply List.mem_range'_1.mpr
        have hstart := max_le hqMin hlower
        omega
      have hprodTail : productWeight tail = target / weight q := by
        change weight q * productWeight tail = target at hprod
        exact (eq_div_iff (ne_of_gt ((zero_lt_one : (0 : ℚ) < 1).trans (weight_one_lt hqPos)))).mpr
          (by rw [mul_comm, hprod])
      have htail := ih hlenTail (by omega : 0 < q + 1)
        (fun x hx => hfirst x hx) (fun x hx => hodd x (by simp [hx])) htailSort htailCop
        (fun x hx => (hused x (by simp [hx])).mul_right (hfirstCop x hx).symm) hprodTail
      rw [enumerate, if_neg (ne_of_gt ht), if_pos ht]
      apply List.mem_flatMap.mpr
      refine ⟨q, List.mem_filter.mpr ⟨hmem, by simpa using hused q hqmem⟩, ?_⟩
      exact List.mem_map.mpr ⟨tail, htail, rfl⟩

private def residualRatio (a : ℕ) : ℚ := 2 ^ (a + 1) / (2 ^ a + 1)

private theorem sort_product {M : Type*} [CommMonoid M] (S : Finset ℕ) (f : ℕ → M) :
    (S.sort.map f).prod = ∏ q ∈ S, f q := by
  rw [Finset.prod, ← Finset.sort_eq S (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

private theorem component_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.erase 2, weight (p ^ n.factorization p)) =
      residualRatio (n.factorization 2) := by
  let O := n.primeFactors.erase 2
  let a := n.factorization 2
  let f := fun p : ℕ => p ^ n.factorization p
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hnProd : (∏ p ∈ O, f p) * 2 ^ a = n := by
    change (∏ p ∈ O, f p) * f 2 = n
    rw [Finset.prod_erase_mul _ _ h2]
    exact prod_primeFactors_pow_self hn.2.ne'
  have huProd : (∏ p ∈ O, (1 + f p)) * (1 + 2 ^ a) = 2 * n := by
    change (∏ p ∈ O, (1 + f p)) * (1 + f 2) = 2 * n
    rw [Finset.prod_erase_mul _ _ h2]
    exact prod_eq_two_mul hn
  let D := ∏ p ∈ O, (f p : ℚ)
  let U := ∏ p ∈ O, (1 + (f p : ℚ))
  have hpPos (p : ℕ) (hp : p ∈ O) : 0 < (f p : ℚ) := by
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    exact_mod_cast pow_pos hpr.pos (n.factorization p)
  have hD : 0 < D := Finset.prod_pos hpPos
  have hDprod : D * (2 : ℚ) ^ a = (n : ℚ) := by
    have hc := congrArg (fun x : ℕ => (x : ℚ)) hnProd
    push_cast at hc
    exact hc
  have hUprod : U * (1 + (2 : ℚ) ^ a) = 2 * (n : ℚ) := by
    have hc := congrArg (fun x : ℕ => (x : ℚ)) huProd
    push_cast at hc
    exact hc
  change (∏ p ∈ O, weight (f p)) = residualRatio a
  calc
    _ = U / D := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      unfold weight
      rw [add_div, div_self (hpPos p hp).ne', add_comm]
    _ = residualRatio a := by
      unfold residualRatio
      apply (div_eq_div_iff hD.ne' (by positivity)).mpr
      rw [add_comm ((2 : ℚ) ^ a) 1, hUprod, pow_succ]
      rw [← hDprod]
      ring

private theorem components_in_search {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ xs ∈ enumerate (n.factorization 2 + 1) (residualRatio (n.factorization 2)) 3 1,
      n = 2 ^ n.factorization 2 * xs.prod := by
  let O := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  let S := O.image f
  let xs := S.sort
  have hprime (p : ℕ) (hp : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hexp (p : ℕ) (hp : p ∈ O) : 1 ≤ n.factorization p := by
    have hpN := (Finset.mem_erase.mp hp).2
    exact ((hprime p hp).dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hpN)
  have hinj : Set.InjOn f (↑O : Set ℕ) := by
    intro p hp q hq heq
    have hpO : p ∈ O := hp
    have hqO : q ∈ O := hq
    have hdvd : p ∣ f p := dvd_pow_self p (by have := hexp p hpO; omega)
    rw [heq] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq (hprime p hpO) (hprime q hqO)).mp
      ((hprime p hpO).dvd_of_dvd_pow hdvd)
  have hMem (q : ℕ) (hq : q ∈ xs) : ∃ p ∈ O, f p = q :=
    Finset.mem_image.mp ((Finset.mem_sort (s := S) (· ≤ ·)).mp hq)
  have hsort : xs.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hne : xs.Pairwise (· ≠ ·) := S.sort_nodup _
    exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2
  have hcop : xs.Pairwise Nat.Coprime := by
    apply hsort.imp_of_mem
    intro x y hx hy hxy
    obtain ⟨p, hp, rfl⟩ := hMem x hx
    obtain ⟨q, hq, rfl⟩ := hMem y hy
    have hpq : p ≠ q := fun e => (ne_of_lt hxy) (congrArg f e)
    have hc := (hprime p hp).coprime_iff_not_dvd.mpr
      (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq (hprime p hp) (hprime q hq)).mp hd))
    exact (hc.pow_left _).pow_right _
  have hcard : xs.length ≤ n.factorization 2 + 1 := by
    have h := card_odd_primeFactors_le hn
    rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at h
    change S.sort.length ≤ _
    rw [Finset.length_sort, Finset.card_image_of_injOn hinj]
    exact h
  have hmin (q : ℕ) (hq : q ∈ xs) : 3 ≤ q := by
    obtain ⟨p, hp, rfl⟩ := hMem q hq
    have hp2 := (Finset.mem_erase.mp hp).1
    have hple := (hprime p hp).two_le
    have hpower := Nat.pow_le_pow_right (hprime p hp).pos (hexp p hp)
    rw [pow_one] at hpower
    change 3 ≤ p ^ n.factorization p
    omega
  have hodd (q : ℕ) (hq : q ∈ xs) : q % 2 = 1 := by
    obtain ⟨p, hp, rfl⟩ := hMem q hq
    obtain ⟨b, hb⟩ := ((hprime p hp).odd_of_ne_two (Finset.mem_erase.mp hp).1).pow
      (n := n.factorization p)
    change p ^ n.factorization p % 2 = 1
    omega
  have hweight : productWeight xs = residualRatio (n.factorization 2) := by
    change (S.sort.map weight).prod = _
    rw [sort_product, Finset.prod_image hinj]
    exact component_ratio hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hprod : n = 2 ^ n.factorization 2 * xs.prod := by
    have hs : xs.prod = ∏ q ∈ S, q := by simpa using sort_product S (id : ℕ → ℕ)
    rw [hs, Finset.prod_image hinj, mul_comm, Finset.prod_erase_mul _ _ h2]
    exact (prod_primeFactors_pow_self hn.2.ne').symm
  exact ⟨xs, enumerate_complete hcard (by decide) hmin hodd hsort hcop (fun _ _ => Nat.coprime_one_right _) hweight,
    hprod⟩

private def smallNumbers : List ℕ := [6, 60, 90, 87360]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem finite_certificate :
    ((List.range' 1 6).all fun a => (enumerate (a + 1) (residualRatio a) 3 1).all fun xs =>
      decide (2 ^ a * xs.prod ∈ smallNumbers)) = true := by
  decide +kernel

/-- A unitary perfect number whose 2-adic valuation is at most six is one of
the four classical examples. The finite check is performed by the Lean kernel. -/
theorem eq_known_of_v2_le_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hval : n.factorization 2 ≤ 6) : n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  let a := n.factorization 2
  have ha₁ : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp
    (two_dvd_of_isUnitaryPerfect hn)
  have ha₆ : a ≤ 6 := hval
  have hmem : a ∈ List.range' 1 6 := List.mem_range'_1.mpr ⟨ha₁, by omega⟩
  obtain ⟨xs, hxs, hprod⟩ := components_in_search hn
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp finite_certificate a hmem) xs hxs
  have hknown := of_decide_eq_true hcert
  rw [← hprod] at hknown
  simpa [smallNumbers] using hknown

private theorem telescoping_product (b m : ℕ) (hb : 0 < b) :
    (∏ j ∈ Finset.Ico b (b + m),
      (((j : ℚ) + 1) * (3 * (j : ℚ) + 1)) / ((j : ℚ) * (3 * (j : ℚ) + 4))) =
      ((b : ℚ) + m) * (3 * (b : ℚ) + 1) / ((b : ℚ) * (3 * ((b : ℚ) + m) + 1)) := by
  have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
  induction m with
  | zero =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, add_zero]
    rw [div_self (by positivity)]
  | succ m ih =>
    rw [show b + m.succ = b + m + 1 by omega, Finset.prod_Ico_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

private theorem one_le_weight (q : ℕ) : 1 ≤ weight q := by
  unfold weight
  have h : 0 ≤ 1 / (q : ℚ) := by positivity
  linarith

private theorem tail_weight_bound_at {n b : ℕ} {S : Finset ℕ} (hn : 0 < n) (hb : 0 < b)
    (hS : S ⊆ n.primeFactors) (hmin : ∀ p ∈ S, 2 * b + 1 ≤ p) :
    (∏ p ∈ S, weight (p ^ 2)) ≤ (3 * (b : ℚ) + 1) / (3 * (b : ℚ)) := by
  let F := fun j : ℕ =>
    (((j : ℚ) + 1) * (3 * (j : ℚ) + 1)) / ((j : ℚ) * (3 * (j : ℚ) + 4))
  let J := S.image (fun p => p / 2)
  have hOdd (p : ℕ) (hp : p ∈ S) : 2 * (p / 2) + 1 = p := by
    have hprime := Nat.prime_of_mem_primeFactors (hS hp)
    have hge := hmin p hp
    obtain ⟨a, ha⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hJsub : J ⊆ Finset.Ico b (b + (n + 1)) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hm := hmin p hp
    have hpn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors (hS hp))
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hF (j : ℕ) (hj : b ≤ j) : 1 ≤ F j := by
    have hjq : 0 < (j : ℚ) := by exact_mod_cast (by omega : 0 < j)
    have hden : 0 < (j : ℚ) * (3 * (j : ℚ) + 4) := by positivity
    apply (le_div_iff₀ hden).mpr
    nlinarith
  calc
    _ ≤ ∏ p ∈ S, F (p / 2) := by
      apply Finset.prod_le_prod (fun p _ => zero_le_one.trans (one_le_weight (p ^ 2)))
      intro p hp
      have hj : 0 < p / 2 := by have := hmin p hp; omega
      have hjq : 0 < ((p / 2 : ℕ) : ℚ) := by exact_mod_cast hj
      have hpq : 0 < (p : ℚ) := by exact_mod_cast (by have := hmin p hp; omega : 0 < p)
      have heq : 2 * ((p / 2 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hOdd p hp
      have hp2 : 0 < (p : ℚ) ^ 2 := by positivity
      have hden : 0 < ((p / 2 : ℕ) : ℚ) * (3 * ((p / 2 : ℕ) : ℚ) + 4) := by positivity
      have hw : weight (p ^ 2) = (1 + (p : ℚ) ^ 2) / (p : ℚ) ^ 2 := by
        unfold weight
        rw [Nat.cast_pow, add_div, div_self hp2.ne', add_comm]
      rw [hw]
      apply (div_le_div_iff₀ hp2 hden).mpr
      rw [← heq]
      nlinarith [sq_nonneg (((p / 2 : ℕ) : ℚ))]
    _ = ∏ j ∈ J, F j := by
      symm
      apply Finset.prod_image
      intro p hp q hq heq
      change p / 2 = q / 2 at heq
      have h₁ := hOdd p hp
      have h₂ := hOdd q hq
      omega
    _ ≤ ∏ j ∈ Finset.Ico b (b + (n + 1)), F j :=
      Finset.prod_le_prod_of_subset_of_one_le hJsub
        (fun j hj => zero_le_one.trans (hF j (Finset.mem_Ico.mp (hJsub hj)).1))
        (fun j hj _ => hF j (Finset.mem_Ico.mp hj).1)
    _ ≤ (3 * (b : ℚ) + 1) / (3 * (b : ℚ)) := by
      dsimp only [F]
      rw [telescoping_product b (n + 1) hb]
      have hbq : 0 < (b : ℚ) := by exact_mod_cast hb
      let x := (b : ℚ) + ((n + 1 : ℕ) : ℚ)
      have hx : 0 < x := by dsimp [x]; positivity
      have h : x / (3 * x + 1) ≤ (1 : ℚ) / 3 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        linarith
      change x * (3 * (b : ℚ) + 1) / ((b : ℚ) * (3 * x + 1)) ≤ _
      calc
        _ = ((3 * (b : ℚ) + 1) / (b : ℚ)) * (x / (3 * x + 1)) := by
          rw [div_mul_div_comm]
          ring
        _ ≤ ((3 * (b : ℚ) + 1) / (b : ℚ)) * (1 / 3) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

private theorem tail_weight_bound {n : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hS : S ⊆ n.primeFactors) (hmin : ∀ p ∈ S, 11 ≤ p) :
    (∏ p ∈ S, weight (p ^ 2)) ≤ 16 / 15 := by
  have h := tail_weight_bound_at hn (by decide : 0 < (5 : ℕ)) hS hmin
  norm_num at h
  exact h

private theorem odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

private theorem baseline_weight_bound {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors.erase 2, weight (p ^ 2)) ≤ 1664 / 1323 := by
  let O := n.primeFactors.erase 2
  let T := O.filter (fun p => p < 11)
  let R := O \ T
  have hT : T ⊆ ({3, 5, 7} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpO, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₂, hpN⟩ := Finset.mem_erase.mp hpO
    have hprime := Nat.prime_of_mem_primeFactors hpN
    have hge := odd_prime_ge_three hprime hp₂
    interval_cases p <;> first | decide | norm_num at hprime
  have hsmall : (∏ p ∈ T, weight (p ^ 2)) ≤ (10 / 9) * (26 / 25) * (50 / 49) := by
    calc
      _ ≤ ∏ p ∈ ({3, 5, 7} : Finset ℕ), weight (p ^ 2) :=
        Finset.prod_le_prod_of_subset_of_one_le hT
          (fun p _ => zero_le_one.trans (one_le_weight (p ^ 2))) (fun p _ _ => one_le_weight (p ^ 2))
      _ = _ := by norm_num [Finset.prod_insert, weight]
  have hbig : (∏ p ∈ R, weight (p ^ 2)) ≤ 16 / 15 := by
    apply tail_weight_bound hn
    · intro p hp
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2
    · intro p hp
      obtain ⟨hpO, hpT⟩ := Finset.mem_sdiff.mp hp
      by_contra! hlt
      exact hpT (Finset.mem_filter.mpr ⟨hpO, hlt⟩)
  have hsub : T ⊆ O := Finset.filter_subset _ _
  have hRnon : 0 ≤ ∏ p ∈ R, weight (p ^ 2) :=
    Finset.prod_nonneg fun p _ => zero_le_one.trans (one_le_weight (p ^ 2))
  change (∏ p ∈ O, weight (p ^ 2)) ≤ _
  rw [← Finset.prod_sdiff hsub]
  calc
    _ ≤ (16 / 15) * ((10 / 9) * (26 / 25) * (50 / 49)) :=
      mul_le_mul hbig hsmall (Finset.prod_nonneg fun p _ => zero_le_one.trans (one_le_weight (p ^ 2)))
        (by norm_num)
    _ = 1664 / 1323 := by norm_num

private def upgrade (p : ℕ) : ℚ := weight p / weight (p ^ 2)

private theorem upgrade_eq {p : ℕ} (hp : 0 < p) :
    upgrade p = 1 + ((p : ℚ) - 1) / ((p : ℚ) ^ 2 + 1) := by
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp
  unfold upgrade weight
  push_cast
  field_simp
  ring

private theorem upgrade_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) : upgrade q ≤ upgrade p := by
  rw [upgrade_eq (by omega : 0 < p), upgrade_eq (by omega : 0 < q)]
  apply add_le_add_right
  have hpQ : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hpqQ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hqQ : (3 : ℚ) ≤ q := hpQ.trans hpqQ
  have hm := mul_le_mul (show (2 : ℚ) ≤ (p : ℚ) - 1 by linarith)
    (show (2 : ℚ) ≤ (q : ℚ) - 1 by linarith) (by norm_num) (by linarith)
  have hCoef : 0 ≤ (p : ℚ) * q - p - q - 1 := by nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hpqQ) hCoef]

private theorem upgrade_weight_bound {S : Finset ℕ} (hcard : S.card ≤ 3)
    (hprime : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S) : (∏ p ∈ S, upgrade p) ≤ 504 / 325 := by
  have hPoint (p : ℕ) (hp : p ∈ S) :
    upgrade p ≤ (28 / 25) * (if p = 3 then 15 / 14 else 1) * (if p = 5 then 375 / 364 else 1) := by
    by_cases h3 : p = 3
    · subst p
      norm_num [upgrade, weight]
    by_cases h5 : p = 5
    · subst p
      norm_num [upgrade, weight]
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ hp)
    have hge := odd_prime_ge_three (hprime p hp) hp2
    obtain ⟨j, hj⟩ := (hprime p hp).odd_of_ne_two hp2
    have hseven : 7 ≤ p := by omega
    have hull := upgrade_antitone (by decide : 3 ≤ 7) hseven
    have hValue : upgrade 7 = 28 / 25 := by norm_num [upgrade, weight]
    rw [hValue] at hull
    simpa only [if_neg h3, if_neg h5, mul_one] using hull
  calc
    _ ≤ ∏ p ∈ S, (28 / 25 : ℚ) * (if p = 3 then 15 / 14 else 1) * (if p = 5 then 375 / 364 else 1) := by
      apply Finset.prod_le_prod (fun p _ => div_nonneg (zero_le_one.trans (one_le_weight p))
        (zero_le_one.trans (one_le_weight (p ^ 2)))) hPoint
    _ = (28 / 25) ^ S.card * (if 3 ∈ S then 15 / 14 else 1) *
        (if 5 ∈ S then 375 / 364 else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
    _ ≤ (28 / 25 : ℚ) ^ 3 * (15 / 14) * (375 / 364) := by
      have h₁ : (28 / 25 : ℚ) ^ S.card ≤ (28 / 25) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) hcard
      have h₃ : (if 3 ∈ S then (15 / 14 : ℚ) else 1) ≤ 15 / 14 := by split <;> norm_num
      have h₅ : (if 5 ∈ S then (375 / 364 : ℚ) else 1) ≤ 375 / 364 := by split <;> norm_num
      have h₃pos : 0 ≤ (if 3 ∈ S then (15 / 14 : ℚ) else 1) := by split <;> norm_num
      have h₅pos : 0 ≤ (if 5 ∈ S then (375 / 364 : ℚ) else 1) := by split <;> norm_num
      exact mul_le_mul (mul_le_mul h₁ h₃ h₃pos (by norm_num)) h₅ h₅pos (by norm_num)
    _ = 504 / 325 := by norm_num

private theorem odd_weights_le_upgrades {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {O T : Finset ℕ} (hO : O = n.primeFactors.erase 2)
    (hT : T = O.filter (fun p => n.factorization p = 1)) :
    residualRatio (n.factorization 2) ≤
      (∏ p ∈ O, weight (p ^ 2)) * (∏ p ∈ T, upgrade p) := by
  subst O
  subst T
  let O := n.primeFactors.erase 2
  let T := O.filter (fun p => n.factorization p = 1)
  have hT : T ⊆ O := Finset.filter_subset _ _
  rw [← component_ratio hn]
  calc
    _ ≤ ∏ p ∈ O, weight (p ^ 2) * (if p ∈ T then upgrade p else 1) := by
      apply Finset.prod_le_prod (fun p _ => zero_le_one.trans (one_le_weight _))
      intro p hp
      by_cases ht : p ∈ T
      · have he : n.factorization p = 1 := (Finset.mem_filter.mp ht).2
        rw [if_pos ht, he, pow_one]
        unfold upgrade
        have hw : (weight (p ^ 2)) ≠ 0 := (zero_lt_one.trans_le (one_le_weight (p ^ 2))).ne'
        rw [← mul_div_assoc, mul_comm (weight (p ^ 2)) (weight p), mul_div_cancel_right₀ _ hw]
      · rw [if_neg ht, mul_one]
        have hpN := (Finset.mem_erase.mp hp).2
        have hpP := Nat.prime_of_mem_primeFactors hpN
        have he := (hpP.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hpN)
        have hne : n.factorization p ≠ 1 := fun e => ht (Finset.mem_filter.mpr ⟨hp, e⟩)
        have hpow := Nat.pow_le_pow_right hpP.pos (show 2 ≤ n.factorization p by omega)
        exact weight_antitone (pow_pos hpP.pos _) hpow
    _ = (∏ p ∈ O, weight (p ^ 2)) * (∏ p ∈ T, upgrade p) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
      have heq : O.filter (fun p => p ∈ T) = T := by
        ext p
        exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hT h, h⟩⟩
      rw [heq]

private theorem ratio_bound_with_three_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcard : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 3) :
    residualRatio (n.factorization 2) ≤ 1024 / 525 := by
  let O := n.primeFactors.erase 2
  let T := O.filter (fun p => n.factorization p = 1)
  have hT : T ⊆ O := Finset.filter_subset _ _
  have hTcard : T.card ≤ 3 := by
    have hEq : T = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
      ext p
      simp only [T, O, Finset.mem_filter, Finset.mem_erase]
      tauto
    rwa [hEq]
  have hTP (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hT hp)).2
  have hT2 : 2 ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
  calc
    _ ≤ (∏ p ∈ O, weight (p ^ 2)) * (∏ p ∈ T, upgrade p) :=
      odd_weights_le_upgrades hn rfl rfl
    _ ≤ (1664 / 1323) * (504 / 325) :=
      mul_le_mul (baseline_weight_bound hn.2) (upgrade_weight_bound hTcard hTP hT2)
        (Finset.prod_nonneg fun p _ => div_nonneg (zero_le_one.trans (one_le_weight p))
          (zero_le_one.trans (one_le_weight (p ^ 2)))) (by norm_num)
    _ = 1024 / 525 := by norm_num

/-- Three or fewer simple odd prime factors force the 2-adic valuation below six. -/
theorem v2_le_five_of_three_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcard : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 3) :
    n.factorization 2 ≤ 5 := by
  have h := ratio_bound_with_three_simple hn hcard
  by_contra! hval
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
    (show 6 ≤ n.factorization 2 by omega)
  norm_num at hp
  unfold residualRatio at h
  rw [pow_succ] at h
  have hh := (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 525)).mp h
  linarith

/-- The unitary perfect numbers with at most three simple odd prime factors
are exactly 6, 60, and 90. -/
theorem at_most_three_simple_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ 3) ↔
      n = 6 ∨ n = 60 ∨ n = 90 := by
  constructor
  · rintro ⟨hn, hcard⟩
    have hval := v2_le_five_of_three_simple hn hcard
    rcases eq_known_of_v2_le_six hn (by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (87360 : ℕ) ≠ 0)).mp
        (by decide : (2 : ℕ) ^ 6 ∣ 87360)
      omega
  · have hCard {m : ℕ} (hm : Erdos1052.IsUnitaryPerfect m) (h8 : ¬ 8 ∣ m) :
        (m.primeFactors.filter (fun p => p ≠ 2 ∧ m.factorization p = 1)).card ≤ 3 := by
      have hv : ¬ 3 ≤ m.factorization 2 := fun h =>
        h8 ((Nat.prime_two.pow_dvd_iff_le_factorization hm.2.ne').mpr h)
      have h := card_odd_primeFactors_le hm
      rw [← Nat.factorization_def m Nat.prime_two] at h
      have hSubset : (m.primeFactors.filter (fun p => p ≠ 2 ∧ m.factorization p = 1)) ⊆
          (m.primeFactors.filter (fun p => p ≠ 2)) := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      have hle := Finset.card_le_card hSubset
      omega
    rintro (rfl | rfl | rfl)
    · exact ⟨Erdos1052.isUnitaryPerfect_6, hCard Erdos1052.isUnitaryPerfect_6 (by decide)⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_60, hCard Erdos1052.isUnitaryPerfect_60 (by decide)⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_90, hCard Erdos1052.isUnitaryPerfect_90 (by decide)⟩


/-- The odd prime divisors occurring to the first power. -/
def simpleOddPrimeFactors (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)

private theorem mem_simple {p n : ℕ} :
    p ∈ simpleOddPrimeFactors n ↔ p ≠ 2 ∧ p ∈ n.primeFactors ∧ n.factorization p = 1 := by
  simp [simpleOddPrimeFactors, and_assoc]

private theorem residualRatio_mono {a b : ℕ} (hab : a ≤ b) :
    residualRatio a ≤ residualRatio b := by
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hab
  unfold residualRatio
  rw [pow_succ, pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

private def trialDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def survivesTrialDivision (p : ℕ) : Bool :=
  trialDivisors.all (fun q => decide (p ≤ q ∨ ¬ q ∣ p))

private theorem prime_survives_trial_division {p : ℕ} (hp : p.Prime) :
    survivesTrialDivision p = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have hq1 : q ≠ 1 := by
    intro he
    subst q
    exact (by decide : 1 ∉ trialDivisors) hq
  apply decide_eq_true_eq.mpr
  by_cases h : p ≤ q
  · exact Or.inl h
  · exact Or.inr (fun hd => ((Nat.dvd_prime hp).mp hd).elim hq1 (fun e => h e.ge))

private def sievedWindow : Finset ℕ :=
  (Finset.range 1025).filter (fun p => 3 ≤ p ∧ survivesTrialDivision p = true)

private theorem product_bound_with_prime_tail {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors.erase 2) {f g : ℕ → ℚ}
    (hf : ∀ p ∈ S, 1 ≤ f p) (hg : ∀ p, 1 ≤ g p)
    (hsmall : ∀ p ∈ S, p < 1025 → f p ≤ g p)
    (hlarge : ∀ p ∈ S, 1025 ≤ p → f p ≤ weight (p ^ 2)) :
    (∏ p ∈ S, f p) ≤ (∏ p ∈ sievedWindow, g p) * (1537 / 1536) := by
  let A := S.filter (· < 1025)
  let B := S \ A
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hB : B ⊆ S := Finset.sdiff_subset
  have hbig (p : ℕ) (hp : p ∈ B) : 1025 ≤ p := by
    obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.mp hp
    by_contra! hlt
    exact hpA (Finset.mem_filter.mpr ⟨hpS, hlt⟩)
  have hWindow : A ⊆ sievedWindow := by
    intro p hp
    obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp (hS hpS)
    have hpP := Nat.prime_of_mem_primeFactors hpN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, odd_prime_ge_three hpP hp2, prime_survives_trial_division hpP⟩
  have hAprod : (∏ p ∈ A, f p) ≤ ∏ p ∈ sievedWindow, g p := by
    calc
      _ ≤ ∏ p ∈ A, g p := Finset.prod_le_prod (fun p hp => zero_le_one.trans (hf p (hA hp)))
        (fun p hp => hsmall p (hA hp) (Finset.mem_filter.mp hp).2)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hWindow
        (fun p _ => zero_le_one.trans (hg p)) (fun p _ _ => hg p)
  have hBprod : (∏ p ∈ B, f p) ≤ 1537 / 1536 := by
    calc
      _ ≤ ∏ p ∈ B, weight (p ^ 2) := Finset.prod_le_prod
        (fun p hp => zero_le_one.trans (hf p (hB hp))) (fun p hp => hlarge p (hB hp) (hbig p hp))
      _ ≤ _ := by
        have h := tail_weight_bound_at hn (by decide : 0 < (512 : ℕ))
          (fun p hp => (Finset.mem_erase.mp (hS (hB hp))).2) hbig
        norm_num at h
        exact h
  rw [← Finset.prod_sdiff hA]
  calc
    _ ≤ (1537 / 1536) * (∏ p ∈ sievedWindow, g p) :=
      mul_le_mul hBprod hAprod
        (Finset.prod_nonneg fun p hp => zero_le_one.trans (hf p (hA hp))) (by norm_num)
    _ = _ := mul_comm _ _

private def sievedBlock (i : Fin 16) : Finset ℕ :=
  (Finset.Ico (64 * i.val + 1) (64 * (i.val + 1) + 1)).filter (fun p => 3 ≤ p ∧ survivesTrialDivision p = true)

private theorem sievedWindow_eq_blocks : sievedWindow = Finset.univ.biUnion sievedBlock := by
  ext p
  simp only [sievedWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_univ, true_and, sievedBlock, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, hlo, hp⟩
    refine ⟨⟨(p - 1) / 64, by omega⟩, ⟨?_, ?_⟩, hlo, hp⟩
    · change 64 * ((p - 1) / 64) + 1 ≤ p
      omega
    · change p < 64 * ((p - 1) / 64 + 1) + 1
      omega
  · rintro ⟨i, ⟨_, hhi⟩, hlo, hp⟩
    exact ⟨by have := i.isLt; omega, hlo, hp⟩

private theorem sievedBlocks_disjoint : Set.PairwiseDisjoint
    (↑(Finset.univ : Finset (Fin 16))) sievedBlock := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hpi).1
  have hj := Finset.mem_Ico.mp (Finset.mem_filter.mp hpj).1
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  omega

private theorem product_bound_from_blocks (f : ℕ → ℚ) (hf : ∀ p, 0 ≤ f p)
    (u : Fin 16 → ℚ) (hu : ∀ i, (∏ p ∈ sievedBlock i, f p) ≤ u i) :
    (∏ p ∈ sievedWindow, f p) ≤ ∏ i : Fin 16, u i := by
  rw [sievedWindow_eq_blocks, Finset.prod_biUnion sievedBlocks_disjoint]
  exact Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun p _ => hf p) (fun i _ => hu i)

/-- Upper bounds for the square weights in successive blocks, scaled by 10^9. -/
private def baselineTable : Fin 16 → ℕ :=
  ![1212254285, 1001652069, 1000488940, 1000227952,
    1000147984, 1000078626, 1000057491, 1000048257,
    1000026634, 1000027430, 1000024841, 1000016565,
    1000015480, 1000011997, 1000009248, 1000010116]

private def baselineUpper (i : Fin 16) : ℚ :=
  (baselineTable i : ℚ) / 1000000000

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem baseline_block_certificate (i : Fin 16) :
    (∏ p ∈ sievedBlock i, weight (p ^ 2)) ≤ baselineUpper i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 2048 in
private theorem baseline_certificate :
    (∏ p ∈ sievedWindow, weight (p ^ 2)) * (1537 / 1536) ≤ (2433 : ℚ) / 2000 := by
  refine (mul_le_mul_of_nonneg_right
    (product_bound_from_blocks (fun p => weight (p ^ 2))
      (fun p => zero_le_one.trans (one_le_weight _)) baselineUpper baseline_block_certificate)
    (by norm_num)).trans ?_
  decide +kernel

private theorem baseline_weight_bound_tight {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors.erase 2, weight (p ^ 2)) ≤ (2433 : ℚ) / 2000 := by
  apply le_trans (product_bound_with_prime_tail hn (S := n.primeFactors.erase 2) (fun _ h => h)
    (f := fun p => weight (p ^ 2)) (g := fun p => weight (p ^ 2))
    (fun p _ => one_le_weight _) (fun p => one_le_weight _) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl))
  exact baseline_certificate

private def smallOrdinary : Finset ℕ := {3, 5, 7, 11, 13}

/-- The only possible support of four exponent-one odd primes above valuation six. -/
def fourPrimeSupport : Finset ℕ := {3, 5, 7, 13}

private def competingSupport : Finset ℕ := {3, 5, 7, 11}

private def cappedUpgrade (U : Finset ℕ) : ℚ :=
  (∏ p ∈ U, upgrade p) * upgrade 17 ^ (4 - U.card)

private theorem small_primes_certificate :
    ∀ i : Fin 17, i.val.Prime → i.val ≠ 2 → i.val ∈ smallOrdinary := by
  decide +kernel

private theorem one_le_upgrade {p : ℕ} (hp : 3 ≤ p) : 1 ≤ upgrade p := by
  rw [upgrade_eq (by omega : 0 < p)]
  have hpq : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hnon : 0 ≤ ((p : ℚ) - 1) / ((p : ℚ) ^ 2 + 1) :=
    div_nonneg (by linarith) (by positivity)
  linarith

private theorem upgrade_le_capped {T : Finset ℕ} (hc : T.card ≤ 4)
    (hprime : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ T, upgrade p) ≤ cappedUpgrade (T ∩ smallOrdinary) := by
  let U := T ∩ smallOrdinary
  let V := T \ U
  have hU : U ⊆ T := Finset.inter_subset_left
  have hV : V ⊆ T := Finset.sdiff_subset
  have hVcard : V.card ≤ 4 - U.card := by
    change (T \ U).card ≤ _
    rw [Finset.card_sdiff_of_subset hU]
    omega
  have hUpper (p : ℕ) (hp : p ∈ V) : upgrade p ≤ upgrade 17 := by
    obtain ⟨hpP, hp2⟩ := hprime p (hV hp)
    have hp17 : 17 ≤ p := by
      by_contra! hlt
      have hs : p ∈ smallOrdinary := small_primes_certificate ⟨p, hlt⟩ hpP hp2
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hV hp, hs⟩)
    exact upgrade_antitone (by decide) hp17
  have hNonneg (p : ℕ) (hp : p ∈ T) : 0 ≤ upgrade p := by
    obtain ⟨hpP, hp2⟩ := hprime p hp
    exact zero_le_one.trans (one_le_upgrade (odd_prime_ge_three hpP hp2))
  change (∏ p ∈ T, upgrade p) ≤ (∏ p ∈ U, upgrade p) * upgrade 17 ^ (4 - U.card)
  rw [← Finset.prod_sdiff hU, mul_comm (∏ p ∈ V, upgrade p)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun p hp => hNonneg p (hU hp))
  calc
    _ ≤ ∏ _p ∈ V, upgrade 17 := Finset.prod_le_prod (fun p hp => hNonneg p (hV hp)) hUpper
    _ = upgrade 17 ^ V.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (one_le_upgrade (by decide : 3 ≤ (17 : ℕ))) hVcard

private theorem support_certificate :
    ∀ U ∈ smallOrdinary.powerset, U.card ≤ 4 →
      (¬ ({3, 5} : Finset ℕ) ⊆ U → (2433 : ℚ) / 2000 * cappedUpgrade U ≤ 19 / 10) ∧
      (¬ competingSupport ⊆ U → ¬ fourPrimeSupport ⊆ U →
        (2433 : ℚ) / 2000 * cappedUpgrade U ≤ 1991 / 1000) := by
  decide +kernel

private theorem binary_factor_dvd {a k r q : ℕ} (ha : a % k = r)
    (hperiod : (2 : ZMod q) ^ k = 1) (hroot : 1 + (2 : ZMod q) ^ r = 0) :
    q ∣ 1 + 2 ^ a := by
  have he : a = k * (a / k) + r := by
    rw [← ha, add_comm, Nat.mod_add_div]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [he, pow_add, pow_mul, hperiod, one_pow, one_mul]
  exact hroot

private theorem square_dvd_of_two_sources {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : Nat.Coprime (q ^ 2) 2) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hne : p ≠ r) (hdp : q ∣ 1 + p ^ n.factorization p)
    (hdr : q ∣ 1 + r ^ n.factorization r) :
    q ^ 2 ∣ n := by
  let f := fun t : ℕ => 1 + t ^ n.factorization t
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hr⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hne] at hd
  apply hq.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn, pow_two]
  exact (mul_dvd_mul hdp hdr).trans hd

private theorem square_not_dvd_of_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ simpleOddPrimeFactors n) : ¬ p ^ 2 ∣ n := by
  obtain ⟨_, hpN, hval⟩ := mem_simple.mp hp
  intro hd
  have := ((Nat.prime_of_mem_primeFactors hpN).pow_dvd_iff_le_factorization hn.2.ne').mp hd
  omega

private theorem two_in_factors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩

private theorem no_three_five_when_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hodd : n.factorization 2 % 2 = 1) :
    ¬ ({3, 5} : Finset ℕ) ⊆ simpleOddPrimeFactors n := by
  intro h
  have h3 : 3 ∈ simpleOddPrimeFactors n := h (by decide)
  have h5 : 5 ∈ simpleOddPrimeFactors n := h (by decide)
  obtain ⟨_, h5N, h5e⟩ := mem_simple.mp h5
  exact square_not_dvd_of_simple hn h3 (square_dvd_of_two_sources hn (by decide)
    (two_in_factors hn) h5N (by decide) (binary_factor_dvd hodd (by decide) (by decide))
    (by rw [h5e, pow_one]; decide))

private theorem no_competing_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ¬ competingSupport ⊆ simpleOddPrimeFactors n := by
  intro h
  have h3 : 3 ∈ simpleOddPrimeFactors n := h (by decide)
  obtain ⟨_, h5N, h5e⟩ := mem_simple.mp (h (show 5 ∈ competingSupport by decide))
  obtain ⟨_, h11N, h11e⟩ := mem_simple.mp (h (show 11 ∈ competingSupport by decide))
  exact square_not_dvd_of_simple hn h3 (square_dvd_of_two_sources hn (by decide)
    h5N h11N (by decide) (by rw [h5e, pow_one]; decide) (by rw [h11e, pow_one]; decide))

/-- Above valuation six, a unitary perfect number with at most four odd primes of
exponent one must have precisely the support `{3,5,7,13}` and even valuation. -/
theorem four_simple_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcard : (simpleOddPrimeFactors n).card ≤ 4) (hval : 7 ≤ n.factorization 2) :
    simpleOddPrimeFactors n = fourPrimeSupport ∧ Even (n.factorization 2) := by
  let T := simpleOddPrimeFactors n
  let U := T ∩ smallOrdinary
  have hTU : U ⊆ T := Finset.inter_subset_left
  have hUmem : U ∈ smallOrdinary.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hUc : U.card ≤ 4 := (Finset.card_le_card hTU).trans hcard
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_simple.mp hp).2.1, (mem_simple.mp hp).1⟩
  have hbound : residualRatio (n.factorization 2) ≤ (2433 : ℚ) / 2000 * cappedUpgrade U := by
    calc
      _ ≤ (∏ p ∈ n.primeFactors.erase 2, weight (p ^ 2)) * (∏ p ∈ T, upgrade p) :=
        odd_weights_le_upgrades hn rfl rfl
      _ ≤ _ := mul_le_mul (baseline_weight_bound_tight hn.2) (upgrade_le_capped hcard hPrime)
        (Finset.prod_nonneg fun p _ => div_nonneg (zero_le_one.trans (one_le_weight p))
          (zero_le_one.trans (one_le_weight (p ^ 2)))) (by norm_num)
  have hEven : n.factorization 2 % 2 = 0 := by
    by_contra hm
    have hm' : n.factorization 2 % 2 = 1 := by omega
    have hNot : ¬ ({3, 5} : Finset ℕ) ⊆ U := fun h =>
      no_three_five_when_odd hn hm' (h.trans hTU)
    have hle := hbound.trans ((support_certificate U hUmem hUc).1 hNot)
    have hlower : (256 : ℚ) / 129 ≤ residualRatio (n.factorization 2) := by
      have h := residualRatio_mono hval
      norm_num [residualRatio] at h ⊢
      exact h
    linarith
  have hNot : ¬ competingSupport ⊆ U := fun h => no_competing_support hn (h.trans hTU)
  have hSupport : fourPrimeSupport ⊆ U := by
    by_contra h
    have hle := hbound.trans ((support_certificate U hUmem hUc).2 hNot h)
    have hval8 : 8 ≤ n.factorization 2 := by omega
    have hlower : (512 : ℚ) / 257 ≤ residualRatio (n.factorization 2) := by
      have h := residualRatio_mono hval8
      norm_num [residualRatio] at h ⊢
      exact h
    linarith
  refine ⟨(Finset.eq_of_subset_of_card_le (hSupport.trans hTU) ?_).symm, ?_⟩
  · exact hcard.trans (by decide : 4 ≤ fourPrimeSupport.card)
  · rwa [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]

private def constrainedExponent (p : ℕ) : ℕ :=
  if 5 ∣ 1 + p ^ 2 ∨ 13 ∣ 1 + p ^ 2 then 3 else 2

private def constrainedWeight (p : ℕ) : ℚ :=
  if p ∈ fourPrimeSupport then 1 else weight (p ^ constrainedExponent p)

/-- Upper bounds for the constrained weights in successive blocks, scaled by 10^9. -/
private def constrainedTable : Fin 16 → ℕ :=
  ![1013798024, 1000595438, 1000245819, 1000081487,
    1000038164, 1000024452, 1000035128, 1000022088,
    1000009871, 1000008100, 1000011176, 1000009265,
    1000006170, 1000004074, 1000003554, 1000003046]

private def constrainedUpper (i : Fin 16) : ℚ :=
  (constrainedTable i : ℚ) / 1000000000

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem constrained_block_certificate (i : Fin 16) :
    (∏ p ∈ sievedBlock i, constrainedWeight p) ≤ constrainedUpper i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 2048 in
private theorem constrained_product_certificate :
    (128 : ℚ) / 65 * ((∏ p ∈ sievedWindow, constrainedWeight p) * (1537 / 1536)) ≤
      19999 / 10000 := by
  have h := product_bound_from_blocks constrainedWeight (fun p => by
    unfold constrainedWeight
    split
    · exact zero_le_one
    · exact zero_le_one.trans (one_le_weight _)) constrainedUpper constrained_block_certificate
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by norm_num))
    (by norm_num)).trans ?_
  decide +kernel

private theorem no_extra_source {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ simpleOddPrimeFactors n) (hcop : Nat.Coprime (q ^ 2) 2)
    (hp : p ∈ n.primeFactors.erase 2) (hbinary : q ∣ 1 + 2 ^ n.factorization 2) :
    ¬ q ∣ 1 + p ^ n.factorization p := by
  obtain ⟨hpne, hpN⟩ := Finset.mem_erase.mp hp
  intro hdiv
  exact square_not_dvd_of_simple hn hq
    (square_dvd_of_two_sources hn hcop hpN (two_in_factors hn) hpne hdiv hbinary)

private theorem mod_twelve_weight_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : simpleOddPrimeFactors n = fourPrimeSupport) (ha : n.factorization 2 % 12 = 6) :
    residualRatio (n.factorization 2) ≤ 19999 / 10000 := by
  let O := n.primeFactors.erase 2
  let T := fourPrimeSupport
  let R := O \ T
  let f := fun p : ℕ => weight (p ^ n.factorization p)
  have hT : T ⊆ O := by
    intro p hp
    have hm : p ∈ simpleOddPrimeFactors n := hS.symm ▸ hp
    exact (Finset.mem_filter.mp hm).1
  have hR : R ⊆ O := Finset.sdiff_subset
  have hRep (p : ℕ) (hp : p ∈ R) : 2 ≤ n.factorization p := by
    obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp (hR hp)
    have hpos := (Nat.prime_of_mem_primeFactors hpN).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hpN)
    have hne : n.factorization p ≠ 1 := by
      intro he
      have hm := mem_simple.mpr ⟨hp2, hpN, he⟩
      have ht : p ∈ fourPrimeSupport := hS ▸ hm
      exact (Finset.mem_sdiff.mp hp).2 ht
    omega
  have hb : 65 ∣ 1 + 2 ^ n.factorization 2 := binary_factor_dvd ha (by decide) (by decide)
  have h5 : 5 ∈ simpleOddPrimeFactors n := hS.symm ▸ (by decide : 5 ∈ fourPrimeSupport)
  have h13 : 13 ∈ simpleOddPrimeFactors n := hS.symm ▸ (by decide : 13 ∈ fourPrimeSupport)
  have hExp (p : ℕ) (hp : p ∈ R) : constrainedExponent p ≤ n.factorization p := by
    have hRep' := hRep p hp
    unfold constrainedExponent
    split
    · rename_i hdiv
      by_contra! ht
      have he : n.factorization p = 2 := by omega
      rcases hdiv with h5d | h13d
      · have hforbid := no_extra_source hn h5 (by decide) (hR hp)
          ((by decide : 5 ∣ (65 : ℕ)).trans hb)
        exact hforbid (by rw [he]; exact h5d)
      · have hforbid := no_extra_source hn h13 (by decide) (hR hp)
          ((by decide : 13 ∣ (65 : ℕ)).trans hb)
        exact hforbid (by rw [he]; exact h13d)
    · exact hRep'
  have hRbound : (∏ p ∈ R, f p) ≤
      (∏ p ∈ sievedWindow, constrainedWeight p) * (1537 / 1536) := by
    apply product_bound_with_prime_tail hn.2 hR (fun p _ => one_le_weight _)
    · intro p
      unfold constrainedWeight
      split
      · exact le_rfl
      · exact one_le_weight _
    · intro p hp _
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hR hp)).2
      unfold constrainedWeight
      rw [if_neg (Finset.mem_sdiff.mp hp).2]
      exact weight_antitone (pow_pos hpP.pos _) (Nat.pow_le_pow_right hpP.pos (hExp p hp))
    · intro p hp _
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hR hp)).2
      exact weight_antitone (pow_pos hpP.pos _) (Nat.pow_le_pow_right hpP.pos (hRep p hp))
  have hTval : (∏ p ∈ T, f p) = (128 : ℚ) / 65 := by
    calc
      _ = ∏ p ∈ T, weight p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hm : p ∈ simpleOddPrimeFactors n := hS.symm ▸ hp
        simp only [f, (mem_simple.mp hm).2.2, pow_one]
      _ = _ := by norm_num [T, fourPrimeSupport, weight, Finset.prod_insert]
  rw [← component_ratio hn]
  change (∏ p ∈ O, f p) ≤ _
  rw [← Finset.prod_sdiff hT, hTval, mul_comm (∏ p ∈ R, f p)]
  exact (mul_le_mul_of_nonneg_left hRbound (by norm_num)).trans constrained_product_certificate

private theorem unitary_perfect_87360_checked : Erdos1052.IsUnitaryPerfect 87360 := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod (by decide : (87360 : ℕ) ≠ 0)
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add (by decide)] at h
  have hprod : (∏ p ∈ (87360 : ℕ).primeFactors, (1 + p ^ (87360 : ℕ).factorization p)) =
      2 * 87360 := by
    decide +kernel
  rw [hprod] at h
  change _ + 87360 = 87360 + 87360 at h
  exact ⟨Nat.add_right_cancel h, by decide⟩

/-- In the valuation class 6 modulo 12, 87360 is the only unitary perfect
number with at most four odd prime divisors of exponent one. -/
theorem at_most_four_simple_mod_twelve_iff (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (simpleOddPrimeFactors n).card ≤ 4 ∧
      n.factorization 2 % 12 = 6) ↔ n = 87360 := by
  constructor
  · rintro ⟨hn, hcard, hmod⟩
    by_cases hval : n.factorization 2 ≤ 6
    · rcases eq_known_of_v2_le_six hn hval with rfl | rfl | rfl | rfl
      · have hv : (6 : ℕ).factorization 2 = 1 := by decide +kernel
        rw [hv] at hmod
        omega
      · have hv : (60 : ℕ).factorization 2 = 2 := by decide +kernel
        rw [hv] at hmod
        omega
      · have hv : (90 : ℕ).factorization 2 = 1 := by decide +kernel
        rw [hv] at hmod
        omega
      · rfl
    have hev : 18 ≤ n.factorization 2 := by omega
    have hS := (four_simple_support hn hcard (by omega)).1
    have hbound := mod_twelve_weight_bound hn hS hmod
    have hcontra := (residualRatio_mono hev).trans hbound
    exact False.elim ((by decide +kernel : ¬ residualRatio 18 ≤ 19999 / 10000) hcontra)
  · rintro rfl
    exact ⟨unitary_perfect_87360_checked, by decide +kernel, by decide +kernel⟩


private theorem binary_divisor_dvd {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : Nat.Coprime d 2) (hd : d ∣ 1 + 2 ^ n.factorization 2) : d ∣ n := by
  apply hc.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (two_in_factors hn))

private theorem no_valuation_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : simpleOddPrimeFactors n = fourPrimeSupport) (ha : n.factorization 2 = 10) : False := by
  have h5 : 5 ∈ simpleOddPrimeFactors n := hS.symm ▸ (by decide : 5 ∈ fourPrimeSupport)
  exact square_not_dvd_of_simple hn h5
    (binary_divisor_dvd hn (by decide) (by rw [ha]; decide))

private theorem no_valuation_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : simpleOddPrimeFactors n = fourPrimeSupport) (ha : n.factorization 2 = 8) : False := by
  let O := n.primeFactors.erase 2
  let R := O \ fourPrimeSupport
  let F := fun p : ℕ => 1 + p ^ n.factorization p
  let f := fun p : ℕ => weight (p ^ n.factorization p)
  have hT : fourPrimeSupport ⊆ O := by
    intro p hp
    have h := (mem_simple.mp (hS.symm ▸ hp)).1
    exact Finset.mem_erase.mpr ⟨h, (mem_simple.mp (hS.symm ▸ hp)).2.1⟩
  have hR : R ⊆ O := Finset.sdiff_subset
  have hpP (p : ℕ) (hp : p ∈ R) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (hR hp)).2
  have hp2 (p : ℕ) (hp : p ∈ R) : p ≠ 2 := (Finset.mem_erase.mp (hR hp)).1
  have he (p : ℕ) (hp : p ∈ fourPrimeSupport) : n.factorization p = 1 :=
    (mem_simple.mp (hS.symm ▸ hp)).2.2
  have hRep (p : ℕ) (hp : p ∈ R) : 2 ≤ n.factorization p := by
    have hpN := (Finset.mem_erase.mp (hR hp)).2
    have hpos := (hpP p hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpN)
    have hne : n.factorization p ≠ 1 := fun he =>
      (Finset.mem_sdiff.mp hp).2 (hS ▸ mem_simple.mpr ⟨hp2 p hp, hpN, he⟩)
    omega
  have h8ProdT : (∏ p ∈ fourPrimeSupport, F p) = 2688 := by
    calc
      _ = ∏ p ∈ fourPrimeSupport, (1 + p) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [F, he p hp]
      _ = _ := by decide +kernel
  have h2Rep (p : ℕ) (hp : p ∈ R) : 2 ∣ F p := by
    have hodd := (hpP p hp).odd_of_ne_two (hp2 p hp)
    rw [show F p = p ^ n.factorization p + 1 by simp [F, add_comm], ← even_iff_two_dvd]
    exact (hodd.pow).add_one
  have hRepDvd : 2 ^ R.card ∣ ∏ p ∈ R, F p := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2Rep
  have hDvd : 2 ^ (7 + R.card) ∣ 2 * n := by
    have hSmall : 2 ^ 7 ∣ ∏ p ∈ fourPrimeSupport, F p := by rw [h8ProdT]; decide
    rw [← prod_eq_two_mul hn, pow_add]
    have hprod : (∏ p ∈ O, F p) ∣ ∏ p ∈ n.primeFactors, F p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
    apply Dvd.dvd.trans _ hprod
    rw [← Finset.prod_sdiff hT, mul_comm (∏ p ∈ R, F p)]
    exact mul_dvd_mul hSmall hRepDvd
  have hCard : R.card ≤ 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hDvd
    rw [padicValNat.mul (by norm_num) hn.2.ne', padicValNat_self,
      ← Nat.factorization_def n Nat.prime_two, ha] at hle
    omega
  have h257Dvd : 257 ∣ n := binary_divisor_dvd hn (by decide) (by rw [ha]; decide)
  have h257N : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h257Dvd, hn.2.ne'⟩
  have h257 : 257 ∈ R :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h257N⟩, by decide⟩
  let D := R.erase 257
  have hDC : D.card ≤ 1 := by
    change (R.erase 257).card ≤ _
    rw [Finset.card_erase_of_mem h257]
    omega
  have hLower (p : ℕ) (hp : p ∈ R) : 11 ≤ p := by
    have hP := hpP p hp
    have hn2 := hp2 p hp
    have hnT := (Finset.mem_sdiff.mp hp).2
    by_contra! h
    interval_cases p <;> first | exact hn2 rfl | exact hnT (by decide) | norm_num at hP
  have hDBound : (∏ p ∈ D, f p) ≤ weight (11 ^ 2) := by
    calc
      _ ≤ ∏ _p ∈ D, weight (11 ^ 2) := by
        apply Finset.prod_le_prod (fun p _ => zero_le_one.trans (one_le_weight _))
        intro p hp
        have hp' := Finset.mem_of_mem_erase hp
        have hpow := (Nat.pow_le_pow_left (hLower p hp') 2).trans
          (Nat.pow_le_pow_right (hpP p hp').pos (hRep p hp'))
        exact weight_antitone (by decide) hpow
      _ = weight (11 ^ 2) ^ D.card := Finset.prod_const _
      _ ≤ _ := by simpa only [pow_one] using
        pow_le_pow_right₀ (one_le_weight (11 ^ 2)) hDC
  have h257W : f 257 ≤ weight (257 ^ 2) := weight_antitone (by decide)
    (Nat.pow_le_pow_right (by decide) (hRep 257 h257))
  have hRBound : (∏ p ∈ R, f p) ≤ weight (11 ^ 2) * weight (257 ^ 2) := by
    rw [← Finset.prod_erase_mul _ _ h257]
    exact mul_le_mul hDBound h257W (zero_le_one.trans (one_le_weight _))
      (zero_le_one.trans (one_le_weight _))
  have hTWeight : (∏ p ∈ fourPrimeSupport, f p) = (128 : ℚ) / 65 := by
    calc
      _ = ∏ p ∈ fourPrimeSupport, weight p := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [f, he p hp]
      _ = _ := by norm_num [fourPrimeSupport, weight, Finset.prod_insert]
  have hbound : residualRatio 8 ≤ (weight (11 ^ 2) * weight (257 ^ 2)) * (128 / 65) := by
    rw [← ha, ← component_ratio hn]
    change (∏ p ∈ O, f p) ≤ _
    rw [← Finset.prod_sdiff hT, hTWeight]
    exact mul_le_mul_of_nonneg_right hRBound (by norm_num)
  exact (by decide +kernel : ¬ residualRatio 8 ≤ (weight (11 ^ 2) * weight (257 ^ 2)) * (128 / 65)) hbound

/-- Any remaining unitary perfect number with at most four odd prime divisors
of exponent one has support `{3,5,7,13}` and even valuation at least twelve,
outside the valuation class 6 modulo 12. -/
theorem four_simple_classification {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcard : (simpleOddPrimeFactors n).card ≤ 4) :
    (n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360) ∨
      (simpleOddPrimeFactors n = fourPrimeSupport ∧ 12 ≤ n.factorization 2 ∧
        Even (n.factorization 2) ∧ n.factorization 2 % 12 ≠ 6) := by
  by_cases hval : n.factorization 2 ≤ 6
  · exact Or.inl (eq_known_of_v2_le_six hn hval)
  obtain ⟨hS, he⟩ := four_simple_support hn hcard (by omega)
  have hEven : n.factorization 2 % 2 = 0 := by
    rwa [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at he
  have hLower : 12 ≤ n.factorization 2 := by
    by_contra! hlt
    have hcases : n.factorization 2 = 8 ∨ n.factorization 2 = 10 := by omega
    rcases hcases with h8 | h10
    · exact no_valuation_eight hn hS h8
    · exact no_valuation_ten hn hS h10
  by_cases h12 : n.factorization 2 % 12 = 6
  · exact Or.inl (Or.inr (Or.inr (Or.inr ((at_most_four_simple_mod_twelve_iff n).mp
      ⟨hn, hcard, h12⟩))))
  · exact Or.inr ⟨hS, hLower, he, h12⟩

end OMA.Erdos1052BoundedValuation

open OMA.Erdos1052BoundedValuation

theorem revised_H1_checked :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      T.card ≤ 4 →
      n ≤ 87360 ∨
        (T = {3, 5, 7, 13} ∧ 12 ≤ n.factorization 2 ∧ Even (n.factorization 2) ∧
          n.factorization 2 % 12 ≠ 6) := by
  intro n hn T hcard
  have hT : simpleOddPrimeFactors n = T := by
    ext p
    simp only [simpleOddPrimeFactors, T, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [← hT] at hcard ⊢
  rcases four_simple_classification hn hcard with (he | he | he | he) | hrem
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr hrem

