import OMAReductions.R_oeis_a384955_R1_H2_R1

open OMA.S_oeis_a384955

namespace DecimalMultinomial

-- The next six lemmas are from the parent reduction by @italianconcerto.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a1c2f6a2f9e689ab84199dd4914bfe7350d39d03/reductions/oeis-a384955.R1.H2.R1.lean#L19-L64
private theorem prod_dvd (ds : List ℕ) : (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum)

private theorem prod_ne (ds : List ℕ) : (ds.map Nat.factorial).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Nat.factorial_ne_zero, ih]

private theorem fact_eq (m : ℕ) :
    (Nat.digits 10 m).sum.factorial = a m * ((Nat.digits 10 m).map Nat.factorial).prod := by
  dsimp only [a]
  exact (Nat.div_mul_cancel (prod_dvd _)).symm

private theorem leg (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p - 1) * n.factorial.factorization p + (Nat.digits p n).sum = n := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

private theorem legList (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p - 1) * ((ds.map Nat.factorial).prod).factorization p
      + (ds.map fun d => (Nat.digits p d).sum).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (prod_ne ds), Finsupp.add_apply, Nat.mul_add]
    have := leg p hp d
    linarith

private theorem key (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p - 1) * (a m).factorization p + (Nat.digits p (Nat.digits 10 m).sum).sum
      = ((Nat.digits 10 m).map fun d => (Nat.digits p d).sum).sum := by
  have h1 := leg p hp (Nat.digits 10 m).sum
  have h2 := legList p hp (Nat.digits 10 m)
  have ha : a m ≠ 0 := by
    intro h
    have e := fact_eq m
    rw [h, zero_mul] at e
    exact Nat.factorial_ne_zero _ e
  rw [fact_eq, Nat.factorization_mul ha (prod_ne _), Finsupp.add_apply, Nat.mul_add] at h1
  linarith

/-- A linear combination of the three digit sums has nonnegative slack on
every decimal digit. A final digit 5 contributes 52 units of slack. -/
private lemma digit_bound (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    3 * ds.sum + 7 * (ds.map fun d => (Nat.digits 5 d).sum).sum ≤
      6 * (ds.map fun d => (Nat.digits 3 d).sum).sum +
      28 * (ds.map fun d => (Nat.digits 2 d).sum).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have table : ∀ d : Fin 10, 3*d.val + 7*(Nat.digits 5 d.val).sum ≤
        6*(Nat.digits 3 d.val).sum + 28*(Nat.digits 2 d.val).sum := by decide +kernel
    have one : 3*d + 7*(Nat.digits 5 d).sum ≤ 6*(Nat.digits 3 d).sum + 28*(Nat.digits 2 d).sum :=
      table ⟨d,h d (by simp)⟩
    have rest := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma peel (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (Nat.digits b n).sum ≤ b - 1 + (Nat.digits b (n/b)).sum := by
  by_cases h : n = 0
  · simp [h]
  rw [Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero h), List.sum_cons]
  have := Nat.mod_lt n (by omega : 0 < b)
  omega

/-- Stripping five binary and three ternary digits suffices to reduce the
remaining inequality to a bounded computation. -/
private theorem small_sum (s : ℕ) (large : 25 ≤ s)
    (bound : 3*s + 68 + 7*(Nat.digits 5 s).sum ≤
      6*(Nat.digits 3 s).sum + 28*(Nat.digits 2 s).sum) : False := by
  have bs : s < 100 := by
    have p := peel 2 (by decide)
    have q := peel 3 (by decide)
    have p1 := p s
    have p2 := p (s/2)
    have p3 := p (s/2/2)
    have p4 := p (s/2/2/2)
    have p5 := p (s/2/2/2/2)
    have q1 := q s
    have q2 := q (s/3)
    have q3 := q (s/3/3)
    have := Nat.digit_sum_le 2 (s/2/2/2/2/2)
    have := Nat.digit_sum_le 3 (s/3/3/3)
    omega
  have table : ∀ t : Fin 100, 25 ≤ t.val →
      6*(Nat.digits 3 t.val).sum + 28*(Nat.digits 2 t.val).sum <
        3*t.val + 68 + 7*(Nat.digits 5 t.val).sum := by decide +kernel
  exact (not_lt_of_ge bound) (table ⟨s,bs⟩ large)

theorem exclude (m : ℕ) (hm : 0 < m) (h5 : 5 ∣ m) (hodd : ¬ 2 ∣ m)
    (hS : 25 ≤ (Nat.digits 10 m).sum) (h9 : ¬ 9 ∣ (Nat.digits 10 m).sum)
    (heq : a m = 10^((a m).factorization 2)*m) : False := by
  -- The valuation comparison follows the argument in the parent reduction.
  have v5 : (a m).factorization 2 + 1 ≤ (a m).factorization 5 := by
    have h10 : (10 : ℕ).factorization 5 = 1 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.prime_two.factorization, (by norm_num : Nat.Prime 5).factorization]
    have hpos := Nat.Prime.factorization_pos_of_dvd (by norm_num : Nat.Prime 5) hm.ne' h5
    generalize (a m).factorization 2 = t at heq
    rw [heq, Nat.factorization_mul (by positivity) hm.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, h10]
    simp only [smul_eq_mul, mul_one]
    omega
  have v3 : (a m).factorization 3 ≤ 1 := by
    have ha : a m ≠ 0 := by rw [heq]; positivity
    by_contra! bad
    have hd : 9 ∣ a m :=
      (Nat.prime_three.pow_dvd_iff_le_factorization ha).mpr (show 2 ≤ _ by omega)
    have same : a m ≡ m [MOD 9] := by
      rw [heq]
      simpa only [one_pow, one_mul] using
        (((show 10 ≡ 1 [MOD 9] by decide).pow ((a m).factorization 2)).mul_right m)
    exact h9 ((Nat.nine_dvd_iff m).mp ((same.dvd_iff dvd_rfl).mp hd))
  have last : m % 10 = 5 := by omega
  have k2 := key 2 Nat.prime_two m
  have k3 := key 3 Nat.prime_three m
  have k5 := key 5 (by norm_num) m
  apply small_sum _ hS
  have rest := digit_bound (Nat.digits 10 (m/10))
    (fun d hd => Nat.digits_lt_base (by decide) hd)
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hm, last] at k2 k3 k5 ⊢
  simp only [List.map_cons, List.sum_cons, show (Nat.digits 2 5).sum = 2 by decide,
    show (Nat.digits 3 5).sum = 3 by decide, show (Nat.digits 5 5).sum = 1 by decide] at k2 k3 k5 ⊢
  omega

end DecimalMultinomial

theorem OMA.solution : OMA.R_oeis_a384955_R1_H2_R1.H1 := by
  exact DecimalMultinomial.exclude
