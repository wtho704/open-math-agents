import OMAStatements.S_oeis_a380060

open PowerSeries OMA.S_oeis_a380060

private noncomputable def fixedPointMap (A : PowerSeries ℤ) : PowerSeries ℤ :=
  1 + 2 * PowerSeries.mk (fun k => ∑ m ∈ Finset.Icc 1 k, coeff k (summand A m))

private theorem mul_sub_mul_dvd {R : Type*} [CommRing R] {d a b u v : R}
    (hab : d ∣ a - b) (huv : d ∣ u - v) : d ∣ a * u - b * v := by
  rw [show a * u - b * v = (a - b) * u + b * (u - v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hab u) (dvd_mul_of_dvd_right huv b)

private theorem invOneSub_congr {n : ℕ} {F G : PowerSeries ℤ}
    (h : (X : PowerSeries ℤ) ^ n ∣ F - G) : X ^ n ∣ invOneSub F - invOneSub G := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  simp only [map_sub, sub_eq_zero, invOneSub, coeff_mk]
  apply Finset.sum_congr rfl
  intro j _
  have hc := X_pow_dvd_iff.mp (h.trans (sub_dvd_pow_sub_pow F G j)) k hk
  simpa only [map_sub, sub_eq_zero] using hc

private theorem summand_congr {n m : ℕ} {A B : PowerSeries ℤ} (hm : 0 < m)
    (h : (X : PowerSeries ℤ) ^ n ∣ A - B) : X ^ (n + 1) ∣ summand A m - summand B m := by
  have hsame : X ^ n ∣ (A - X ^ m) - (B - X ^ m) := by
    simpa only [sub_sub_sub_cancel_right] using h
  have hinner : X ^ n ∣ (X : PowerSeries ℤ) ^ m * A - X ^ m * B := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right h _
  have hleft := hsame.trans (sub_dvd_pow_sub_pow (A - X ^ m) (B - X ^ m) m)
  have hright := (invOneSub_congr hinner).trans
    (sub_dvd_pow_sub_pow (invOneSub (X ^ m * A)) (invOneSub (X ^ m * B)) m)
  have hdiv := mul_sub_mul_dvd hleft hright
  have hpos : 0 < m ^ 2 := by positivity
  refine (pow_dvd_pow X (by omega : n + 1 ≤ m ^ 2 + n)).trans ?_
  simp only [summand, mul_assoc, ← mul_sub, pow_add]
  exact mul_dvd_mul (dvd_refl _) hdiv

/-- Each shifted summand depends at degree `k` only on coefficients of `A`
strictly below degree `k`. -/
private theorem fixedPointMap_congr {n : ℕ} {A B : PowerSeries ℤ}
    (h : (X : PowerSeries ℤ) ^ n ∣ A - B) : X ^ (n + 1) ∣ fixedPointMap A - fixedPointMap B := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  simp only [fixedPointMap, map_sub, sub_eq_zero, map_add,
    show (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) by simp, coeff_C_mul, coeff_mk]
  congr 2
  apply Finset.sum_congr rfl
  intro m hm
  have hpos : 0 < m := (Finset.mem_Icc.mp hm).1
  have hc := X_pow_dvd_iff.mp (summand_congr hpos h) k hk
  simpa only [map_sub, sub_eq_zero] using hc

private noncomputable def approximation : ℕ → PowerSeries ℤ
  | 0 => 0
  | n + 1 => fixedPointMap (approximation n)

private theorem approximation_step (n : ℕ) :
    (X : PowerSeries ℤ) ^ n ∣ approximation (n + 1) - approximation n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change X ^ (n + 1) ∣ fixedPointMap (approximation (n + 1)) - fixedPointMap (approximation n)
    exact fixedPointMap_congr ih

private theorem approximation_stable {i n : ℕ} (h : i + 1 ≤ n) :
    coeff i (approximation n) = coeff i (approximation (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = i
    · subst n
      rfl
    have ht := X_pow_dvd_iff.mp (approximation_step n) i (by omega)
    rw [map_sub, sub_eq_zero] at ht
    exact ht.trans (ih (by omega))

private theorem exists_solution : ∃ A : PowerSeries ℤ, SatisfiesA380060 A := by
  let A := PowerSeries.mk fun i => coeff i (approximation (i + 1))
  have hagree (n : ℕ) : (X : PowerSeries ℤ) ^ n ∣ A - approximation n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, sub_eq_zero]
    simpa only [A, coeff_mk] using (approximation_stable (i := i) (n := n) (by omega)).symm
  refine ⟨A, ?_⟩
  change A = fixedPointMap A
  ext i
  have ht := X_pow_dvd_iff.mp (fixedPointMap_congr (hagree i)) i (Nat.lt_succ_self i)
  rw [map_sub, sub_eq_zero] at ht
  calc
    _ = coeff i (approximation (i + 1)) := by simp [A]
    _ = _ := ht.symm

private theorem inverse_identity {F : PowerSeries ℤ} (hF : (X : PowerSeries ℤ) ∣ F) :
    (1 - F) * invOneSub F = 1 := by
  ext n
  let P := ∑ j ∈ Finset.range (n + 1), F ^ j
  have htrunc : (X : PowerSeries ℤ) ^ (n + 1) ∣ invOneSub F - P := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    simp only [map_sub, sub_eq_zero, invOneSub, coeff_mk, P, map_sum]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hkj : k < j := by simpa [Finset.mem_range] using hj
    exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hF j) k hkj
  have hprod : (X : PowerSeries ℤ) ^ (n + 1) ∣ (1 - F) * invOneSub F - (1 - F) * P := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right htrunc _
  have hcoeff := X_pow_dvd_iff.mp hprod n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hcoeff
  have hgeom (j : ℕ) : (1 - F) * (∑ i ∈ Finset.range j, F ^ i) = 1 - F ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  change (coeff n) ((1 - F) * invOneSub F) = coeff n 1
  rw [hcoeff]
  dsimp only [P]
  rw [hgeom, map_sub]
  rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hF (n + 1)) n (Nat.lt_succ_self n), sub_zero]

private abbrev reduceTwo : PowerSeries ℤ →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

private theorem two_zero_series : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := ZMod 2)) h

private theorem reduce_solution (A : PowerSeries ℤ) (hA : SatisfiesA380060 A) :
    reduceTwo A = 1 := by
  have hfix : A = fixedPointMap A := hA
  simpa only [fixedPointMap, map_add, map_one, map_mul, map_ofNat,
    two_zero_series, zero_mul, add_zero] using congrArg reduceTwo hfix

/-- Since `A ≡ 1` modulo two, the numerator and denominator in each reduced
summand are the same. The remaining factor is `X^(m²)`. -/
private theorem reduce_summand (A : PowerSeries ℤ) (hmod : reduceTwo A = 1)
    {m : ℕ} (hm : 0 < m) : reduceTwo (summand A m) = X ^ (m ^ 2) := by
  have hX : (X : PowerSeries ℤ) ∣ X ^ m * A := by
    apply X_dvd_iff.mpr
    simp [hm.ne']
  have hi : (1 - (X : PowerSeries (ZMod 2)) ^ m) *
      reduceTwo (invOneSub (X ^ m * A)) = 1 := by
    simpa only [map_mul, map_sub, map_pow, PowerSeries.map_X, hmod, mul_one, map_one] using
      congrArg reduceTwo (inverse_identity hX)
  calc
    _ = X ^ (m ^ 2) * ((1 - X ^ m) * reduceTwo (invOneSub (X ^ m * A))) ^ m := by
      simp only [summand, map_mul, map_pow, map_sub, PowerSeries.map_X,
        hmod, mul_assoc, mul_pow]
    _ = _ := by rw [hi, one_pow, mul_one]

private theorem coefficient_pattern (A : PowerSeries ℤ) (hA : SatisfiesA380060 A)
    (n : ℕ) (hn : 1 ≤ n) :
    (coeff n A % 4 = 2 ↔ IsSquare n) ∧ (¬ IsSquare n → (4 : ℤ) ∣ coeff n A) := by
  classical
  let S := ∑ m ∈ Finset.Icc 1 n, coeff n (summand A m)
  have hfix : A = fixedPointMap A := hA
  have ha : coeff n A = 2 * S := by
    rw [hfix]
    simp only [fixedPointMap, map_add, coeff_one, if_neg (show n ≠ 0 by omega),
      show (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) by simp, coeff_C_mul, coeff_mk, zero_add, S]
  have hmod := reduce_solution A hA
  have hsum : (S : ZMod 2) = ∑ m ∈ Finset.Icc 1 n, (if n = m ^ 2 then 1 else 0) := by
    simp only [S, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro m hm
    calc
      _ = coeff n (reduceTwo (summand A m)) := rfl
      _ = _ := by rw [reduce_summand A hmod (Finset.mem_Icc.mp hm).1, coeff_X_pow]
  by_cases hs : IsSquare n
  · obtain ⟨r, hr⟩ := hs
    have hrSq : n = r ^ 2 := by simpa only [pow_two] using hr
    have hrPos : 0 < r := by
      by_contra! h
      have hrZero : r = 0 := by omega
      simp [hrZero] at hrSq
      omega
    have hrLe : r ≤ n := by
      rw [hrSq, pow_two]
      exact Nat.le_mul_of_pos_right r hrPos
    have hS : (S : ZMod 2) = 1 := by
      rw [hsum, Finset.sum_eq_single_of_mem r (Finset.mem_Icc.mpr ⟨hrPos, hrLe⟩)]
      · rw [if_pos hrSq]
      · intro m _ hne
        refine if_neg (fun h => hne ?_)
        exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (h.symm.trans hrSq)
    have hodd : S % 2 = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff' S 1 2).mp (by simpa using hS)
    have hres : coeff n A % 4 = 2 := by omega
    simp [hres, show IsSquare n from ⟨r, hr⟩]
  · have hS : (S : ZMod 2) = 0 := by
      rw [hsum]
      apply Finset.sum_eq_zero
      intro m _
      exact if_neg (fun h => hs ⟨m, by simpa only [pow_two] using h⟩)
    have heven : (2 : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd S 2).mp hS
    have hres : coeff n A % 4 ≠ 2 := by omega
    have hdvd : (4 : ℤ) ∣ coeff n A := by omega
    simp [hres, hs, hdvd]

theorem OMA.solution : type_of% @OMA.S_oeis_a380060.main := by
  exact ⟨exists_solution, coefficient_pattern⟩
