import OMAStatements.S_oeis_a397356
import Mathlib

open PowerSeries
open scoped Classical

private abbrev Series := PowerSeries (ZMod 2)

private noncomputable def binaryCatalan : Series := PowerSeries.map (Nat.castRingHom (ZMod 2)) catalanSeries

private noncomputable def inverseCatalan : Series := 1 - X * binaryCatalan

private theorem binaryCatalan_eq : binaryCatalan = 1 + X * binaryCatalan ^ 2 := by
  simpa only [binaryCatalan, map_add, map_one, map_X, map_mul, map_pow, add_comm, mul_comm] using
    (congrArg (PowerSeries.map (Nat.castRingHom (ZMod 2))) catalanSeries_sq_mul_X_add_one).symm

private theorem binaryCatalan_constant : constantCoeff binaryCatalan = 1 := by
  simpa only [map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero] using
    congrArg (constantCoeff (R := ZMod 2)) binaryCatalan_eq

private theorem catalan_inverse : binaryCatalan * inverseCatalan = 1 := by
  dsimp [inverseCatalan]
  linear_combination binaryCatalan_eq

private theorem sq_eq_expand_two (F : PowerSeries (ZMod 2)) :
    F ^ 2 = expand 2 (by decide) F := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    apply RingHom.ext
    intro a
    exact ZMod.pow_card a
  change F ^ 2 = MvPowerSeries.expand 2 (by decide) F
  simpa only [hf, MvPowerSeries.map_id, RingHom.id_apply] using
    (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := F)).symm

private def powerIndex (j n : ℕ) : Prop := ∃ k : ℕ, j ≤ k ∧ n = 2 ^ k

private theorem powerIndex_succ (j n : ℕ) :
    powerIndex (j + 1) n ↔ 2 ∣ n ∧ powerIndex j (n / 2) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ']
    exact ⟨dvd_mul_right _ _, ⟨i, by omega, by omega⟩⟩
  · rintro ⟨⟨v, rfl⟩, i, hi, hv⟩
    exact ⟨i + 1, by omega, by rw [pow_succ']; omega⟩

/-- Over `ZMod 2`, the shifted Catalan series has coefficient one precisely at powers of two. -/
private theorem catalan_coeff_mod_two {F : PowerSeries (ZMod 2)} (hzero : constantCoeff F = 0)
    (hF : X + F ^ 2 = F) (n : ℕ) : coeff n F = if powerIndex 0 n then 1 else 0 := by
  have hcoeff (n : ℕ) : coeff n F = (if n = 1 then 1 else 0) +
      (if 2 ∣ n then coeff (n / 2) F else 0) := by
    conv_lhs => rw [← hF]
    rw [map_add, coeff_X, sq_eq_expand_two, coeff_expand]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hnot : ¬ powerIndex 0 0 := by
        rintro ⟨k, _, hk⟩
        exact (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)) hk.symm
      simp [coeff_zero_eq_constantCoeff_apply, hzero, hnot]
    by_cases h1 : n = 1
    · subst n
      have hpower : powerIndex 0 1 := ⟨0, le_rfl, by decide⟩
      rw [hcoeff]
      norm_num [hpower]
    have hstep : powerIndex 0 n ↔ 2 ∣ n ∧ powerIndex 0 (n / 2) := by
      rw [← powerIndex_succ]
      constructor
      · rintro ⟨k, _, hk⟩
        refine ⟨k, ?_, hk⟩
        by_contra! h
        have : k = 0 := by omega
        simp [this] at hk
        exact h1 hk
      · rintro ⟨k, _, hk⟩
        exact ⟨k, Nat.zero_le _, hk⟩
    rw [hcoeff, if_neg h1, zero_add, hstep]
    by_cases hd : 2 ∣ n
    · simpa only [hd, if_true, true_and] using ih (n / 2) (by omega)
    · simp [hd]

private theorem binaryCatalan_coeff (n : ℕ) :
    coeff n binaryCatalan = if powerIndex 0 (n + 1) then 1 else 0 := by
  let C := X * binaryCatalan
  have hc : constantCoeff C = 0 := by simp [C]
  have he : X + C ^ 2 = C := by
    calc
      _ = X * (1 + X * binaryCatalan ^ 2) := by dsimp [C]; ring
      _ = _ := by rw [← binaryCatalan_eq]
  simpa only [C, coeff_succ_X_mul] using catalan_coeff_mod_two hc he (n + 1)

private theorem coeff_sq (B : Series) (n : ℕ) :
    coeff n (B ^ 2) = if 2 ∣ n then coeff (n / 2) B else 0 := by
  rw [sq_eq_expand_two, coeff_expand]

private theorem coeff_even_mul_catalan (B : Series) (k : ℕ) :
    coeff (2 * k) (binaryCatalan * B ^ 2) = coeff k B := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (0, 2 * k) (by simp)]
  · simp [coeff_zero_eq_constantCoeff_apply, binaryCatalan_constant, coeff_sq]
  · rintro ⟨i, j⟩ hij hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hi : i ≠ 0 := by
      intro h
      exact hne (Prod.ext h (by omega))
    by_cases he : 2 ∣ i
    · have hnot : ¬ powerIndex 0 (i + 1) := by
        rintro ⟨u, _, hu⟩
        cases u with
        | zero => simp at hu; omega
        | succ u => rw [pow_succ'] at hu; omega
      simp [binaryCatalan_coeff, hnot]
    · have hj : ¬ 2 ∣ j := by omega
      simp [coeff_sq, hj]

/-- In characteristic two, repeatedly halving the index and exponent shows
that the coefficient at `k > 0` of `B^(2k)` vanishes. -/
private theorem coeff_twice_power (B : Series) (k : ℕ) (hk : 0 < k) : coeff k (B ^ (2 * k)) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [mul_comm 2 k, pow_mul, coeff_sq]
    split_ifs with hdiv
    · have h := ih (k / 2) (by omega) (by omega)
      rwa [show 2 * (k / 2) = k by omega] at h
    · rfl

private theorem catalan_power_coefficient (n : ℕ) (hn : 1 < n) :
    coeff (n - 1) (inverseCatalan ^ (n ^ 2 - 2)) = 0 := by
  have hpos : 2 ≤ n ^ 2 := by nlinarith
  by_cases hd : 2 ∣ n
  · have hd' : 2 ∣ n ^ 2 := dvd_pow hd (by decide)
    have hwidth : n ^ 2 - 2 = ((n ^ 2 - 2) / 2) * 2 := by omega
    rw [hwidth, pow_mul, coeff_sq, if_neg (show ¬ 2 ∣ n - 1 by omega)]
  · let k := n / 2
    have hn' : n = 2 * k + 1 := by dsimp [k]; omega
    have hshift : n - 1 = 2 * k := by omega
    have hsquare : n ^ 2 = (2 * k * (k + 1)) * 2 + 1 := by rw [hn']; ring
    have he : n ^ 2 - 1 = (2 * k * (k + 1)) * 2 := by omega
    have hstep : inverseCatalan ^ (n ^ 2 - 1) = inverseCatalan ^ (n ^ 2 - 2) * inverseCatalan := by
      rw [← pow_succ, show n ^ 2 - 2 + 1 = n ^ 2 - 1 by omega]
    have hfactor : binaryCatalan * inverseCatalan ^ (n ^ 2 - 1) = inverseCatalan ^ (n ^ 2 - 2) := by
      rw [hstep]
      calc
        _ = (binaryCatalan * inverseCatalan) * inverseCatalan ^ (n ^ 2 - 2) := by ring
        _ = _ := by rw [catalan_inverse, one_mul]
    rw [hshift, ← hfactor, he, pow_mul, coeff_even_mul_catalan]
    have hp : inverseCatalan ^ (2 * k * (k + 1)) = (inverseCatalan ^ (k + 1)) ^ (2 * k) := by
      rw [mul_comm (2 * k), pow_mul]
    rw [hp]
    exact coeff_twice_power _ _ (by omega)

private theorem inverseCatalan_recurrence (n : ℕ) (hn : 1 < n) :
    coeff n (inverseCatalan ^ (n ^ 2)) = coeff n (inverseCatalan ^ (n ^ 2 - 1)) := by
  have hpos : 2 ≤ n ^ 2 := by nlinarith
  have hp1 : inverseCatalan ^ (n ^ 2) = inverseCatalan ^ (n ^ 2 - 1) * inverseCatalan := by
    rw [← pow_succ, show n ^ 2 - 1 + 1 = n ^ 2 by omega]
  have hp2 : inverseCatalan ^ (n ^ 2 - 1) = inverseCatalan ^ (n ^ 2 - 2) * inverseCatalan := by
    rw [← pow_succ, show n ^ 2 - 2 + 1 = n ^ 2 - 1 by omega]
  have hvsub : inverseCatalan - 1 = -(X * binaryCatalan) := by dsimp [inverseCatalan]; ring
  have hdiff : inverseCatalan ^ (n ^ 2) - inverseCatalan ^ (n ^ 2 - 1) =
      -(X * inverseCatalan ^ (n ^ 2 - 2)) := by
    calc
      _ = inverseCatalan ^ (n ^ 2 - 1) * (inverseCatalan - 1) := by rw [hp1]; ring
      _ = -(X * (binaryCatalan * inverseCatalan) * inverseCatalan ^ (n ^ 2 - 2)) := by
        rw [hp2, hvsub]
        ring
      _ = _ := by rw [catalan_inverse, mul_one]
  have hshift := coeff_succ_X_mul (n - 1) (inverseCatalan ^ (n ^ 2 - 2))
  rw [show n - 1 + 1 = n by omega] at hshift
  rw [← sub_eq_zero, ← map_sub, hdiff, map_neg, hshift, catalan_power_coefficient n hn, neg_zero]

/-- The coefficient recursion for the inverse series determines each coefficient
once the constant and linear coefficients are fixed. -/
private theorem recurrence_unique (U V : Series) (hU0 : constantCoeff U = 1)
    (hV0 : constantCoeff V = 1) (h1 : coeff 1 U = coeff 1 V)
    (hU : ∀ n, 1 < n → coeff n (U ^ (n ^ 2)) = coeff n (U ^ (n ^ 2 - 1)))
    (hV : ∀ n, 1 < n → coeff n (V ^ (n ^ 2)) = coeff n (V ^ (n ^ 2 - 1))) : U = V := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff_apply, hU0, hV0]
    by_cases hn1 : n = 1
    · simpa only [hn1] using h1
    have hn : 1 < n := by omega
    let p := n ^ 2 - 1
    have hnext : p + 1 = n ^ 2 := by
      have hp : 0 < n ^ 2 := by positivity
      dsimp [p]
      omega
    have hzero (W : Series) (hW : coeff n (W ^ (n ^ 2)) = coeff n (W ^ p)) :
        coeff n (W ^ p * (W - 1)) = 0 := by
      rw [mul_sub, mul_one, ← pow_succ, hnext, map_sub, hW, sub_self]
    have hlower : (X : Series) ^ n ∣ U - V := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, sub_eq_zero]
      exact ih i hi
    have hpow : (X : Series) ^ n ∣ U ^ p - V ^ p := hlower.trans (sub_dvd_pow_sub_pow U V p)
    have hleft : (X : Series) ∣ U - 1 := X_dvd_iff.mpr (by simp [hU0])
    have hright : (X : Series) ∣ V ^ p - 1 := X_dvd_iff.mpr (by simp [hV0])
    have hdiv : (X : Series) ^ (n + 1) ∣ U ^ p * (U - 1) - V ^ p * (V - 1) - (U - V) := by
      rw [show U ^ p * (U - 1) - V ^ p * (V - 1) - (U - V) =
        (U ^ p - V ^ p) * (U - 1) + (U - V) * (V ^ p - 1) by ring, pow_succ]
      exact dvd_add (mul_dvd_mul hpow hleft) (mul_dvd_mul hlower hright)
    have hcoeff := X_pow_dvd_iff.mp hdiv n (Nat.lt_succ_self n)
    simpa only [map_sub, hzero U (hU n hn), hzero V (hV n hn), sub_self, zero_sub,
      neg_eq_zero, sub_eq_zero] using hcoeff

private theorem inverseCatalan_constant : constantCoeff inverseCatalan = 1 := by
  simp [inverseCatalan]

private theorem inverseCatalan_linear : coeff 1 inverseCatalan = -1 := by
  rw [inverseCatalan, map_sub, coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0),
    show coeff 1 (X * binaryCatalan) = coeff 0 binaryCatalan from coeff_succ_X_mul 0 _,
    coeff_zero_eq_constantCoeff_apply, binaryCatalan_constant, zero_sub]

theorem OMA.solution : type_of% @OMA.S_oeis_a397356.main := by
  intro A hA0 hA1 hrec n
  let r := PowerSeries.map (Int.castRingHom (ZMod 2))
  let U := r (Ring.inverse A)
  have hunit : IsUnit A := isUnit_iff_constantCoeff.mpr (by simp [hA0])
  have hInv : r A * U = 1 := by
    simpa only [U, map_mul, map_one] using congrArg r (Ring.mul_inverse_cancel A hunit)
  have ha0 : constantCoeff (r A) = 1 := by
    change ((constantCoeff A : ℤ) : ZMod 2) = 1
    simp [hA0]
  have ha1 : coeff 1 (r A) = 1 := by
    change ((coeff 1 A : ℤ) : ZMod 2) = 1
    simp [hA1]
  have hU0 : constantCoeff U = 1 := by
    simpa only [map_mul, ha0, one_mul, map_one] using congrArg (constantCoeff (R := ZMod 2)) hInv
  have hU1 : coeff 1 U = -1 := by
    have h := congrArg (coeff 1) hInv
    change coeff 1 (r A * U) = coeff 1 1 at h
    rw [coeff_one_mul, ha1, hU0, ha0, coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0),
      mul_one, mul_one] at h
    linear_combination h
  have hUrec (j : ℕ) (hj : 1 < j) : coeff j (U ^ (j ^ 2)) = coeff j (U ^ (j ^ 2 - 1)) := by
    simpa only [U, r, ← map_pow, coeff_map] using congrArg (Int.castRingHom (ZMod 2)) (hrec j hj)
  have hEq : U = inverseCatalan := recurrence_unique U inverseCatalan hU0 inverseCatalan_constant
    (hU1.trans inverseCatalan_linear.symm) hUrec inverseCatalan_recurrence
  have hAeq : r A = binaryCatalan := by
    calc
      r A = r A * (inverseCatalan * binaryCatalan) := by
        rw [mul_comm inverseCatalan binaryCatalan, catalan_inverse, mul_one]
      _ = (r A * inverseCatalan) * binaryCatalan := by rw [mul_assoc]
      _ = _ := by rw [← hEq, hInv, one_mul]
  have hparity : ((coeff n A : ℤ) : ZMod 2) = if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0 := by
    calc
      _ = coeff n (r A) := rfl
      _ = _ := by rw [hAeq, binaryCatalan_coeff]; simp [powerIndex]
  have hOdd : Odd (coeff n A) ↔ ((coeff n A : ℤ) : ZMod 2) = 1 := by
    simpa [Int.odd_iff] using (ZMod.intCast_eq_intCast_iff' (coeff n A) 1 2).symm
  rw [hOdd, hparity]
  by_cases h : ∃ k : ℕ, n + 1 = 2 ^ k <;> simp [h]
