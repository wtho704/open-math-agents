import OMAStatements.S_oeis_a244432
import Mathlib

/-!
The divisibility of the factorial-scaled Pell exponential coefficients recorded by Peter Bala.
https://oeis.org/A244432

The Pell recurrence yields a differential equation for the formal exponential.
Its integer coefficient recurrence gains one power of seven in every seven steps.
-/

namespace OMA.PellDivisibility

open PowerSeries
open OMA.S_oeis_a244432

private noncomputable def denom : ℚ⟦X⟧ := 1 - C 2 * X - X ^ 2

private noncomputable def egf : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst L

private lemma coeff_denom_mul (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (denom * F) = coeff n F - 2 * coeff n (X * F) - coeff n (X ^ 2 * F) := by
  simp only [denom, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]

private lemma L_constant : constantCoeff L = 0 := by
  simp [L]

private lemma L_hasSubst : HasSubst L :=
  HasSubst.of_constantCoeff_zero' L_constant

private lemma pell_derivative_coeff (n : ℕ) :
    coeff n (derivative ℚ L) = (pell (n + 1) : ℚ) := by
  rw [coeff_derivative, L, coeff_mk, if_neg (Nat.succ_ne_zero n)]
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  simpa only [Nat.cast_add, Nat.cast_one] using
    div_mul_cancel₀ (pell (n + 1) : ℚ) hne

private lemma pell_derivative : denom * derivative ℚ L = 1 := by
  ext n
  rcases n with _ | _ | n
  · rw [coeff_denom_mul, pell_derivative_coeff]
    simp [coeff_zero_eq_constantCoeff, pell]
  · rw [coeff_denom_mul, coeff_succ_X_mul, pell_derivative_coeff, pell_derivative_coeff]
    have hz : coeff 1 (X ^ 2 * derivative ℚ L) = 0 := by
      rw [pow_two, mul_assoc, coeff_succ_X_mul]
      simp [coeff_zero_eq_constantCoeff]
    rw [hz]
    norm_num [pell, coeff_one]
  · simp only [coeff_denom_mul, pow_two, mul_assoc, coeff_succ_X_mul, pell_derivative_coeff,
      coeff_one, Nat.succ_ne_zero, if_false]
    rw [show n + 1 + 1 + 1 = (n + 1) + 2 by omega, pell, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring

private lemma egf_derivative : denom * derivative ℚ egf = egf := by
  rw [egf, derivative_subst L_hasSubst, derivative_exp]
  calc
    _ = (denom * derivative ℚ L) * (PowerSeries.exp ℚ).subst L := by ac_rfl
    _ = _ := by rw [pell_derivative, one_mul]

private lemma a_zero : a 0 = 1 := by
  rw [a, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_subst' L_hasSubst]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro d hd
    rw [coeff_zero_eq_constantCoeff, map_pow, L_constant, zero_pow hd, smul_zero]

private lemma a_one : a 1 = 1 := by
  have h := congrArg (coeff 0) egf_derivative
  have hx : coeff 0 (X * derivative ℚ egf) = 0 := by simp [coeff_zero_eq_constantCoeff]
  have hxx : coeff 0 (X ^ 2 * derivative ℚ egf) = 0 := by simp [coeff_zero_eq_constantCoeff]
  rw [coeff_denom_mul, hx, hxx, mul_zero, sub_zero, sub_zero, coeff_derivative] at h
  simpa [a, egf, a_zero] using h.trans (by simpa [a, egf] using a_zero)

private lemma coeff_shift_derivative (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X ^ 2 * derivative ℚ F) = coeff n F * (n : ℚ) := by
  rw [pow_two, mul_assoc, coeff_succ_X_mul]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

private lemma a_recurrence (n : ℕ) :
    a (n + 2) = (2 * (n : ℚ) + 3) * a (n + 1) + ((n : ℚ) + 1) * n * a n := by
  have h := congrArg (coeff (n + 1)) egf_derivative
  rw [coeff_denom_mul, coeff_succ_X_mul, coeff_shift_derivative,
    coeff_derivative, coeff_derivative] at h
  have hdef (j : ℕ) : a j = (j.factorial : ℚ) * coeff j egf := rfl
  simp only [hdef, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  push_cast at h
  linear_combination (((n : ℚ) + 1) * (n.factorial : ℚ)) * h

private def u : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 * n + 3) * u (n + 1) + (n + 1) * n * u n

private lemma a_eq_u : ∀ n : ℕ, a n = (u n : ℚ)
  | 0 => by simpa [u] using a_zero
  | 1 => by simpa [u] using a_one
  | n + 2 => by
    rw [a_recurrence, a_eq_u (n + 1), a_eq_u n, u]
    push_cast
    ring

/-- The same recurrence starting at index t, with prescribed initial values. -/
private def block (t v w : ℕ) : ℕ → ℕ
  | 0 => v
  | 1 => w
  | j + 2 => (2 * (t + j) + 3) * block t v w (j + 1) +
      (t + j + 1) * (t + j) * block t v w j

private lemma block_modEq {t s : ℕ} (h : t ≡ s [MOD 7]) (v w : ℕ) :
    ∀ j, block t v w j ≡ block s v w j [MOD 7]
  | 0 => Nat.ModEq.refl _
  | 1 => Nat.ModEq.refl _
  | j + 2 => by
    have hj := h.add_right j
    simp only [block]
    exact (((hj.mul_left 2).add_right 3).mul (block_modEq h v w (j + 1))).add
      (((hj.add_right 1).mul hj).mul (block_modEq h v w j))

private lemma block_seven (k v w : ℕ) : 7 ∣ block (7 * k) v w 7 := by
  have ht : 7 * k ≡ 0 [MOD 7] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  apply Nat.modEq_zero_iff_dvd.mp
  refine (block_modEq ht v w 7).trans (Nat.modEq_zero_iff_dvd.mpr ?_)
  rw [show block 0 v w 7 = 7 * (40603 * w) by
    norm_num [block]
    ring]
  exact dvd_mul_right _ _

private lemma scaled_block (t s v w : ℕ)
    (hv : u t = s * v) (hw : u (t + 1) = s * w) :
    ∀ j, u (t + j) = s * block t v w j
  | 0 => by simpa [block] using hv
  | 1 => by simpa [block] using hw
  | j + 2 => by
    rw [show t + (j + 2) = (t + j) + 2 by omega, u,
      show t + j + 1 = t + (j + 1) by omega,
      scaled_block t s v w hv hw (j + 1), scaled_block t s v w hv hw j, block]
    ring

private lemma block_pair (k : ℕ) :
    7 ^ k ∣ u (7 * k) ∧ 7 ^ k ∣ u (7 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := ih
    have hscale := scaled_block (7 * k) (7 ^ k) v w hv hw
    have h7 : 7 ^ (k + 1) ∣ u (7 * k + 7) := by
      rw [hscale 7, pow_succ]
      exact Nat.mul_dvd_mul_left _ (block_seven k v w)
    have h8 : 7 ^ (k + 1) ∣ u (7 * k + 8) := by
      rw [show 7 * k + 8 = (7 * k + 6) + 2 by omega, u]
      apply dvd_add
      · simpa only [show 7 * k + 6 + 1 = 7 * k + 7 by omega] using
          dvd_mul_of_dvd_right h7 (2 * (7 * k + 6) + 3)
      · rw [hscale 6, pow_succ]
        refine ⟨(k + 1) * (7 * k + 6) * block (7 * k) v w 6, ?_⟩
        ring
    simpa only [show 7 * (k + 1) = 7 * k + 7 by omega,
      show 7 * k + 7 + 1 = 7 * k + 8 by omega] using And.intro h7 h8

private lemma u_divisible (k n : ℕ) (hn : 7 * k ≤ n) : 7 ^ k ∣ u n := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := block_pair k
  let j := n - 7 * k
  have hj : 7 * k + j = n := by dsimp [j]; omega
  exact hj ▸ ⟨block (7 * k) v w j, scaled_block (7 * k) (7 ^ k) v w hv hw j⟩

end OMA.PellDivisibility

open OMA.PellDivisibility in
theorem OMA.solution : type_of% @OMA.S_oeis_a244432.main := by
  intro k _ n hn
  obtain ⟨v, hv⟩ := u_divisible k n hn
  refine ⟨(v : ℤ), ?_⟩
  rw [a_eq_u, hv, Nat.cast_mul, Nat.cast_pow]
  norm_num
