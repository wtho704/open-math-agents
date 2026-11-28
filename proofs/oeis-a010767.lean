import OMAStatements.S_oeis_a010767
import Mathlib

-- Credit: @wtho704

/-!
The evaluation of Plouffe's series recorded by Peter Bala in OEIS A010767.
https://oeis.org/A010767

Reindexing the integer lattice proves Jacobi's quartic identity for the theta
constants. The modular transformation at i identifies the two equal constants.
An absolute coefficient bound justifies evaluating the formal quotient.
-/

namespace OMA.Plouffe010767

open scoped Topology BigOperators

private noncomputable def gaussian (t a : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)

private noncomputable def theta (t a : ℝ) : ℝ := ∑' n : ℤ, gaussian t a n

private noncomputable def sign (n : ℤ) : ℝ := (-1 : ℝ) ^ n

private noncomputable def signedGaussian (t : ℝ) (n : ℤ) : ℝ :=
  sign n * gaussian t 0 n

private noncomputable def thetaFour (t : ℝ) : ℝ := ∑' n : ℤ, signedGaussian t n

private lemma gaussian_summable {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Summable (gaussian t a) :=
  (HurwitzZeta.hasSum_int_evenKernel a ht).summable

private lemma signedGaussian_summable {t : ℝ} (ht : 0 < t) :
    Summable (signedGaussian t) := by
  apply Summable.of_norm
  simpa only [signedGaussian, norm_mul, sign, norm_zpow, norm_neg, norm_one,
    one_zpow, one_mul] using (gaussian_summable ht 0).norm

/-- Reindex the integer lattice according to the parity of the sum of the coordinates. -/
private def latticeEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl z => (z.1 + z.2, z.1 - z.2)
    | .inr z => (z.1 + z.2 + 1, z.1 - z.2)
  invFun z :=
    if (z.1 + z.2) % 2 = 0 then
      .inl ((z.1 + z.2) / 2, (z.1 - z.2) / 2)
    else
      .inr ((z.1 + z.2) / 2, (z.1 - z.2) / 2)
  left_inv z := by
    rcases z with ⟨a, b⟩ | ⟨a, b⟩
    · dsimp
      rw [if_pos (by omega)]
      congr 1
      apply Prod.ext <;> dsimp <;> omega
    · dsimp
      rw [if_neg (by omega)]
      congr 1
      apply Prod.ext <;> dsimp <;> omega
  right_inv z := by
    rcases z with ⟨a, b⟩
    dsimp
    split_ifs <;> apply Prod.ext <;> dsimp <;> omega

private lemma lattice_sum {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' n, f n) * (∑' n, g n) =
      (∑' z : ℤ × ℤ, f (z.1 + z.2) * g (z.1 - z.2)) +
      (∑' z : ℤ × ℤ, f (z.1 + z.2 + 1) * g (z.1 - z.2)) := by
  let H : ℤ × ℤ → ℝ := fun z => f z.1 * g z.2
  have hs : Summable H := summable_mul_of_summable_norm hf.norm hg.norm
  have he : Summable (H ∘ latticeEquiv) := latticeEquiv.summable_iff.mpr hs
  calc
    _ = ∑' z : ℤ × ℤ, H z := tsum_mul_tsum_of_summable_norm hf.norm hg.norm
    _ = ∑' z, (H ∘ latticeEquiv) z := (latticeEquiv.tsum_eq H).symm
    _ = _ := Summable.tsum_sum
      (he.comp_injective Sum.inl_injective) (he.comp_injective Sum.inr_injective)

private lemma gaussian_pair (t d : ℝ) (a b e : ℤ) :
    gaussian t d (a + b + e) * gaussian t d (a - b) =
      gaussian (2 * t) (d + (e : ℝ) / 2) a * gaussian (2 * t) ((e : ℝ) / 2) b := by
  simp only [gaussian, ← Real.exp_add]
  congr 1
  push_cast
  ring

private lemma theta_mul {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    theta t a * theta t b = ∑' z : ℤ × ℤ, gaussian t a z.1 * gaussian t b z.2 :=
  tsum_mul_tsum_of_summable_norm (gaussian_summable ht a).norm (gaussian_summable ht b).norm

private lemma theta_sq {t : ℝ} (ht : 0 < t) (d : ℝ) :
    theta t d ^ 2 = theta (2 * t) d * theta (2 * t) 0 +
      theta (2 * t) (d + 1 / 2) * theta (2 * t) (1 / 2) := by
  have ht' : 0 < 2 * t := by positivity
  have h0 (z : ℤ × ℤ) :
      gaussian t d (z.1 + z.2) * gaussian t d (z.1 - z.2) =
        gaussian (2 * t) d z.1 * gaussian (2 * t) 0 z.2 := by
    simpa using gaussian_pair t d z.1 z.2 0
  have h1 (z : ℤ × ℤ) :
      gaussian t d (z.1 + z.2 + 1) * gaussian t d (z.1 - z.2) =
        gaussian (2 * t) (d + 1 / 2) z.1 * gaussian (2 * t) (1 / 2) z.2 := by
    simpa using gaussian_pair t d z.1 z.2 1
  calc
    _ = (∑' z : ℤ × ℤ, gaussian t d (z.1 + z.2) * gaussian t d (z.1 - z.2)) +
        (∑' z : ℤ × ℤ, gaussian t d (z.1 + z.2 + 1) * gaussian t d (z.1 - z.2)) := by
      simpa only [theta, pow_two] using lattice_sum (gaussian_summable ht d) (gaussian_summable ht d)
    _ = _ := by simp_rw [h0, h1, ← theta_mul ht']

private lemma theta_add_one (t a : ℝ) : theta t (a + 1) = theta t a := by
  calc
    _ = ∑' z : ℤ, gaussian t a (z + 1) := by
      refine tsum_congr fun n => ?_
      simp only [gaussian, Int.cast_add, Int.cast_one]
      congr 1
      ring
    _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq _

private lemma theta_half_sq {t : ℝ} (ht : 0 < t) :
    theta t (1 / 2) ^ 2 = 2 * theta (2 * t) 0 * theta (2 * t) (1 / 2) := by
  have hone : theta (2 * t) 1 = theta (2 * t) 0 := by simpa using theta_add_one (2 * t) 0
  rw [theta_sq ht]
  norm_num [hone]
  ring

private lemma sign_pair (a b e : ℤ) : sign (a + b + e) * sign (a - b) = sign e := by
  unfold sign
  have he : Even (2 * a) := ⟨a, by ring⟩
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    show a + b + e + (a - b) = 2 * a + e by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), he.neg_one_zpow, one_mul]

private lemma signed_pair (t : ℝ) (a b e : ℤ) :
    signedGaussian t (a + b + e) * signedGaussian t (a - b) =
      sign e * (gaussian (2 * t) ((e : ℝ) / 2) a * gaussian (2 * t) ((e : ℝ) / 2) b) := by
  unfold signedGaussian
  calc
    _ = (sign (a + b + e) * sign (a - b)) *
        (gaussian t 0 (a + b + e) * gaussian t 0 (a - b)) := by ring
    _ = _ := by rw [sign_pair, gaussian_pair, zero_add]

private lemma thetaFour_sq {t : ℝ} (ht : 0 < t) :
    thetaFour t ^ 2 = theta (2 * t) 0 ^ 2 - theta (2 * t) (1 / 2) ^ 2 := by
  have ht' : 0 < 2 * t := by positivity
  have h0 (z : ℤ × ℤ) :
      signedGaussian t (z.1 + z.2) * signedGaussian t (z.1 - z.2) =
        gaussian (2 * t) 0 z.1 * gaussian (2 * t) 0 z.2 := by
    simpa [sign] using signed_pair t z.1 z.2 0
  have h1 (z : ℤ × ℤ) :
      signedGaussian t (z.1 + z.2 + 1) * signedGaussian t (z.1 - z.2) =
        -(gaussian (2 * t) (1 / 2) z.1 * gaussian (2 * t) (1 / 2) z.2) := by
    simpa [sign] using signed_pair t z.1 z.2 1
  calc
    _ = (∑' z : ℤ × ℤ, signedGaussian t (z.1 + z.2) * signedGaussian t (z.1 - z.2)) +
        (∑' z : ℤ × ℤ, signedGaussian t (z.1 + z.2 + 1) * signedGaussian t (z.1 - z.2)) := by
      simpa only [thetaFour, pow_two] using lattice_sum
        (signedGaussian_summable ht) (signedGaussian_summable ht)
    _ = _ := by simp_rw [h0, h1, tsum_neg, ← theta_mul ht', ← pow_two, sub_eq_add_neg]

/-- Jacobi's quartic identity for the three theta constants on the imaginary axis. -/
private lemma theta_quartic {t : ℝ} (ht : 0 < t) :
    theta t 0 ^ 4 = thetaFour t ^ 4 + theta t (1 / 2) ^ 4 := by
  have hzero : theta t 0 ^ 2 = theta (2 * t) 0 ^ 2 + theta (2 * t) (1 / 2) ^ 2 := by
    simpa only [zero_add, pow_two] using theta_sq ht 0
  calc
    _ = (theta t 0 ^ 2) ^ 2 := by ring
    _ = (theta (2 * t) 0 ^ 2 + theta (2 * t) (1 / 2) ^ 2) ^ 2 := by rw [hzero]
    _ = (theta (2 * t) 0 ^ 2 - theta (2 * t) (1 / 2) ^ 2) ^ 2 +
        (2 * theta (2 * t) 0 * theta (2 * t) (1 / 2)) ^ 2 := by ring
    _ = _ := by rw [← thetaFour_sq ht, ← theta_half_sq ht]; ring

private lemma theta_pos {t : ℝ} (ht : 0 < t) (a : ℝ) : 0 < theta t a := by
  have hs := (gaussian_summable ht a).sum_le_tsum ({0} : Finset ℤ)
    (fun n _ => (Real.exp_pos _).le)
  have h0 : 0 < gaussian t a 0 := Real.exp_pos _
  exact h0.trans_le (by simpa only [theta, gaussian, Finset.sum_singleton] using hs)

private lemma thetaFour_one : thetaFour 1 = theta 1 (1 / 2) := by
  have hc : HasSum (signedGaussian 1) (HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) 1) := by
    rw [← Complex.hasSum_ofReal]
    refine (HurwitzZeta.hasSum_int_cosKernel (1 / 2) (by norm_num : (0 : ℝ) < 1)).congr_fun ?_
    intro n
    symm
    rw [show (2 * Real.pi * Complex.I * ↑(1 / 2 : ℝ) * n : ℂ) =
      (n : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    simp [signedGaussian, sign, gaussian, Complex.ofReal_mul, Complex.ofReal_zpow]
  have he : HasSum (gaussian 1 (1 / 2))
      (HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) 1) :=
    HurwitzZeta.hasSum_int_evenKernel (1 / 2) (by norm_num)
  unfold thetaFour theta
  rw [hc.tsum_eq, he.tsum_eq]
  simpa using (HurwitzZeta.evenKernel_functional_equation ((1 / 2 : ℝ) : UnitAddCircle) 1).symm

private theorem theta_value :
    theta 1 0 / thetaFour 1 = (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have hpos : 0 < thetaFour 1 := thetaFour_one ▸ theta_pos (by norm_num : (0 : ℝ) < 1) (1 / 2)
  have hq := theta_quartic (show (0 : ℝ) < 1 by norm_num)
  rw [← thetaFour_one] at hq
  have hpow : (theta 1 0 / thetaFour 1) ^ 4 = 2 := by
    rw [div_pow, hq, ← two_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ hpos.ne')]
  have hroot : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (pow_left_inj₀ (div_nonneg (theta_pos (by norm_num) 0).le hpos.le)
    (Real.rpow_nonneg (by norm_num) _) (by decide)).mp (hpow.trans hroot.symm)

open OMA.S_oeis_a010767 PowerSeries Finset
open scoped Topology BigOperators

private noncomputable def nome : ℝ := Real.exp (-Real.pi)

private lemma nome_pos : 0 < nome := Real.exp_pos _

private lemma nome_lt_quarter : nome < (1 : ℝ) / 4 := by
  have he : (4 : ℝ) < Real.exp Real.pi :=
    (by linarith [Real.pi_gt_three] : (4 : ℝ) < Real.pi + 1).trans
      (Real.add_one_lt_exp Real.pi_pos.ne')
  rw [nome, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) he

private lemma nome_pow (n : ℕ) : nome ^ n = (Real.exp ((n : ℝ) * Real.pi))⁻¹ := by
  rw [nome, ← Real.exp_nat_mul, mul_neg, Real.exp_neg]

private noncomputable def signedCoeff (n : ℕ) : ℝ := (-1) ^ n * t3 n

private noncomputable def seriesThree : PowerSeries ℝ := PowerSeries.mk t3

private noncomputable def seriesFour : PowerSeries ℝ := PowerSeries.mk signedCoeff

private lemma seriesFour_const : PowerSeries.constantCoeff seriesFour = 1 := by
  simp [seriesFour, signedCoeff, t3]

private lemma coeffThree_bound (n : ℕ) : ‖PowerSeries.coeff n seriesThree‖ ≤ 2 := by
  simp only [seriesThree, PowerSeries.coeff_mk, t3]
  split_ifs <;> norm_num

private lemma coeffFour_bound (n : ℕ) : ‖PowerSeries.coeff n seriesFour‖ ≤ 2 := by
  simpa only [seriesFour, seriesThree, PowerSeries.coeff_mk, signedCoeff, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul] using coeffThree_bound n

private lemma partial_geom_bound (n : ℕ) :
    (∑ k ∈ range n, (4 : ℝ) ^ k) ≤ 4 ^ n / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith [pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) n]

private lemma sum_antidiagonal_bound (n : ℕ) :
    (∑ xy ∈ antidiagonal n, if xy.2 < n then (2 : ℝ) * 4 ^ xy.2 else 0) =
      2 * ∑ k ∈ range n, (4 : ℝ) ^ k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr := Finset.sum_range_reflect (fun k => if k < n then (2 : ℝ) * 4 ^ k else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  change (∑ i ∈ range (n + 1), if n - i < n then (2 : ℝ) * 4 ^ (n - i) else 0) = _
  rw [hr, sum_range_succ, if_neg (lt_irrefl n), add_zero, mul_sum]
  exact sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))

/-- The coefficients of the reciprocal grow slowly enough for evaluation at the nome. -/
private lemma invFour_bound (n : ℕ) :
    ‖PowerSeries.coeff n seriesFour⁻¹‖ ≤ (4 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv, seriesFour_const, inv_one]
    by_cases hn : n = 0
    · simp [hn]
    rw [if_neg hn, neg_one_mul, norm_neg]
    calc
      _ ≤ ∑ xy ∈ antidiagonal n,
            ‖if xy.2 < n then PowerSeries.coeff xy.1 seriesFour *
              PowerSeries.coeff xy.2 seriesFour⁻¹ else 0‖ := norm_sum_le _ _
      _ ≤ ∑ xy ∈ antidiagonal n, if xy.2 < n then (2 : ℝ) * 4 ^ xy.2 else 0 := by
        refine sum_le_sum fun xy _ => ?_
        by_cases hy : xy.2 < n
        · simp only [if_pos hy, norm_mul]
          exact mul_le_mul (coeffFour_bound _) (ih _ hy) (norm_nonneg _) (by norm_num)
        · simp [hy]
      _ = 2 * ∑ k ∈ range n, (4 : ℝ) ^ k := sum_antidiagonal_bound n
      _ ≤ _ := by linarith [partial_geom_bound n]

private noncomputable def evalTerm (F : PowerSeries ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n F * nome ^ n

private noncomputable def eval (F : PowerSeries ℝ) : ℝ := ∑' n : ℕ, evalTerm F n

private lemma summable_terms_of_coeff_bound (F : PowerSeries ℝ) (C : ℝ)
    (h : ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * 4 ^ n) :
    Summable (fun n => ‖evalTerm F n‖) := by
  have hg : Summable (fun n : ℕ => ((4 : ℝ) * nome) ^ n) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) nome_pos.le)]
      linarith [nome_lt_quarter])
  refine (hg.mul_left C).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [evalTerm, norm_mul, Real.norm_of_nonneg (pow_nonneg nome_pos.le _), mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg nome_pos.le _)

private lemma summable_three : Summable (fun n => ‖evalTerm seriesThree n‖) := by
  apply summable_terms_of_coeff_bound _ 2
  intro n
  exact (coeffThree_bound n).trans (by
    have h : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num)
    linarith)

private lemma summable_four : Summable (fun n => ‖evalTerm seriesFour n‖) := by
  apply summable_terms_of_coeff_bound _ 2
  intro n
  exact (coeffFour_bound n).trans (by
    have h : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num)
    linarith)

private lemma summable_inv_four : Summable (fun n => ‖evalTerm seriesFour⁻¹ n‖) :=
  summable_terms_of_coeff_bound _ 1 (fun n => by simpa only [one_mul] using invFour_bound n)

private lemma evalTerm_mul (F G : PowerSeries ℝ) (n : ℕ) :
    evalTerm (F * G) n = ∑ xy ∈ antidiagonal n, evalTerm F xy.1 * evalTerm G xy.2 := by
  simp only [evalTerm, PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun xy hxy => ?_
  rw [← mem_antidiagonal.mp hxy, pow_add]
  ring

private lemma eval_mul {F G : PowerSeries ℝ}
    (hf : Summable (fun n => ‖evalTerm F n‖)) (hg : Summable (fun n => ‖evalTerm G n‖)) :
    Summable (fun n => ‖evalTerm (F * G) n‖) ∧ eval (F * G) = eval F * eval G := by
  simp_rw [eval, evalTerm_mul]
  exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm⟩

private lemma eval_one : eval 1 = 1 := by
  unfold eval evalTerm
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [PowerSeries.coeff_one, hj]

private theorem hasSum_series_ratio :
    HasSum (fun n : ℕ => A007096 n / Real.exp ((n : ℝ) * Real.pi))
      (eval seriesThree / eval seriesFour) := by
  have hprod := (eval_mul summable_four summable_inv_four).2
  rw [PowerSeries.mul_inv_cancel _ (by rw [seriesFour_const]; exact one_ne_zero),
    eval_one] at hprod
  have hnz : eval seriesFour ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact one_ne_zero hprod
  obtain ⟨hs, hev⟩ := eval_mul summable_three summable_inv_four
  have hvalue : eval (seriesThree * seriesFour⁻¹) = eval seriesThree / eval seriesFour := by
    rw [hev]
    apply (eq_div_iff hnz).2
    calc
      _ = eval seriesThree * (eval seriesFour * eval seriesFour⁻¹) := by ring
      _ = _ := by rw [← hprod, mul_one]
  have hx : HasSum (evalTerm (seriesThree * seriesFour⁻¹)) (eval (seriesThree * seriesFour⁻¹)) :=
    hs.of_norm.hasSum
  rw [hvalue] at hx
  apply hx.congr_fun
  intro n
  simp only [evalTerm, nome_pow, A007096, seriesThree, seriesFour, div_eq_mul_inv]
  rfl

private lemma square_injective : Function.Injective (fun n : ℕ => n ^ 2) := by
  intro i j h
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0)).mp h

private lemma t3_square_succ (n : ℕ) : t3 ((n + 1) ^ 2) = 2 := by
  have hn : (n + 1) ^ 2 ≠ 0 := by positivity
  rw [t3, if_neg hn, Nat.sqrt_eq', if_pos (pow_two (n + 1)).symm]

/-- The coefficient (t_3(k)) counts the integers whose square is (k). -/
private lemma tsum_square_coeff (w : ℕ → ℝ)
    (hs : Summable (fun k => t3 k * w k))
    (hi : Summable (fun n : ℤ => w (n.natAbs ^ 2))) :
    (∑' k : ℕ, t3 k * w k) = ∑' n : ℤ, w (n.natAbs ^ 2) := by
  have hsupp : Function.support (fun k => t3 k * w k) ⊆ Set.range (fun n : ℕ => n ^ 2) := by
    intro k hk
    by_cases h0 : k = 0
    · exact ⟨0, by simp [h0]⟩
    by_cases hsq : Nat.sqrt k * Nat.sqrt k = k
    · exact ⟨Nat.sqrt k, by simpa only [pow_two] using hsq⟩
    · exfalso
      exact hk (by simp [t3, h0, hsq])
  have heven : Function.Even (fun n : ℤ => w (n.natAbs ^ 2)) := by intro n; simp
  have hn : Summable (fun k : ℕ => t3 (k ^ 2) * w (k ^ 2)) :=
    hs.comp_injective square_injective
  calc
    _ = ∑' n : ℕ, t3 (n ^ 2) * w (n ^ 2) := (square_injective.tsum_eq hsupp).symm
    _ = w 0 + ∑' n : ℕ, (2 : ℝ) * w ((n + 1) ^ 2) := by
      rw [hn.tsum_eq_zero_add]
      have h0 : t3 0 = 1 := by simp [t3]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), h0, one_mul, t3_square_succ]
    _ = w 0 + 2 * ∑' n : ℕ, w ((n + 1) ^ 2) := by rw [tsum_mul_left]
    _ = _ := by
      rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hi]
      have hp := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => w (n ^ 2))
      simp only [Int.natAbs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Int.natAbs_natCast,
        hp, two_nsmul, two_mul]

private lemma nome_square (n : ℤ) : nome ^ (n.natAbs ^ 2) = gaussian 1 0 n := by
  have hcast : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    have h : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_pow_two]
    simpa only [Int.cast_natCast, Int.cast_pow] using congrArg (fun k : ℤ => (k : ℝ)) h
  rw [nome, ← Real.exp_nat_mul, gaussian, hcast, add_zero, mul_one]
  congr 1
  ring

private lemma sign_square (n : ℤ) : (-1 : ℝ) ^ (n.natAbs ^ 2) = sign n := by
  rw [sign, neg_one_pow_eq_ite, neg_one_zpow_eq_ite]
  have h : Even (n.natAbs ^ 2) ↔ Even n := by
    rw [pow_two, Nat.even_mul, or_self, Int.natAbs_even]
  simp [h]

private lemma eval_three_eq : eval seriesThree = theta 1 0 := by
  have hterm (n : ℕ) : evalTerm seriesThree n = t3 n * nome ^ n := by
    simp only [evalTerm, seriesThree, PowerSeries.coeff_mk]
  have hs : Summable (fun n : ℕ => t3 n * nome ^ n) := summable_three.of_norm.congr hterm
  have hi : Summable (fun n : ℤ => nome ^ (n.natAbs ^ 2)) := by
    simpa only [nome_square] using gaussian_summable (show (0 : ℝ) < 1 by norm_num) 0
  unfold theta eval
  simp_rw [hterm]
  simpa only [nome_square] using tsum_square_coeff (fun k => nome ^ k) hs hi

private lemma eval_four_eq : eval seriesFour = thetaFour 1 := by
  let w : ℕ → ℝ := fun k => (-1) ^ k * nome ^ k
  have hw (n : ℕ) : evalTerm seriesFour n = t3 n * w n := by
    simp only [evalTerm, seriesFour, PowerSeries.coeff_mk, signedCoeff, w]
    ring
  have hi : Summable (fun n : ℤ => w (n.natAbs ^ 2)) := by
    apply (signedGaussian_summable (show (0 : ℝ) < 1 by norm_num)).congr
    intro n
    simp only [w, sign_square, nome_square, signedGaussian]
  have hs : Summable (fun n : ℕ => t3 n * w n) :=
    summable_four.of_norm.congr hw
  unfold eval thetaFour
  simp_rw [hw]
  simpa only [w, sign_square, nome_square, signedGaussian] using tsum_square_coeff w hs hi

private theorem main :
    HasSum (fun n : ℕ => A007096 n / Real.exp ((n : ℝ) * Real.pi)) ((2 : ℝ) ^ (1 / 4 : ℝ)) := by
  simpa only [eval_three_eq, eval_four_eq, theta_value] using hasSum_series_ratio

end OMA.Plouffe010767

theorem OMA.solution : type_of% @OMA.S_oeis_a010767.main := OMA.Plouffe010767.main
