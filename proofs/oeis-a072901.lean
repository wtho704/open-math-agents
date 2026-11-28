import OMAStatements.S_oeis_a072901

open Polynomial IntermediateField OMA.S_oeis_a072901
open scoped NumberField nonZeroDivisors Matrix

private theorem aeval_sqrt (n : ℕ) :
    aeval (Real.sqrt (n : ℝ)) (X ^ 2 - C (n : ℚ)) = 0 := by
  simp [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem sqrt_integral (n : ℕ) : IsIntegral ℚ (Real.sqrt (n : ℝ)) :=
  ⟨X ^ 2 - C (n : ℚ), monic_X_pow_sub_C _ (by decide), aeval_sqrt n⟩

/-- Removing a nonzero square factor preserves the generated subfield. -/
private theorem sqrtField_mul_sq {d m : ℕ} (hd : 0 < d) :
    sqrtField (d * d * m) = sqrtField m := by
  have hroot : Real.sqrt ((d * d * m : ℕ) : ℝ) = (d : ℝ) * Real.sqrt (m : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ) * d),
      Real.sqrt_mul_self (by positivity : 0 ≤ (d : ℝ))]
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    rw [hroot]
    exact mul_mem (IntermediateField.natCast_mem _ _) (mem_adjoin_simple_self ℚ _)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    have hdiv : Real.sqrt (m : ℝ) = Real.sqrt ((d * d * m : ℕ) : ℝ) / (d : ℝ) := by
      rw [hroot]
      field_simp
    rw [hdiv]
    exact div_mem (mem_adjoin_simple_self ℚ _) (IntermediateField.natCast_mem _ _)

/-- The field discriminant divides the discriminant of the integral pair `1, √n`
when the generated subfield has degree two. The rational case has discriminant one. -/
private theorem discr_dvd_four_mul (n : ℕ) : NumberField.discr (sqrtField n) ∣ 4 * (n : ℤ) := by
  classical
  let x := Real.sqrt (n : ℝ)
  let K := sqrtField n
  have hx : IsIntegral ℚ x := sqrt_integral n
  have hpoly : (X ^ 2 - C (n : ℚ)).Monic := monic_X_pow_sub_C _ (by decide)
  have hdegree : (X ^ 2 - C (n : ℚ)).natDegree = 2 := natDegree_X_pow_sub_C
  have hmin : minpoly ℚ x ∣ X ^ 2 - C (n : ℚ) := minpoly.dvd ℚ x (aeval_sqrt n)
  have hdim : Module.finrank ℚ K = (minpoly ℚ x).natDegree :=
    IntermediateField.adjoin.finrank hx
  have hle : Module.finrank ℚ K ≤ 2 := by
    rw [hdim, ← hdegree]
    exact natDegree_le_of_dvd hmin hpoly.ne_zero
  change NumberField.discr K ∣ _
  by_cases hone : Module.finrank ℚ K = 1
  · have hbot : K = ⊥ := IntermediateField.finrank_eq_one_iff.mp hone
    let e : K ≃ₐ[ℚ] ℚ := (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv ℚ ℝ)
    rw [NumberField.discr_eq_discr_of_algEquiv K e, Rat.numberField_discr]
    exact one_dvd _
  · have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have htwo : Module.finrank ℚ K = 2 := by omega
    have hp : minpoly ℚ x = X ^ 2 - C (n : ℚ) :=
      (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx) hpoly hmin (by
        rw [hdegree, ← hdim, htwo])).symm
    let r : K := IntermediateField.AdjoinSimple.gen ℚ x
    have htrace : Algebra.trace ℚ K r = 0 := by
      calc
        Algebra.trace ℚ K r = -(minpoly ℚ x).nextCoeff := trace_adjoinSimpleGen hx
        _ = 0 := by
          rw [hp, Polynomial.nextCoeff, hdegree]
          simp
    have hrSq : r ^ 2 = algebraMap ℤ K (n : ℤ) := by
      apply Subtype.ext
      change x ^ 2 = (n : ℝ)
      exact Real.sq_sqrt (Nat.cast_nonneg n)
    have hrInt : IsIntegral ℤ r := by
      refine ⟨X ^ 2 - C (n : ℤ), monic_X_pow_sub_C _ (by decide), ?_⟩
      change aeval r (X ^ 2 - C (n : ℤ)) = 0
      simp [hrSq]
    let t : 𝓞 K := ⟨r, hrInt⟩
    have htTrace : Algebra.trace ℤ (𝓞 K) t = 0 := by
      have h := Algebra.trace_localization (Rₘ := ℚ) (Sₘ := K) ℤ (nonZeroDivisors ℤ) t
      change Algebra.trace ℚ K r = ((Algebra.trace ℤ (𝓞 K) t : ℤ) : ℚ) at h
      rw [htrace] at h
      exact_mod_cast h.symm
    have htSq : t * t = algebraMap ℤ (𝓞 K) (n : ℤ) := by
      apply NumberField.RingOfIntegers.coe_injective
      change r * r = algebraMap ℤ K (n : ℤ)
      simpa only [pow_two] using hrSq
    have hz : Module.finrank ℤ (𝓞 K) = 2 := (NumberField.RingOfIntegers.rank K).trans htwo
    have htOne : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
      simpa [hz] using Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) (1 : ℤ)
    have htNat : Algebra.trace ℤ (𝓞 K) (n : 𝓞 K) = 2 * (n : ℤ) := by
      simpa [hz, nsmul_eq_mul] using
        Algebra.trace_algebraMap (R := ℤ) (S := 𝓞 K) (n : ℤ)
    let b : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.finBasisOfFinrankEq ℤ _ hz
    let v : Fin 2 → 𝓞 K := ![1, t]
    have hv : Algebra.discr ℤ v = 4 * (n : ℤ) := by
      rw [Algebra.discr_def, Matrix.det_fin_two]
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, v, htSq, htTrace, htOne, htNat]
      ring
    refine ⟨(b.toMatrix v).det ^ 2, ?_⟩
    calc
      4 * (n : ℤ) = Algebra.discr ℤ v := hv.symm
      _ = Algebra.discr ℤ (b ᵥ* (b.toMatrix v).map (algebraMap ℤ (𝓞 K))) := by
        rw [b.toMatrix_map_vecMul]
      _ = (b.toMatrix v).det ^ 2 * NumberField.discr K := by
        rw [Algebra.discr_of_matrix_vecMul, NumberField.discr_eq_discr]
      _ = NumberField.discr K * (b.toMatrix v).det ^ 2 := mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a072901.main := by
  intro n hn _ hd
  rw [Nat.squarefree_iff_prime_squarefree]
  intro d hp hdiv
  obtain ⟨m, hm⟩ := hdiv
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
    omega
  have hlt : m < n := by
    rw [hm]
    exact lt_mul_of_one_lt_left hm0 (by nlinarith [hp.two_le])
  have hdvd := discr_dvd_four_mul m
  have heq : sqrtField n = sqrtField m := by
    rw [hm]
    exact sqrtField_mul_sq hp.pos
  have hdiscr : NumberField.discr (sqrtField n) = NumberField.discr (sqrtField m) :=
    NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.equivOfEq heq)
  rw [← hdiscr, hd] at hdvd
  have hle := Int.le_of_dvd (show 0 < 4 * (m : ℤ) by positivity) hdvd
  omega
