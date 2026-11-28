import OMAStatements.S_oeis_a380680

open PowerSeries OMA.S_oeis_a380680

private theorem degree_one : coeff 1 (term 1) = 2 := by
  unfold term
  simp only [one_pow, pow_one]
  rw [mul_assoc]
  change coeff (0 + 1) (X * _) = _
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  norm_num [invOneSubTwoXpow, constantCoeff_mk]
  exact map_natCast (PowerSeries.constantCoeff (R := ℤ)) 2

private theorem first_coefficient : A380680 1 = 4 := by
  unfold A380680
  rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide]
  norm_num [degree_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380680.main) := by
  intro h
  have hsquare : IsSquare (1 : ℕ) := ⟨1, by decide⟩
  have hres := (h 1 (by decide)).1.mpr hsquare
  rw [first_coefficient] at hres
  norm_num at hres
