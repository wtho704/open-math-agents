import OMAReductions.R_RiemannZetaValues_transcendental_three_R1
import Mathlib

namespace OMA.ZetaThree

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/RiemannZetaValues.irrational_three.lean#L3870-L3878 (via LTS Wiki)
theorem riemannZeta_three_eq_ofReal :
    riemannZeta 3 = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), Complex.ofReal_tsum]
  congr 1
  funext n
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h3, Complex.cpow_natCast]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/proofs/Transcendental.rlog_pi_transcendental.R1.H1.lean#L12-L33 (via LTS Wiki)
theorem transc (x : ℝ) (hq : ∀ q : ℚ, (q : ℝ) ≠ x)
    (hP : ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) :
    Transcendental ℚ x := by
  intro halg
  have hZ : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg
  obtain ⟨p, hp0, hpx⟩ := hZ
  by_cases hd : 2 ≤ p.natDegree
  · exact hP p hp0 hd hpx
  · have hle : p.natDegree ≤ 1 := by omega
    have hpe := Polynomial.eq_X_add_C_of_natDegree_le_one hle
    rw [hpe] at hpx hp0
    have h' : (p.coeff 1 : ℝ) * x + (p.coeff 0 : ℝ) = 0 := by simpa using hpx
    by_cases ha : p.coeff 1 = 0
    · rw [ha] at h' hp0
      have hb : p.coeff 0 = 0 := by simpa using h'
      apply hp0
      simp [hb]
    · apply hq (-(p.coeff 0 : ℚ) / (p.coeff 1 : ℚ))
      have hane : (p.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast ha
      push_cast
      field_simp
      linarith

end OMA.ZetaThree

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R1.H1 := by
  refine ⟨OMA.ZetaThree.riemannZeta_three_eq_ofReal.symm, ?_⟩
  intro x hx hP
  change Transcendental ℚ (algebraMap ℝ ℂ x)
  apply (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).mpr
  exact OMA.ZetaThree.transc x (fun q hq => hx ⟨q, hq⟩) hP
