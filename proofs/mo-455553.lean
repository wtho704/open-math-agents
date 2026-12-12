import OMAStatements.S_mo_455553

open OMA.S_mo_455553 MeasureTheory
open scoped ComplexConjugate

namespace ChernContraction

variable {n : ℕ}

private theorem contraction {R : Curv n} (h : Symmetry R) :
    numerator R = scalSq R - 2 * ricSq R + rmSq R := by
  have hr (i j : Fin n) : ric R j i = conj (ric R i j) := by
    unfold ric tr
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => h.2 i j k k
  have ht : conj (tr (ric R)) = tr (ric R) := by
    unfold tr
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hr i i).symm
  have hs : tr (ric R) * tr (ric R) = (scalSq R : ℂ) := by
    simpa only [scalSq, Complex.ofReal_pow, ht] using Complex.mul_conj' (tr (ric R))
  have hric : (∑ i, ∑ j, ric R i j * ric R j i) = (ricSq R : ℂ) := by
    simp only [ricSq, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hr i j, Complex.mul_conj']
  have hrm : (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * R j i l k) = (rmSq R : ℂ) := by
    simp only [rmSq, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h.2 i j k l, Complex.mul_conj']
  have hr' : (∑ i, ∑ j, tr (R i j) * tr (R j i)) = (ricSq R : ℂ) := hric
  unfold numerator wedgePair
  simp only [Finset.sum_sub_distrib, hs, hric, hr', hrm, Complex.sub_re, Complex.ofReal_re]
  ring

private theorem prod_sym (κ : Fin n → ℝ) : Symmetry (productR κ) := by
  constructor <;> intro i j k l <;> unfold productR <;> split_ifs <;>
    subst_vars <;> simp_all

private theorem prod_ric (κ : Fin n → ℝ) (i j : Fin n) :
    ric (productR κ) i j = if i = j then (κ i : ℂ) else 0 := by
  by_cases he : i = j <;> simp [ric, tr, productR, he]

private theorem prod_sq (κ : Fin n → ℝ) : rmSq (productR κ) = ∑ i, κ i ^ 2 := by
  unfold rmSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [productR, Complex.norm_real, Real.norm_eq_abs]
      · intro j _ hj
        simp [productR, Ne.symm hj]
      · simp
    · intro j _ hj
      simp [productR, Ne.symm hj]
    · simp
  · intro j _ hj
    simp [productR, Ne.symm hj]
  · simp

private theorem prod_num (κ : Fin n → ℝ) :
    numerator (productR κ) = (∑ i, κ i) ^ 2 - ∑ i, κ i ^ 2 := by
  have h₁ : scalSq (productR κ) = (∑ i, κ i) ^ 2 := by
    have ht : tr (ric (productR κ)) = ((∑ i, κ i : ℝ) : ℂ) := by
      simp [tr, prod_ric, Complex.ofReal_sum]
    rw [scalSq, ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h₂ : ricSq (productR κ) = ∑ i, κ i ^ 2 := by
    unfold ricSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [prod_ric, Complex.norm_real, Real.norm_eq_abs]
    · intro j _ hj
      simp [prod_ric, Ne.symm hj]
    · simp
  rw [contraction (prod_sym κ), h₁, h₂, prod_sq]
  ring

private theorem fam_num (m : ℕ) (t : ℝ) :
    numerator (family m t) = (t + m) ^ 2 - (t ^ 2 + m) := by
  rw [family, prod_num, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

private theorem fam_sq (m : ℕ) (t : ℝ) : rmSq (family m t) = t ^ 2 + m := by
  rw [family, prod_sq, Fin.sum_univ_succ]
  simp

private theorem equal_einstein (m : ℕ) : Einstein (family m 1) := by
  refine ⟨1, fun i j => ?_⟩
  rw [family, prod_ric]
  cases i using Fin.cases <;> simp

private theorem varying {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ≠ 1) :
    ¬ Einstein (family m t) := by
  rintro ⟨c, hc⟩
  have he := hc 0 0
  have hf := hc (Fin.succ (⟨0, hm⟩ : Fin m)) (Fin.succ (⟨0, hm⟩ : Fin m))
  simp [family, prod_ric] at he hf
  exact ht (he.trans hf.symm)

private theorem signs :
    let p := fun t : ℝ => (t + 79)^2 - (t^2 + 79) - 8 * Real.pi ^ 2 * (t^2 + 79)
    p 0 < 0 ∧ 0 < p 1 := by
  have hl : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    (sq_lt_sq₀ (by norm_num) Real.pi_pos.le).mpr Real.pi_gt_d2
  have hu : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
    (sq_lt_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d4
  dsimp
  constructor <;> linarith

end ChernContraction
open ChernContraction

theorem OMA.solution : type_of% @OMA.S_mo_455553.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ X _ μ R a hs hm hr hc
    have he : (fun x => numerator (R x)) =ᵐ[μ]
        (fun x => (scalSq (R x) - 2 * ricSq (R x)) + rmSq (R x)) := by
      filter_upwards [hs] with x hx using contraction hx
    have hi : Integrable (fun x => scalSq (R x) - 2 * ricSq (R x)) μ :=
      hc.sub (hr.const_mul _)
    rw [integral_congr_ae he, integral_add hi hm]
    constructor <;> intro h <;> linarith
  · let p := fun t : ℝ => (t + 79)^2 - (t^2 + 79) - 8 * Real.pi ^ 2 * (t^2 + 79)
    have hc : Continuous p := by unfold p; fun_prop
    have hs : 0 ∈ Set.Ioo (p 0) (p 1) := signs
    obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn hs
    refine ⟨t, ht.1, ht.2, varying (by decide) ht.2.ne, ?_⟩
    rw [fam_num, fam_sq]
    norm_num
    exact sub_eq_zero.mp hz
  · refine ⟨equal_einstein _, ?_⟩
    rw [fam_num, fam_sq]
    have hu := signs.2
    norm_num at hu ⊢
    linarith
  · exact ⟨varying (by decide) zero_ne_one, by rw [fam_num, fam_sq]; norm_num⟩
