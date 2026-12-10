import OMAStatements.S_mo_514052
import Mathlib

-- Credit: @wtho704
-- The Gram factorization in #196111 motivates the circle lift.
-- Cancelling the transpose makes one row of the bilinear form determine the pairing.

open Matrix OMA.S_mo_514052

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr W k
  let A : Mat := fun a i => ![x i / r i, y i / r i,
    (x i ^ 2 + y i ^ 2 - r i ^ 2) / (2 * r i), (r i)⁻¹] a
  let J : Mat := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  have hw : W = Aᵀ * J * A := by
    ext i j
    have hi := (hr i).ne'
    have hj := (hr j).ne'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    simp [W, weight, A, J]
    field_simp
    ring
  have zeroPair (v : Fin 4 → ℝ) (c : ℝ) (hd : W.det ≠ 0)
      (hv : W *ᵥ v = c • k) : k ⬝ᵥ v = 0 := by
    have hu : IsUnit Aᵀ.det := by
      rw [isUnit_iff_ne_zero]
      intro he
      exact hd (by simp [hw, det_mul, he])
    have hc : Aᵀ *ᵥ ![0, 0, 0, c] = c • k := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change (r i)⁻¹ * c = c * (r i)⁻¹
      exact mul_comm _ _
    have he : Aᵀ *ᵥ (J *ᵥ (A *ᵥ v)) = Aᵀ *ᵥ ![0, 0, 0, c] := by
      rw [hc, mulVec_mulVec, mulVec_mulVec, ← hw, hv]
    have hh := congrArg (fun z => (Aᵀ)⁻¹ *ᵥ z) he
    have cancel (z : Fin 4 → ℝ) : (Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ z) = z := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    simp only [cancel] at hh
    have h := congrFun hh (2 : Fin 4)
    simp [J, Matrix.mulVec, dotProduct, A, k, curvature, Fin.sum_univ_four] at h ⊢
    linear_combination -h
  rw [show degree W - laplacian W = W by simp [laplacian]]
  refine ⟨fun hd => zeroPair _ 1 hd ?_, fun ht => ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec, one_smul]
  let M := completeLaplacian - (2 : ℝ) • (1 : Mat)
  have he : W = M := by
    ext i j
    have hi := (hr i).ne'
    have hj := (hr j).ne'
    by_cases hij : i = j
    · subst j
      simp [W, M, weight, completeLaplacian]
      field_simp
      ring
    · simp [W, M, weight, completeLaplacian, hij, ht i j hij]
      field_simp
      ring
  have hM : M * M = (4 : ℝ) • (1 : Mat) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> norm_num [M, completeLaplacian, Matrix.one_apply]
  have hd : W.det ≠ 0 := by
    intro hz
    have h := congrArg det hM
    rw [det_mul, ← he, hz, zero_mul] at h
    norm_num [det_smul] at h
  exact zeroPair _ 4 hd (by rw [he, mulVec_mulVec, hM, smul_mulVec, one_mulVec])
