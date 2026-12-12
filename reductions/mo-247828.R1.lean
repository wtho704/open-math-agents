import OMAStatements.S_mo_247828

-- Reduction mo-247828.R1 of Difficult Gaussian-sum inequality for large random Bernoulli-Toeplitz matrices
-- Credit: @wtho704
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_247828_R1

open OMA.S_mo_247828

-- Finite Fourier estimate for sparse signs, with zero mass 3/4.
-- The frequencies can be taken to be a full grid on a subset of rows.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (cyclic : Bool) (m n : ℕ), N ≤ n → m < n →
    (n : ℝ) ≤ 1000 * m * Real.log n →
    ∃ A : Finset (Fin (diagonalCount cyclic m n) → Bool),
      (Fintype.card (Fin (diagonalCount cyclic m n) → Bool) : ℝ) / 2 ≤ A.card ∧
      ∀ s ∈ A, let M := signMatrix cyclic m n s
               ∃ d : ℕ, 0 < d ∧ ∃ v : Fin d → Fin m → ℝ,
               let F := fun u => Matrix.vecMul (v u) M
               (∑ u, ∑ l, ∏ j, (3 + Real.cos (F u j - F l j))/4) ≤
                 (d : ℝ)^2 * Real.exp (-c * n)

-- A deterministic packing estimate for the opposite range.
def H2 : Prop :=
  ∃ N : ℕ, ∀ (m n : ℕ), N ≤ n → m < n → 1000 * (m : ℝ) * Real.log n < n →
    ∀ M : Matrix (Fin m) (Fin n) ℝ, (∀ i j, |M i j| ≤ 1) →
    ∃ S : Finset (Fin n → ℤ), ∀ R : Orthogonal n, ∃ T : Finset (Fin n → ℤ),
      T ⊆ S ∧ Real.exp ((n : ℝ) / 25) ≤ T.card ∧
      ∀ k ∈ T, squaredNorm k +
        (∑ i, (M.mulVec (R.val.mulVec fun j => (k j : ℝ)) i)^2) ≤ 3 * (n : ℝ) / 100

-- Scalar Gaussian normalization.
lemma gauss_geo (n : ℕ) : Real.exp (-((n : ℝ)^2)) ≤ (2/5 : ℝ)^n := by
  have h : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h n)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hh : (n : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  linarith

lemma theta_series : Summable fun j : ℤ => Real.exp (-((j : ℝ)^2)) := by
  have h1 : Summable fun n : ℕ => Real.exp (-((n : ℝ)^2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) gauss_geo
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using h1

lemma theta_pos : 0 < thetaConstant := by
  unfold thetaConstant
  exact theta_series.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

lemma theta_le : thetaConstant ≤ 5/2 := by
  unfold thetaConstant
  rw [← tsum_nat_add_neg_add_one theta_series]
  have hg : Summable fun n : ℕ => (2/5 : ℝ)^n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine le_trans (theta_series.nat_add_neg_add_one.tsum_le_tsum
    (g := fun n : ℕ => (1 + 2/5 : ℝ) * (2/5)^n) ?_ (hg.mul_left _)) ?_
  · intro n
    push_cast
    rw [neg_sq]
    have hh := gauss_geo (n+1)
    push_cast at hh
    rw [pow_succ (2/5 : ℝ) n] at hh
    linarith [gauss_geo n]
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

lemma theta_part (S : Finset ℤ) :
    ∑ j ∈ S, Real.exp (-((j : ℝ)^2)) ≤ thetaConstant :=
  theta_series.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

-- Every finite set of lattice points fits into a finite product box.
lemma big_box {n : ℕ} (A : Finset (Fin n → ℤ)) :
    ∃ S : Finset ℤ, ({0,1,-1} : Finset ℤ) ⊆ S ∧
      A ⊆ Fintype.piFinset (fun _ : Fin n => S) := by
  refine ⟨{0,1,-1} ∪ A.biUnion (fun x => Finset.univ.image x), Finset.subset_union_left, ?_⟩
  intro x hx
  exact Fintype.mem_piFinset.mpr fun i => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

lemma factor_exp {n : ℕ} (k : Fin n → ℤ) :
    Real.exp (-squaredNorm k) = ∏ i, Real.exp (-((k i : ℝ)^2)) := by
  unfold squaredNorm
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

lemma gaussian_finite {n : ℕ} (A : Finset (Fin n → ℤ)) :
    ∑ k ∈ A, Real.exp (-squaredNorm k) ≤ thetaConstant ^ n := by
  obtain ⟨S,_,hS⟩ := big_box A
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  simp_rw [factor_exp]
  rw [← Finset.prod_univ_sum (fun _ : Fin n => S) (fun _ j => Real.exp (-((j : ℝ)^2))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (theta_part S) _

lemma gaussian_series (n : ℕ) :
    Summable fun k : Fin n → ℤ => Real.exp (-squaredNorm k) :=
  summable_of_sum_le (fun _ => (Real.exp_pos _).le) gaussian_finite

-- Separate the three central coefficients and bound the rest by absolute values.
lemma first_freq (x : ℝ) :
    ‖∑ j ∈ ({0,1,-1} : Finset ℤ), (Real.exp (-((j : ℝ)^2)) : ℂ) *
      Complex.exp (↑(x * (j : ℝ)) * Complex.I)‖ =
      1 + 2 * Real.exp (-1) * Real.cos x := by
  have h : (∑ j ∈ ({0,1,-1} : Finset ℤ), (Real.exp (-((j : ℝ)^2)) : ℂ) *
      Complex.exp (↑(x * (j : ℝ)) * Complex.I)) =
        ((1 + 2 * Real.exp (-1) * Real.cos x : ℝ) : ℂ) := by
    norm_num [Complex.ofReal_cos, Complex.cos]
    ring
  rw [h, Complex.norm_of_nonneg]
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  nlinarith [Real.neg_one_le_cos x, Real.exp_pos (-1)]

lemma scalar_freq (S : Finset ℤ) (h : ({0,1,-1} : Finset ℤ) ⊆ S) (x : ℝ) :
    ‖∑ j ∈ S, (Real.exp (-((j : ℝ)^2)) : ℂ) * Complex.exp (↑(x * (j : ℝ)) * Complex.I)‖ ≤
      thetaConstant * ((3 + Real.cos x) / 4) := by
  let F := fun j : ℤ => (Real.exp (-((j : ℝ)^2)) : ℂ) *
    Complex.exp (↑(x * (j : ℝ)) * Complex.I)
  let T := ({0,1,-1} : Finset ℤ)
  have tail : ‖∑ j ∈ S \ T, F j‖ ≤
      thetaConstant - (1 + 2 * Real.exp (-1)) := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [F, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    rw [Finset.sum_sdiff_eq_sub h]
    apply sub_le_sub (theta_part S)
    norm_num
    linarith
  have he : thetaConstant / 4 ≤ 2 * Real.exp (-1) := by
    have hlow : 1/3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
    linarith [theta_le]
  change ‖∑ j ∈ S, F j‖ ≤ _
  rw [← Finset.sum_sdiff h]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add tail (le_of_eq (first_freq x)))
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (Real.cos_le_one x))]

-- Multiply the estimates coordinate by coordinate.
set_option maxHeartbeats 1000000 in
lemma vector_freq {n : ℕ} (S : Finset ℤ) (h : ({0,1,-1} : Finset ℤ) ⊆ S)
    (x : Fin n → ℝ) (t : ℝ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin n => S),
      Real.exp (-squaredNorm k) * Real.cos ((∑ j, x j * (k j : ℝ)) - t)) ≤
      thetaConstant^n * ∏ j, (3 + Real.cos (x j))/4 := by
  let U := Fintype.piFinset (fun _ : Fin n => S)
  let z := fun j : Fin n => fun a : ℤ => (Real.exp (-((a : ℝ)^2)) : ℂ) *
    Complex.exp (↑(x j * (a : ℝ)) * Complex.I)
  let W := fun k : Fin n → ℤ => (Real.exp (-squaredNorm k) : ℂ) *
      Complex.exp (↑((∑ j, x j * (k j : ℝ)) - t) * Complex.I)
  have hh : ∑ k ∈ U, W k =
      (∏ j, ∑ a ∈ S, z j a) * Complex.exp (↑(-t) * Complex.I) := by
    rw [Finset.prod_univ_sum (fun _ : Fin n => S) z, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold W z
    rw [sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add,
      ← mul_assoc, factor_exp, Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum, Finset.prod_mul_distrib]
  have hr : (∑ k ∈ U, W k).re = ∑ k ∈ U,
      Real.exp (-squaredNorm k) * Real.cos ((∑ j, x j * (k j : ℝ)) - t) := by
    simp only [Complex.re_sum, W, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [← hr]
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [hh, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
  have hprod := Finset.prod_le_prod (s := Finset.univ) (f := fun j => ‖∑ a ∈ S, z j a‖)
    (fun _ _ => norm_nonneg _) (fun j _ => scalar_freq S h (x j))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact hprod

lemma cos_square {ι : Type} [Fintype ι] (f : ι → ℝ) :
    0 ≤ ∑ u, ∑ l, Real.cos (f u - f l) := by
  simp_rw [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

-- The cosine kernel is nonnegative after summing over frequency pairs.
-- It majorizes the indicator of any specified output.
set_option maxHeartbeats 1200000 in
lemma fiber_bound {n : ℕ} {G : Type} [Fintype G] [Nonempty G]
    (F : G → Fin n → ℝ) (D : ℝ) (hD : (∑ u, ∑ l, ∏ j, (3 + Real.cos (F u j - F l j))/4) ≤
      (Fintype.card G : ℝ)^2 * D)
    (A : Finset (Fin n → ℤ)) (b : G → ℝ)
    (hb : ∀ k ∈ A, ∀ u, ∑ j, F u j * (k j : ℝ) = b u) :
    ∑ k ∈ A, Real.exp (-squaredNorm k) ≤ thetaConstant^n * D := by
  obtain ⟨S,hs,hA⟩ := big_box A
  let U := Fintype.piFinset (fun _ : Fin n => S)
  let phase := fun (k : Fin n → ℤ) (u : G) => (∑ j, F u j * (k j : ℝ)) - b u
  let N := (Fintype.card G : ℝ)
  have hp : 0 < N := by unfold N; positivity
  have hfreq (u l : G) :
      ∑ k ∈ U, Real.exp (-squaredNorm k) * Real.cos (phase k u - phase k l) ≤
        thetaConstant^n * ∏ j, (3 + Real.cos (F u j - F l j))/4 := by
    refine le_trans (le_of_eq ?_) (vector_freq S hs (fun j => F u j - F l j) (b u - b l))
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    unfold phase
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ = ∑ k ∈ A, ∑ u, ∑ l, Real.exp (-squaredNorm k) * Real.cos (phase k u - phase k l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp [phase, hb k hk, N]
      ring
    _ ≤ ∑ k ∈ U, ∑ u, ∑ l, Real.exp (-squaredNorm k) * Real.cos (phase k u - phase k l) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hA
      intro k _ _
      simp_rw [← Finset.mul_sum]
      exact mul_nonneg (Real.exp_pos _).le (cos_square (phase k))
    _ ≤ ∑ u, ∑ l, thetaConstant^n * ∏ j, (3 + Real.cos (F u j - F l j))/4 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun l _ => hfreq u l
    _ ≤ _ := by
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm (N^2)]
      exact mul_le_mul_of_nonneg_left hD (pow_nonneg theta_pos.le _)

-- Group by integral outputs. The penalty summed over outputs costs at most a₀^m.
lemma sign_integral {m n : ℕ} {cyclic : Bool}
    (s : Fin (diagonalCount cyclic m n) → Bool) :
    ∃ z : (Fin n → ℤ) → Fin m → ℤ, ∀ k,
      (signMatrix cyclic m n s).mulVec (fun j => (k j : ℝ)) = fun i => (z k i : ℝ) := by
  let M := signMatrix cyclic m n s
  refine ⟨fun k i => ∑ j, if M i j = 1 then k j else -(k j), ?_⟩
  intro k
  funext i
  rw [Int.cast_sum]
  change (∑ j, M i j * (k j : ℝ)) = _
  apply Finset.sum_congr rfl
  intro j _
  have he : M i j = 1 ∨ M i j = -1 := by
    have hd : (if cyclic then (n+j.val-i.val)%n else m-1+j.val-i.val) <
        diagonalCount cyclic m n := by
      cases cyclic
      · simp [diagonalCount]
        omega
      · simp only [diagonalCount, if_true]
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
    simp only [M, signMatrix, dif_pos hd]
    exact (fun b : Bool => show (if b then (1:ℝ) else -1) = 1 ∨
      (if b then (1:ℝ) else -1) = -1 by cases b <;> simp) _
  change M i j * (k j : ℝ) = ↑(if M i j = 1 then k j else -k j)
  rcases he with he|he <;> norm_num [he]

lemma trunc_ub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ) :
    truncated 1 τ M ≤ thetaConstant^n := by
  classical
  unfold truncated
  apply Real.tsum_le_of_sum_le
  · intro k
    simp only [Pi.zero_apply, weight]
    split <;> positivity
  intro A
  refine le_trans (Finset.sum_le_sum ?_) (gaussian_finite A)
  intro k _
  split
  · unfold weight squaredNorm
    rw [Real.exp_le_exp, one_mul]
    exact neg_le_neg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (Real.exp_pos _).le

set_option maxHeartbeats 1400000 in
lemma gauss_transfer {m n : ℕ} {G : Type} [Fintype G] [Nonempty G]
    (M : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (hz : ∃ z : (Fin n → ℤ) → Fin m → ℤ, ∀ k,
      M.mulVec (fun j => (k j : ℝ)) = fun i => (z k i : ℝ))
    (v : G → Fin m → ℝ) (D : ℝ) (hp : 0 ≤ D)
    (hD : let F := fun u => Matrix.vecMul (v u) M
          (∑ u, ∑ l, ∏ j, (3 + Real.cos (F u j - F l j))/4) ≤
      (Fintype.card G : ℝ)^2 * D) :
    truncated 1 τ M ≤ thetaConstant^m * (thetaConstant^n * D) := by
  classical
  obtain ⟨z,hz⟩ := hz
  let F := fun u => Matrix.vecMul (v u) M
  have hpre (k : Fin n → ℤ) :
      weight 1 M (fun j => (k j : ℝ)) =
        Real.exp (-squaredNorm (z k)) * Real.exp (-squaredNorm k) := by
    unfold weight squaredNorm
    rw [hz, one_mul, ← Real.exp_add]
    congr 1
    ring
  unfold truncated
  apply Real.tsum_le_of_sum_le
  · intro k
    simp_rw [hpre]
    split <;> positivity
  intro A
  calc
    _ ≤ ∑ k ∈ A, Real.exp (-squaredNorm (z k)) * Real.exp (-squaredNorm k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hpre]
      split <;> first | exact le_rfl | positivity
    _ = ∑ y ∈ A.image z, Real.exp (-squaredNorm y) *
        ∑ k ∈ A with z k = y, Real.exp (-squaredNorm k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := z) (t := A.image z)
        (fun _ hk => Finset.mem_image_of_mem _ hk)]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    _ ≤ ∑ y ∈ A.image z, Real.exp (-squaredNorm y) * (thetaConstant^n * D) := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply fiber_bound F D hD _ (fun u => dotProduct (v u) (fun i => (y i : ℝ)))
      intro k hk u
      have hy := (Finset.mem_filter.mp hk).2
      change dotProduct (Matrix.vecMul (v u) M) (fun j => (k j : ℝ)) = _
      rw [← Matrix.dotProduct_mulVec, hz, hy]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (gaussian_finite _) (mul_nonneg (pow_nonneg theta_pos.le _) hp)

-- A common finite set suffices to lower-bound the orthogonal average.
-- In particular this part works for every Borel probability.
open MeasureTheory Matrix

lemma rot_norm {n : ℕ} (R : Orthogonal n) (x : Fin n → ℝ) :
    ∑ j, (R.val.mulVec x j)^2 = ∑ j, (x j)^2 := by
  simp_rw [sq]
  change (R.val *ᵥ x) ⬝ᵥ (R.val *ᵥ x) = x ⬝ᵥ x
  rw [dotProduct_mulVec, vecMul_mulVec, (mem_orthogonalGroup_iff' _ _).mp R.property,
      vecMul_one]

lemma rot_bound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin n → ℤ) (R : Orthogonal n) :
    weight 1 M (R.val.mulVec fun j => (k j : ℝ)) ≤ Real.exp (-squaredNorm k) := by
  unfold weight squaredNorm
  rw [Real.exp_le_exp, rot_norm, one_mul]
  exact neg_le_neg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma rot_cont {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n → ℤ) :
    Continuous fun R : Orthogonal n => weight 1 M (R.val.mulVec fun j => (k j : ℝ)) := by
  let x := fun j => (k j : ℝ)
  have hx : Continuous fun R : Orthogonal n => R.val.mulVec x :=
    continuous_subtype_val.matrix_mulVec continuous_const
  have hy : Continuous fun R : Orthogonal n => M.mulVec (R.val.mulVec x) :=
    continuous_const.matrix_mulVec hx
  unfold weight
  apply Continuous.rexp
  apply Continuous.neg
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx).pow _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hy).pow _)

set_option maxHeartbeats 1000000 in
lemma average_from_finite {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (μ : @Measure (Orthogonal n) (borel _)) (hμ : IsHaarProbability μ)
    (S : Finset (Fin n → ℤ)) (a : ℝ)
    (h : ∀ R : Orthogonal n, a ≤ ∑ k ∈ S, weight 1 M (R.val.mulVec fun j => (k j : ℝ))) :
    a ≤ averaged μ 1 M := by
  let : MeasurableSpace (Orthogonal n) := borel _
  have : BorelSpace (Orthogonal n) := ⟨rfl⟩
  have : IsProbabilityMeasure μ := ⟨hμ.1⟩
  let f := fun (k : Fin n → ℤ) (R : Orthogonal n) =>
    weight 1 M (R.val.mulVec fun j => (k j : ℝ))
  have hpos (k) : 0 ≤ ∫ R, f k R ∂μ :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hi (k) : Integrable (f k) μ := by
    refine (integrable_const (Real.exp (-squaredNorm k))).mono'
      (rot_cont M k).aestronglyMeasurable (Filter.Eventually.of_forall fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f k R from (Real.exp_pos _).le)]
    exact rot_bound M k R
  have hsum : Summable fun k => ∫ R, f k R ∂μ := by
    apply Summable.of_nonneg_of_le hpos _ (gaussian_series n)
    intro k
    have hh := integral_mono (hi k) (integrable_const (Real.exp (-squaredNorm k)))
      (fun R => rot_bound M k R)
    simpa using hh
  calc
    a = ∫ _ : Orthogonal n, a ∂μ := by simp
    _ ≤ ∫ R, ∑ k ∈ S, f k R ∂μ := by
      exact integral_mono (integrable_const _) (integrable_finsetSum S fun k _ => hi k) h
    _ = ∑ k ∈ S, ∫ R, f k R ∂μ := integral_finsetSum _ fun k _ => hi k
    _ ≤ _ := hsum.sum_le_tsum S fun k _ => hpos k

-- Apply the packing bound and record the constants.
lemma sign_abs {cyclic : Bool} {m n : ℕ} (s : Fin (diagonalCount cyclic m n) → Bool)
    (i : Fin m) (j : Fin n) : |signMatrix cyclic m n s i j| ≤ 1 := by
  have h (k : ℕ) :
      |(if h : k < diagonalCount cyclic m n then
        if s ⟨k,h⟩ then (1:ℝ) else -1 else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  exact h _

lemma average_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (μ : @Measure (Orthogonal n) (borel _)) (hμ : IsHaarProbability μ) :
    1 ≤ averaged μ 1 M := by
  apply average_from_finite M μ hμ {0}
  intro R
  simp [weight, Matrix.mulVec, dotProduct]

lemma average_big {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (μ : @Measure (Orthogonal n) (borel _)) (hμ : IsHaarProbability μ)
    (hp : ∃ S : Finset (Fin n → ℤ), ∀ R : Orthogonal n, ∃ T : Finset (Fin n → ℤ),
      T ⊆ S ∧ Real.exp ((n : ℝ) / 25) ≤ T.card ∧
      ∀ k ∈ T, squaredNorm k +
        (∑ i, (M.mulVec (R.val.mulVec fun j => (k j : ℝ)) i)^2) ≤ 3 * (n : ℝ) / 100) :
    Real.exp ((n : ℝ)/100) ≤ averaged μ 1 M := by
  obtain ⟨S,hS⟩ := hp
  apply average_from_finite M μ hμ S
  intro R
  obtain ⟨T,hT,hcard,hlen⟩ := hS R
  calc
    Real.exp ((n : ℝ)/100) =
        Real.exp ((n : ℝ)/25) * Real.exp (-(3 * (n : ℝ)/100)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ T.card * Real.exp (-(3 * (n : ℝ)/100)) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = ∑ _k ∈ T, Real.exp (-(3 * (n : ℝ)/100)) := by simp
    _ ≤ ∑ k ∈ T, weight 1 M (R.val.mulVec fun j => (k j : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      unfold weight
      rw [rot_norm, one_mul, Real.exp_le_exp]
      exact neg_le_neg (hlen k hk)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => (Real.exp_pos _).le

lemma theta_one : 1 ≤ thetaConstant := by
  simpa using theta_part {0}

lemma fit_constants {m n : ℕ} (c : ℝ) (hc : c ≤ 1/100)
    {U L : ℝ} (hu : U ≤ thetaConstant ^ n)
    (hl : Real.exp ((n : ℝ) / 100) ≤ L) :
    U ≤ thetaConstant^m * (thetaConstant * Real.exp (-c)) ^ n * L := by
  rw [mul_pow, ← Real.exp_nat_mul]
  have ht : 1 ≤ Real.exp ((n:ℝ)*(-c)) * L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ thetaConstant ^ n := hu
    _ ≤ thetaConstant ^ n * (thetaConstant ^ m * (Real.exp ((n:ℝ)*(-c)) * L)) :=
      le_mul_of_one_le_right (pow_nonneg theta_pos.le _) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ theta_one) ht)
    _ = _ := by ring

-- Pass from good samples to the success probability.
lemma success_half {cyclic : Bool} {m n : ℕ} (μ : @Measure (Orthogonal n) (borel _)) (C : ℝ)
    (A : Finset (Fin (diagonalCount cyclic m n) → Bool))
    (ha : (Fintype.card (Fin (diagonalCount cyclic m n) → Bool) : ℝ) / 2 ≤ A.card)
    (hs : ∀ s ∈ A, let M := signMatrix cyclic m n s
                   truncated 1 (1/2) M ≤ thetaConstant^m * C^n * averaged μ 1 M) :
    1/2 ≤ successProbability cyclic m n μ 1 1 thetaConstant C (1/2) := by
  classical
  unfold successProbability
  dsimp only
  rw [le_div_iff₀ (by positivity), Finset.card_univ, one_div, inv_mul_eq_div]
  refine ha.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  exact fun s h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [one_div] using hs s h⟩

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_247828.main := by
  rintro ⟨c,hc,N₁,h₁⟩ ⟨N₂,h₂⟩ cyclic
  let a := min c (1/100 : ℝ)
  have ha : 0 < a := lt_min hc (by norm_num)
  refine ⟨1,1,thetaConstant,thetaConstant * Real.exp (-a),1/2,1/2,1,
    zero_lt_one,zero_lt_one,theta_pos,mul_pos theta_pos (Real.exp_pos _),
    mul_lt_of_lt_one_right theta_pos (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)),
    le_rfl,by norm_num,by norm_num,zero_lt_one,max N₁ N₂,?_⟩
  intro m n _ hn hmn _ μ hμ
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  by_cases hb : (n : ℝ) ≤ 1000 * m * Real.log n
  · obtain ⟨A,hA,hfreq⟩ := h₁ cyclic m n hn₁ hmn hb
    apply success_half μ _ A hA
    intro s hs
    let M := signMatrix cyclic m n s
    obtain ⟨d,hd,v,hv⟩ := hfreq s hs
    have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    have hg := gauss_transfer M (1/2) (sign_integral s) v (Real.exp (-c*n))
      (Real.exp_pos _).le (by simpa only [Fintype.card_fin] using hv)
    refine hg.trans ?_
    apply le_trans _ (le_mul_of_one_le_right ?_ (average_one M μ hμ))
    · rw [mul_pow, ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg theta_pos.le _)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg theta_pos.le _)
      rw [Real.exp_le_exp, mul_comm (-c)]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (min_le_left c _)) (Nat.cast_nonneg _)
    · have := theta_pos
      positivity
  · apply success_half μ _ Finset.univ
    · rw [Finset.card_univ]
      exact half_le_self (by positivity)
    intro s _
    let M := signMatrix cyclic m n s
    apply fit_constants a (min_le_right _ _) (trunc_ub M _)
    exact average_big M μ hμ (h₂ m n hn₂ hmn (lt_of_not_ge hb) M (sign_abs s))

end OMA.R_mo_247828_R1
