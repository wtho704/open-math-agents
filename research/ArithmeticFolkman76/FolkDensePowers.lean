import FolkPowerCharge

/-! Near-extremal four-progression-free sets with large three-free covering costs. -/
namespace FolkExponent
open ArithmeticFolkman FolkPrice Finset Real Erdos142

private theorem more_colors {p q : ℕ} {X : Finset ℕ} (le : p≤q) (h : paint p X) : paint q X := by
  classical
  obtain ⟨B,cov,free⟩ := h
  let D : Fin q → Finset ℕ := fun i => if hi : i.val<p then B ⟨i.val,hi⟩ else ∅
  refine ⟨D,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,ix⟩ := mem_biUnion.mp (cov hx)
    let j : Fin q := ⟨i.val,i.isLt.trans_le le⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [D,j,i.isLt] using ix⟩
  · intro i
    by_cases hi : i.val<p
    · simpa [D,hi] using free ⟨i.val,hi⟩
    · rw [show D i=∅ by simp [D,hi]]
      apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k:=3) (by decide)
      rintro ⟨a,d,hd,mem⟩
      simpa using mem 0 (by decide)

private theorem subset_has_palette {X : Finset ℕ} {N : ℕ} (inside : X⊆Icc 1 N) : paint N X := by
  classical
  refine ⟨fun i => {i.val+1},?_,?_⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp (inside hx)
    exact mem_biUnion.mpr ⟨⟨x-1,by omega⟩,mem_univ _,by simp [show x-1+1=x by omega]⟩
  · intro i
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k:=3) (by decide)
    rintro ⟨a,d,hd,h⟩
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    simp only [zero_mul,add_zero,one_mul,mem_singleton] at h₀ h₁
    omega

theorem dense_power_counterexamples {v C : ℝ} (exp : √(7/2:ℝ)<v) (cpos : 0<C) (cut : ℕ) :
    ∃ N : ℕ, cut<N ∧ ∃ Z : Finset ℕ, Z⊆Icc 1 N ∧ (Z:Set ℕ).IsAPOfLengthFree 4 ∧
      r 4 N≤4*Z.card ∧ N<Z.card^2 ∧
      ∀ p : ℕ, paint p Z → C*N < (p:ℝ)^v*Z.card := by
  classical
  let w := min v 2
  have w2 : w≤2 := min_le_right .. 
  have sqr := Real.sq_sqrt (by norm_num : (0:ℝ)≤7/2)
  have sq0 := Real.sqrt_nonneg (7/2:ℝ)
  have cmp : √(7/2:ℝ)<w := lt_min exp (by nlinarith)
  have w1 : 1<w := by nlinarith
  have ww : (7/2:ℝ)<w^2 := by nlinarith [mul_self_lt_mul_self sq0 cmp]
  obtain ⟨q,qcut,high⟩ := optimal_superpower w1 ww (by linarith : 0<4*C+1) cut
  have q1 : (1:ℝ)≤q := by exact_mod_cast (by omega : 1≤q)
  have qp : 0<(q:ℝ) := by linarith
  have pow1 : 1≤(q:ℝ)^(2-w) := Real.one_le_rpow q1 (by linarith)
  have r0 : 0<(q:ℝ)^(2-w) := Real.rpow_pos_of_pos qp _
  have enough : 4*C*(q:ℝ)^(2-w)+1 < optimal q := by linarith
  have opt : 0<optimal q := by
    by_contra! no
    have : optimal q=0 := by omega
    rw [this,Nat.cast_zero] at enough
    nlinarith
  let k := optimal q-1
  have less : k<optimal q := by dsimp [k]; omega
  have kplus : (k:ℝ)+1 = optimal q := by exact_mod_cast (by dsimp [k]; omega : k+1=optimal q)
  have badK : ¬charge q k := fun h => less.not_ge (optimal_le h)
  unfold charge at badK
  push Not at badK
  obtain ⟨L,badL,_,Z,inside,four,near,dense,no,fail⟩ := badK
  have qL : q<L := by
    obtain ⟨Y,yi,_,nb⟩ := badL
    by_contra! le
    exact nb (more_colors le (subset_has_palette yi))
  refine ⟨4*L,by omega,Z,inside,four,near,dense,?_⟩
  intro p cover
  have qlt : q<p := by
    by_contra! le
    exact no (more_colors le cover)
  have lpos : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have cap : 4*C*(q:ℝ)^(2-w)<(k:ℝ) := by linarith
  have spend : (k:ℝ)*L < (q:ℝ)^2*Z.card := by exact_mod_cast fail
  have qid : (q:ℝ)^(2-w)*(q:ℝ)^w=(q:ℝ)^2 := by rw [←Real.rpow_add qp]; norm_num
  have base : C*(4*(L:ℝ)) < (q:ℝ)^w*Z.card := by
    apply (mul_lt_mul_iff_right₀ r0).mp
    calc (q:ℝ)^(2-w)*(C*(4*(L:ℝ))) = (4*C*(q:ℝ)^(2-w))*L := by ring
         _ < (k:ℝ)*L := mul_lt_mul_of_pos_right cap lpos
         _ < (q:ℝ)^2*Z.card := spend
         _ = (q:ℝ)^(2-w)*((q:ℝ)^w*Z.card) := by rw [←mul_assoc,qid]
  have pc : (q:ℝ)≤p := by exact_mod_cast qlt.le
  have power : (q:ℝ)^w≤(p:ℝ)^v :=
    (Real.rpow_le_rpow qp.le pc (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (q1.trans pc) (min_le_left ..))
  push_cast
  exact base.trans_le (mul_le_mul_of_nonneg_right power (Nat.cast_nonneg _))

theorem dense_fifteen_eighths {C : ℝ} (cpos : 0<C) (cut : ℕ) :
    ∃ N : ℕ, cut<N ∧ ∃ Z : Finset ℕ, Z⊆Icc 1 N ∧ (Z:Set ℕ).IsAPOfLengthFree 4 ∧
      r 4 N≤4*Z.card ∧ N<Z.card^2 ∧
      ∀ p : ℕ, paint p Z → C*N < (p:ℝ)^(15/8:ℝ)*Z.card := by
  exact dense_power_counterexamples (by
    have := Real.sq_sqrt (by norm_num : 0≤(7/2:ℝ))
    nlinarith [Real.sqrt_nonneg (7/2:ℝ)]) cpos cut

/-- In covering-number form, every inverse-density exponent below √(2/7) fails. -/
theorem dense_palette_lower {θ A : ℝ} (θpos : 0<θ) (θlt : θ<√(2/7:ℝ)) (apos : 0<A) (cut : ℕ) :
    ∃ N : ℕ, cut<N ∧ ∃ Z : Finset ℕ, Z⊆Icc 1 N ∧ (Z:Set ℕ).IsAPOfLengthFree 4 ∧
      r 4 N≤4*Z.card ∧ N<Z.card^2 ∧
      ∀ p : ℕ, paint p Z → A*((N:ℝ)/Z.card)^θ < p := by
  let v : ℝ := 1/θ
  have vpos : 0<v := by positivity
  have prod : √(7/2:ℝ)*√(2/7:ℝ)=1 := by
    rw [←Real.sqrt_mul (by norm_num)]; norm_num
  have threshold : √(7/2:ℝ)<v := by
    apply (lt_div_iff₀ θpos).mpr
    calc √(7/2:ℝ)*θ < √(7/2:ℝ)*√(2/7:ℝ) := mul_lt_mul_of_pos_left θlt (by positivity)
         _ = 1 := prod
  obtain ⟨N,nc,Z,inside,four,near,large,cost⟩ :=
    dense_power_counterexamples threshold (Real.rpow_pos_of_pos apos v) cut
  refine ⟨N,nc,Z,inside,four,near,large,?_⟩
  intro p cover
  have size : 0<Z.card := by
    by_contra! h
    have eq : Z.card=0 := by omega
    simp [eq] at large
  have zpos : 0<(Z.card:ℝ) := by exact_mod_cast size
  have np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have vθ : θ*v=1 := by dsimp [v]; field_simp
  by_contra! le
  have h := Real.rpow_le_rpow (Nat.cast_nonneg p) le vpos.le
  rw [Real.mul_rpow apos.le (by positivity),←Real.rpow_mul (by positivity),vθ,Real.rpow_one] at h
  have c := cost p cover
  have ub := mul_le_mul_of_nonneg_right h zpos.le
  have eq : A^v*((N:ℝ)/Z.card)*(Z.card:ℝ)=A^v*N := by field_simp
  rw [eq] at ub
  exact c.not_ge ub

end FolkExponent
#print axioms FolkExponent.dense_power_counterexamples
#print axioms FolkExponent.dense_fifteen_eighths

#print axioms FolkExponent.dense_palette_lower
