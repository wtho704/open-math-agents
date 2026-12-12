import OMAStatements.S_mo_266531

/-!
# Lev's rank conjecture via the span of outer products

For each nonzero position (i,j) of A, form column i times row j.
These matrices span a space of dimension at most rank(A)².
H1 gives Lev's inequality immediately if they are independent.
More generally a fixed bound on the ratio of support size to span dimension
costs only a constant, removable by tensor powers.

A dependence has no diagonal terms. In its support each arc a → d admits
a walk a → b → c → d whose middle arc belongs to the same support and
differs from the original arc. In particular the independent case includes
all supports in which one can successively remove arcs with no such walk.
The paired tensor product also allows us to require a reversing involution
and a nonsingular diagonal submatrix on its fixed points.
-/

namespace OMA.R_mo_266531_R3

open Matrix
open scoped Kronecker Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/mo-266531.R1.lean#L39-L51 (via LTS Wiki)
private theorem rank_factors {I : Type*} [Fintype I] (A : Matrix I I ℝ) :
    ∃ (U : Matrix I (Fin A.rank) ℝ) (V : Matrix (Fin A.rank) I ℝ), A = U * V := by
  classical
  let S := Submodule.span ℝ (Set.range A.col)
  let col (j : I) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let b := Module.finBasisOfFinrankEq ℝ S A.rank_eq_finrank_span_cols.symm
  refine ⟨fun i k => (b k : I → ℝ) i, fun k j => b.repr (col j) k, ?_⟩
  ext i j
  have he := congrArg (fun v : S => (v : I → ℝ) i) (b.sum_repr (col j))
  have hv : ((col j : S) : I → ℝ) i = A i j := rfl
  change A i j = ∑ k, (b k : I → ℝ) i * b.repr (col j) k
  simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm, hv] using he.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/mo-266531.R1.lean#L27-L37 (via LTS Wiki)
private theorem word_triangleFree {I D X : Type*} [Fintype D] {A : Matrix I I ℝ}
    (ht : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k) {word : X → D → I} (hinj : Function.Injective word) :
    ∀ x y z, (∏ i, A (word x i) (word y i)) ≠ 0 →
      (∏ i, A (word y i) (word z i)) ≠ 0 → (∏ i, A (word z i) (word x i)) ≠ 0 →
      x = y ∧ y = z := by
  intro x y z hxy hyz hzx
  have pointwise (i : D) := ht (word x i) (word y i) (word z i)
    (Finset.prod_ne_zero_iff.mp hxy i (Finset.mem_univ i))
    (Finset.prod_ne_zero_iff.mp hyz i (Finset.mem_univ i))
    (Finset.prod_ne_zero_iff.mp hzx i (Finset.mem_univ i))
  exact ⟨hinj (funext fun i => (pointwise i).1), hinj (funext fun i => (pointwise i).2)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/mo-266531.R1.lean#L53-L70 (via LTS Wiki)
private theorem word_rank {I D X : Type*} [Fintype I] [Fintype D] [Fintype X]
    (A : Matrix I I ℝ) (word : X → D → I) :
    (Matrix.of fun x y => ∏ i, A (word x i) (word y i)).rank ≤ A.rank ^ Fintype.card D := by
  classical
  obtain ⟨U, V, hUV⟩ := rank_factors A
  let L : Matrix X (D → Fin A.rank) ℝ := fun x s => ∏ i, U (word x i) (s i)
  let R : Matrix (D → Fin A.rank) X ℝ := fun s y => ∏ i, V (s i) (word y i)
  have factor : (Matrix.of fun x y => ∏ i, A (word x i) (word y i)) = L * R := by
    ext x y
    change (∏ i, A (word x i) (word y i)) = ∑ s, L x s * R s y
    calc
      _ = ∏ i, ∑ j, U (word x i) j * V j (word y i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact congrFun (congrFun hUV (word x i)) (word y i)
      _ = _ := by rw [Fintype.prod_sum]; simp [L, R, Finset.prod_mul_distrib]
  rw [factor]
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db00a0d20f97bd3e1ab8f5e0fefcdbd1bfad8c23/reductions/mo-266531.R1.lean#L314-L322 (via LTS Wiki)
private theorem remove_loss {a b K : ℕ} (h : ∀ k : ℕ, a ^ k ≤ K * b ^ k) : a ≤ b := by
  by_contra! hab
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.zero_lt_of_lt hab
  have hratio : (b : ℝ) / a < 1 := (div_lt_one ha).mpr (by exact_mod_cast hab)
  have hK : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hK) hratio
  rw [div_pow, div_lt_div_iff₀ (pow_pos ha k) hK] at hk
  have hle : (a : ℝ) ^ k ≤ (K : ℝ) * (b : ℝ) ^ k := by exact_mod_cast h k
  nlinarith [pow_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) k]



/-- A support bound for arbitrary square matrices with nonzero diagonal.
Delete the support of a sparsest row from both index sets. -/
def H1 : Prop := ∀ (X : Type) [Fintype X] (A : Matrix X X ℝ),
    (∀ i, A i i ≠ 0) →
    Fintype.card X ^ 2 ≤ A.rank * ∑ i, Fintype.card {j // A i j ≠ 0}

/-- A constant-loss estimate suffices just for reversible matrices in which
the indicated outer products span less than a fixed fraction of their count
and a nonempty family of strict arcs survives the removal process. -/
def H2 : Prop := ∃ K : ℕ, 0 < K ∧
    ∀ (X : Type) [Fintype X] (A : Matrix (X × X) (X × X) ℝ),
      (∀ i, A i i ≠ 0) →
      (∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k) →
      (∀ i j, A i j = A j.swap i.swap) →
      (∀ i j, i ≠ j → A (i,i) (j,j) = 0) →
      let E := Σ i, {j // A i j ≠ 0}
      let C := (A ⊗ₖ Aᵀ).submatrix id (fun e : E => (e.1,e.2.val))
      K * C.rank < Fintype.card E →
      (∃ S : Set E, S.Nonempty ∧ ∀ e ∈ S, e.1 ≠ e.2.val ∧
        ∃ f ∈ S, f ≠ e ∧ A e.1 f.1 ≠ 0 ∧ A f.2.val e.2.val ≠ 0) →
      Fintype.card (X × X) ^ 2 ≤ K * A.rank ^ 3

theorem paired_rank {X : Type} [Fintype X] (A : Matrix X X ℝ) :
    (A ⊗ₖ Aᵀ).rank ≤ A.rank ^ 2 := by
  obtain ⟨U,V,e⟩ := rank_factors A
  calc
    (A ⊗ₖ Aᵀ).rank = ((U ⊗ₖ Vᵀ) * (V ⊗ₖ Uᵀ)).rank := by
      rw [← Matrix.mul_kronecker_mul, ← transpose_mul, ← e]
    _ ≤ (U ⊗ₖ Vᵀ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ A.rank ^ 2 := by simpa [sq] using (U ⊗ₖ Vᵀ).rank_le_card_width

/-- Each nonzero coefficient of a dependence must be cancelled in its own
position by a different nonzero coefficient. The triangle condition forbids
this cancellation on the diagonal. -/
theorem detours {X : Type} [Fintype X] (A : Matrix X X ℝ)
    (hd : ∀ i, A i i ≠ 0)
    (ht : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k) :
    let E := Σ i, {j // A i j ≠ 0}
    let C := (A ⊗ₖ Aᵀ).submatrix id (fun e : E => (e.1,e.2.val))
    C.rank < Fintype.card E →
    ∃ S : Set E, S.Nonempty ∧ ∀ e ∈ S, e.1 ≠ e.2.val ∧
      ∃ f ∈ S, f ≠ e ∧ A e.1 f.1 ≠ 0 ∧ A f.2.val e.2.val ≠ 0 := by
  intro E C hr
  have hn : ¬ Function.Injective C.mulVecLin := by
    intro h
    rw [Matrix.rank, LinearMap.finrank_range_of_inj h, Module.finrank_pi] at hr
    exact (lt_irrefl _) hr
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hn
  let w := u - v
  have hw : C.mulVecLin w = 0 := by rw [show w = u - v from rfl, map_sub, he, sub_self]
  have nz : ∃ e, w e ≠ 0 := by
    by_contra! h
    exact hne (sub_eq_zero.mp (funext h))
  refine ⟨{e | w e ≠ 0}, nz, ?_⟩
  intro e he'
  change w e ≠ 0 at he'
  have alt : ∃ f : E, w f ≠ 0 ∧ f ≠ e ∧ A e.1 f.1 ≠ 0 ∧ A f.2.val e.2.val ≠ 0 := by
    by_contra h
    have hz := congrFun hw (e.1,e.2.val)
    change ∑ f : E, A e.1 f.1 * A f.2.val e.2.val * w f = 0 at hz
    rw [Finset.sum_eq_single e] at hz
    · exact mul_ne_zero (mul_ne_zero (hd _) (hd _)) he' hz
    · intro f _ hfe
      by_contra hne'
      rcases mul_ne_zero_iff.mp hne' with ⟨hprod,hwf⟩
      exact h ⟨f,hwf,hfe,mul_ne_zero_iff.mp hprod⟩
    · simp
  refine ⟨?_,alt⟩
  intro eq
  obtain ⟨⟨b,⟨c,hbc⟩⟩,_,hne',hab,hcd⟩ := alt
  rcases e with ⟨a,⟨d,had⟩⟩
  change a = d at eq
  subst d
  obtain ⟨rfl,rfl⟩ := ht a b c hab hbc hcd
  exact hne' rfl

theorem paired_estimate (h₁ : H1) (h₂ : H2) :
    ∃ K : ℕ, ∀ (X : Type) [Fintype X] (B : Matrix X X ℝ),
      (∀ i, B i i ≠ 0) →
      (∀ i j k, B i j ≠ 0 → B j k ≠ 0 → B k i ≠ 0 → i = j ∧ j = k) →
      (Fintype.card X ^ 2) ^ 2 ≤ K * (B.rank ^ 3) ^ 2 := by
  obtain ⟨K,hK,core⟩ := h₂
  refine ⟨K,?_⟩
  intro X inst B hd ht
  let A := B ⊗ₖ Bᵀ
  have ad : ∀ i, A i i ≠ 0 := fun i => mul_ne_zero (hd i.1) (hd i.2)
  have atc : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k := by
    rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩ hij hjk hki
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hij
    obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp hjk
    obtain ⟨h₅,h₆⟩ := mul_ne_zero_iff.mp hki
    obtain ⟨hij',hjk'⟩ := ht i j k h₁ h₃ h₅
    obtain ⟨hwv,hvu⟩ := ht w v u h₄ h₂ h₆
    exact ⟨Prod.ext hij' hvu.symm,Prod.ext hjk' hwv.symm⟩
  have rev : ∀ i j, A i j = A j.swap i.swap := fun i j => mul_comm (B i.1 j.1) (B j.2 i.2)
  have fix : ∀ i j, i ≠ j → A (i,i) (j,j) = 0 := by
    intro i j hij
    by_contra h
    exact hij (ht i j i (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2 (hd i)).1
  let E := Σ i, {j // A i j ≠ 0}
  let C := (A ⊗ₖ Aᵀ).submatrix id (fun e : E => (e.1,e.2.val))
  have result : Fintype.card (X × X) ^ 2 ≤ K * A.rank ^ 3 := by
    by_cases hs : K * C.rank < Fintype.card E
    · have hlt : C.rank < Fintype.card E :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hK) hs
      exact core X A ad atc rev fix hs (detours A ad atc hlt)
    have hc : C.rank ≤ A.rank ^ 2 := (Matrix.rank_submatrix_le _ _ _).trans (paired_rank A)
    calc
      _ ≤ A.rank * Fintype.card E := by
        rw [Fintype.card_sigma]
        exact h₁ _ A ad
      _ ≤ A.rank * (K * A.rank ^ 2) :=
        Nat.mul_le_mul_left _ ((le_of_not_gt hs).trans (Nat.mul_le_mul_left _ hc))
      _ = K * A.rank ^ 3 := by ring
  rw [Fintype.card_prod, ← sq] at result
  rw [pow_right_comm B.rank 3 2]
  exact result.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (paired_rank B) 3))

theorem main : H1 → H2 → type_of% @OMA.S_mo_266531.main := by
  intro h₁ h₂ n A hd ht
  have htr : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k :=
    fun i j k a b c => ht i j k (mul_ne_zero (mul_ne_zero a b) c)
  obtain ⟨K,bound⟩ := paired_estimate h₁ h₂
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (Nat.zero_le _) (n := 2)
  apply remove_loss (K := K)
  intro k
  let B : Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
    Matrix.of fun u v => ∏ i, A (u i) (v i)
  have hB := bound _ B (fun u => by
    change (∏ i : Fin k, A (u i) (u i)) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd (u i))
    (word_triangleFree (D := Fin k) (word := id) htr Function.injective_id)
  have hr : B.rank ≤ A.rank ^ k := by
    simpa [B] using word_rank (D := Fin k) A (id : (Fin k → Fin n) → Fin k → Fin n)
  simp only [Fintype.card_fun, Fintype.card_fin] at hB
  rw [pow_right_comm (n^2) 2 k, pow_right_comm n 2 k,
      pow_right_comm (A.rank^3) 2 k, pow_right_comm A.rank 3 k]
  exact hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hr 3) 2))

end OMA.R_mo_266531_R3
