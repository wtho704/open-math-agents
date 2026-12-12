import OMAStatements.S_mo_121961
import Mathlib

/-!
# From approximate middle-layer coverings to exact coverings

Reduction mo-121961.R2, credit @wtho704.

Write k = floor(n/2). Theorem middle_cover gives the unconditional upper
bound 97 choose(n,k)/k for all n ≥ 2. The main reduction needs an almost
cover only in lengths meeting short multiplicative intervals. The error
can go to zero arbitrarily slowly. H2 is the finite averaging step.

The reserve lemma is a version of the patched code method for a single
layer. Compare Cooper, Ellis and Kahng, Asymmetric binary covering codes,
arXiv:math/0309081. Start with a set U of unused coordinates and a family
F. On a relatively light block X in U, take the sum of the selected labels
in the cyclic group of size |X|. A target fails to reach the chosen residue
only if the required coordinate is already present. This condition is
invariant under adding a coordinate from U outside X. Thus the next round
can use a thinner family on a smaller set of coordinates. Average the
combined cost before choosing the residue.

To pass from approximate to exact coverings, put aside r coordinates
and replace them by p dummy points. Encode the typical sets on the
remaining coordinates by padding to the right cardinality. If the
approximate covering gives no extension by a real point, every extension
in the reserve records the same failure. The reserve lemma thins those
extensions at a cost proportional to the failure probability divided by r.
A variance estimate and a second use of thinning handle the tails.
-/

namespace OMA.R_mo_121961_R2
open Finset OMA.S_mo_121961

/-! ## Choosing a light block and counting shifts -/

section
variable {I : Type} [DecidableEq I]

lemma light_subset (f : I → ℕ) (d b : ℕ) (U : Finset I)
    (cap : ∑ x ∈ U, f x ≤ #U*d) (size : b ≤ #U) :
    ∃ X ⊆ U, #X = b ∧ ∑ x ∈ X, f x ≤ b*d := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : b = #U
    · exact ⟨U,Subset.rfl,he.symm,by rwa [he]⟩
    by_cases all : ∀ x ∈ U, f x ≤ d
    · obtain ⟨X,hX,e⟩ := exists_subset_card_eq size
      refine ⟨X,hX,e,?_⟩
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,e] using
        sum_le_sum (s := X) (g := fun _ => d) (fun x hx => all x (hX hx))
    push Not at all
    obtain ⟨x,hx,hd⟩ := all
    have h := card_erase_add_one hx
    have c : ∑ y ∈ U.erase x, f y ≤ #(U.erase x)*d := by
      rw [← add_sum_erase U f hx, ← h,add_mul,one_mul] at cap
      omega
    obtain ⟨X,hX,hc,hs⟩ := ih (U.erase x) (erase_ssubset hx) c (by omega)
    exact ⟨X,hX.trans (erase_subset _ _),hc,hs⟩

lemma visits (F : Finset (Finset I)) (U : Finset I) :
    ∑ x ∈ U, #(F.filter (fun B => x ∈ B)) = ∑ B ∈ F, #(B ∩ U) := by
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp [and_comm]

lemma light_block (F : Finset (Finset I)) (U : Finset I) (b : ℕ)
    (h : ∀ B ∈ F, 3 * #(B ∩ U) ≤ 2 * #U) (hb : b ≤ #U) :
    ∃ X ⊆ U, #X = b ∧ 3 * (∑ B ∈ F, #(B ∩ X)) ≤ b * (2 * #F) := by
  obtain ⟨X,xu,c,e⟩ := light_subset (fun x => 3 * #(F.filter (fun B => x ∈ B))) (2 * #F) b U
    (by
      rw [← mul_sum, visits,mul_sum]
      exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; ring)) hb
  rw [← mul_sum, visits] at e
  exact ⟨X,xu,c,e⟩

lemma hit_count {b : ℕ} [NeZero b] {X : Finset I} (e : (↥X) ≃ ZMod b)
    (f : Finset I → ZMod b) (F : Finset (Finset I)) :
    ∑ r : ZMod b, #(F.filter fun B => (e.symm (r - f B)).val ∈ B) =
      ∑ B ∈ F, #(B ∩ X) := by
  simp_rw [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← Finset.card_filter]
  apply card_bij (fun r _ => (e.symm (r - f B)).val)
  · exact fun r hr => mem_inter.mpr ⟨(mem_filter.mp hr).2,(e.symm _).property⟩
  · intro a _ c _ h
    exact sub_left_inj.mp (e.symm.injective (Subtype.ext h))
  · intro y hy
    obtain ⟨yb,yx⟩ := mem_inter.mp hy
    refine ⟨e ⟨y,yx⟩ + f B,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> simp [yb]

lemma fiber_count {b : ℕ} [NeZero b] (f : Finset I → ZMod b) (F : Finset (Finset I)) :
    ∑ r : ZMod b, #(F.filter fun B => f B = r) = #F :=
  (card_eq_sum_card_fiberwise (s := F) (f := f) (fun _ _ => mem_univ _)).symm

end

/-! ## Recursive thinning -/

section
variable {I : Type} [DecidableEq I]

lemma budget {s b d f g : ℕ} (b₁ : s ≤ 8*b) (b₂ : 6*b ≤ s)
    (d₁ : d+b=s) (hg : 3*g ≤ b*(2*f)) :
    s * (d*f + 48*g) ≤ b * (d*(48*f)) := by
  have l : 4*s ≤ 5*d := by omega
  calc
    _ = s*(d*f) + 16*s*(3*g) := by ring
    _ ≤ 8*b*(d*f) + 16*s*(b*(2*f)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ b₁) (Nat.mul_le_mul_left _ hg)
    _ = 8*b*(d*f) + 8*b*f*(4*s) := by ring
    _ ≤ 8*b*(d*f) + 8*b*f*(5*d) := by gcongr
    _ = _ := by ring

lemma choose_shift {b s : ℕ} [NeZero b] (b₁ : s ≤ 8*b) (b₂ : 6*b ≤ s)
    {X : Finset I} (e : (↥X) ≃ ZMod b) (f : Finset I → ZMod b) (F : Finset (Finset I))
    (cap : 3*(∑ B ∈ F, #(B ∩ X)) ≤ b*(2 * #F)) :
    ∃ r : ZMod b, s * ((s-b)* #(F.filter fun B => f B = r) +
      48* #(F.filter fun B => (e.symm (r - f B)).val ∈ B)) ≤ (s-b)*(48* #F) := by
  let cost := fun r : ZMod b => s * ((s-b)* #(F.filter fun B => f B = r) +
      48* #(F.filter fun B => (e.symm (r - f B)).val ∈ B))
  have h : ∑ r, cost r ≤ ∑ _r : ZMod b, (s-b)*(48* #F) := by
    simp only [cost,← mul_sum,sum_add_distrib,fiber_count,hit_count,sum_const,
      card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id]
    exact (budget (d := s-b) (f := #F) b₁ b₂ (by omega) cap).trans_eq (by ring)
  by_contra! hh
  exact h.not_gt (sum_lt_sum_of_nonempty univ_nonempty (fun r _ => hh r))

lemma can_extend (U A : Finset I) (h : #(A ∩ U) < #U) :
    ∃ i ∈ U, i ∉ A := by
  by_contra! bad
  have e : U ⊆ A := fun x hx => bad x hx
  rw [inter_eq_right.mpr e] at h
  exact h.false

set_option maxHeartbeats 1500000 in
theorem reserve (s : ℕ) (U : Finset I) (F : Finset (Finset I))
    (su : s ≤ #U) (cap : ∀ B ∈ F, 3 * #(B ∩ U) + 2*s ≤ 2 * #U) :
    ∃ C ⊆ F, s * #C ≤ 48 * #F ∧
      ∀ A : Finset I, #(A ∩ U) + s < #U →
        (∀ x ∈ U, x ∉ A → insert x A ∈ F) → ∃ B ∈ C, A ⊆ B := by
  induction s using Nat.strong_induction_on generalizing U F with
  | h s ih =>
    by_cases small : s ≤ 48
    · refine ⟨F,Subset.rfl,Nat.mul_le_mul_right _ small,?_⟩
      intro A ha hh
      obtain ⟨i,hi,ni⟩ := can_extend U A (by omega)
      exact ⟨insert i A,hh i hi ni,subset_insert _ _⟩
    let b := s / 6
    have b₁ : s ≤ 8*b := by dsimp [b]; omega
    have b₂ : 6*b ≤ s := by dsimp [b]; omega
    have bp : 0 < b := by omega
    have : NeZero b := ⟨by omega⟩
    obtain ⟨X,xu,cx,ex⟩ := light_block F U b (by
      intro B hB
      have := cap B hB
      omega) (by omega)
    let e : (↥X) ≃ ZMod b := Fintype.equivOfCardEq (by rw [Fintype.card_coe,cx,ZMod.card])
    let f := fun B : Finset I => ∑ x ∈ B, if h : x ∈ X then e ⟨x,h⟩ else 0
    obtain ⟨r,hr⟩ := choose_shift b₁ b₂ e f F ex
    let P := F.filter fun B => f B = r
    let G := F.filter fun B => (e.symm (r - f B)).val ∈ B
    let W := U \ X
    have cw : #W = #U - b := by rw [show W = U \ X from rfl,card_sdiff_of_subset xu,cx]
    have shrink (A : Finset I) : #(A ∩ W) ≤ #(A ∩ U) := by
      apply card_le_card
      exact inter_subset_inter Subset.rfl sdiff_subset
    obtain ⟨C,cg,cc,hc⟩ := ih (s-b) (by omega) W G (by omega) (by
      intro B hB
      have t := cap B (mem_filter.mp hB).1
      have l := shrink B
      omega)
    refine ⟨P ∪ C,union_subset (filter_subset _ _) (cg.trans (filter_subset _ _)),?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < s-b by omega)
      calc
        _ ≤ (s-b)*(s*(#P+#C)) := by gcongr; exact card_union_le _ _
        _ = s*((s-b)* #P + (s-b)* #C) := by ring
        _ ≤ s*((s-b)* #P + 48* #G) := by gcongr
        _ ≤ _ := hr
    · intro A ha hh
      let i := e.symm (r - f A)
      by_cases hi : i.val ∈ A
      · obtain ⟨B,hB,ab⟩ := hc A (by have := shrink A; omega) (by
          intro x hx nx
          obtain ⟨ux,nxx⟩ := mem_sdiff.mp hx
          refine mem_filter.mpr ⟨hh x ux nx,?_⟩
          have t : f (insert x A) = f A := by
            simp only [f,sum_insert nx,dif_neg nxx,zero_add]
          rw [t,mem_insert]
          exact Or.inr hi)
        exact ⟨B,mem_union_right _ hB,ab⟩
      · have hit : f (insert i.val A) = r := by
          change (∑ x ∈ insert i.val A, if h : x ∈ X then e ⟨x,h⟩ else 0) = r
          rw [sum_insert hi,dif_pos i.property]
          change e (e.symm (r - f A)) + f A = r
          rw [e.apply_symm_apply,sub_add_cancel]
        exact ⟨_,mem_union_left _ (mem_filter.mpr ⟨hh i.val (xu i.property) hi,hit⟩),
          subset_insert _ _⟩

end

/-! ## Global and local bounds -/

theorem global_patch {n : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (layer : ∀ B ∈ F, #B = n / 2) :
    ∃ C ⊆ F, (n / 2)* #C ≤ 97 * #F ∧
      ∀ A : Finset (Fin n), #A = n / 2 - 1 →
        (∀ x, x ∉ A → insert x A ∈ F) → ∃ B ∈ C, A ⊆ B := by
  obtain ⟨C,hC,cc,hc⟩ := reserve (n/4) univ F (by simp; omega) (by
    intro B hB
    rw [inter_univ,layer B hB,card_univ,Fintype.card_fin]
    omega)
  refine ⟨C,hC,?_,?_⟩
  · by_cases h : n / 2 ≤ 97
    · exact Nat.mul_le_mul h (card_le_card hC)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n / 4 by omega)
    calc
      _ = (n/2)*((n/4)* #C) := by ring
      _ ≤ (n/2)*(48* #F) := Nat.mul_le_mul_left _ cc
      _ = ((n/2)*48)* #F := by ring
      _ ≤ ((n/4)*97)* #F := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · intro A ha h
    apply hc A
    · rw [inter_univ,card_univ,Fintype.card_fin,ha]
      omega
    · exact fun x _ => h x

/-- A constant upper bound on the normalized middle-layer covering number. -/
theorem middle_cover (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : Finset (Finset (Fin n)), IsCover n C ∧
      (n/2)* #C ≤ 97 * n.choose (n/2) := by
  let F := (univ : Finset (Fin n)).powersetCard (n/2)
  have layer (B : Finset (Fin n)) (hB : B ∈ F) : #B = n / 2 := (mem_powersetCard.mp hB).2
  obtain ⟨C,hC,cc,hc⟩ := global_patch hn F layer
  refine ⟨C,⟨fun B h => layer B (hC h),?_⟩,by simpa [F] using cc⟩
  intro A ha
  apply hc A ha
  intro x nx
  exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem nx,ha]; omega⟩

/-- On an unused set of coordinates any small collection of blocks of
moderate local weight suffices after thinning by a factor of order its length. -/
theorem local_patch {n : ℕ} (X : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (cap : ∀ B ∈ F, 5 * #(B ∩ X) ≤ 3 * #X) :
    ∃ C ⊆ F, #X * #C ≤ 500 * #F ∧
      ∀ A : Finset (Fin n), 5 * #(A ∩ X) < 3 * #X →
        (∀ x ∈ X, x ∉ A → insert x A ∈ F) → ∃ B ∈ C, A ⊆ B := by
  obtain ⟨C,hC,cc,hc⟩ := reserve (#X/10) X F (by omega) (by
    intro B hB
    have := cap B hB
    omega)
  refine ⟨C,hC,?_,?_⟩
  · by_cases h : #X ≤ 500
    · exact Nat.mul_le_mul h (card_le_card hC)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < #X/10 by omega)
    calc
      _ = #X*((#X/10)* #C) := by ring
      _ ≤ #X*(48* #F) := Nat.mul_le_mul_left _ cc
      _ = (#X*48)* #F := by ring
      _ ≤ ((#X/10)*500)* #F := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · intro A ha h
    exact hc A (by omega) h

lemma add_point {I : Type} [DecidableEq I] (A X : Finset I) (x : I) :
    #(A ∩ X) ≤ #((insert x A) ∩ X) ∧ #((insert x A) ∩ X) ≤ #(A ∩ X)+1 := by
  refine ⟨card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl),?_⟩
  refine (card_le_card (show insert x A ∩ X ⊆ insert x (A ∩ X) from ?_)).trans
    (card_insert_le _ _)
  intro y hy
  obtain ⟨h,hx⟩ := mem_inter.mp hy
  rcases mem_insert.mp h with rfl|ha
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_inter.mpr ⟨ha,hx⟩)

/-! ## Variance of a middle layer -/

lemma total_sign {n : ℕ} (B X : Finset (Fin n)) :
    (∑ i ∈ X, ((if i ∈ B then (2:ℝ) else 0) - 1)) = 2 * ↑(#(B ∩ X)) - (#X:ℝ) := by
  have h : X.filter (fun i => i ∈ B) = B ∩ X := by ext i; simp [and_comm]
  rw [sum_sub_distrib,← sum_filter,h,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
lemma variance {n : ℕ} (hn : 4 ≤ n) (X : Finset (Fin n)) :
    ∑ B ∈ (univ : Finset (Fin n)).powersetCard (n/2),
       (2 * (#(B ∩ X) : ℝ) - (#X:ℝ))^2 ≤ (#X : ℝ) * n.choose (n/2) := by
  let F := (univ : Finset (Fin n)).powersetCard (n/2)
  let z := fun (B : Finset (Fin n)) (i : Fin n) => (if i ∈ B then (2:ℝ) else 0)-1
  let R := fun i j : Fin n => ∑ B ∈ F, z B i * z B j
  have diag (i : Fin n) : R i i = (#F:ℝ) := by
    calc
      R i i = ∑ _B ∈ F, (1:ℝ) := by
        apply sum_congr rfl
        intro B _
        dsimp [z]
        split <;> norm_num
      _ = _ := by simp
  have row (i : Fin n) : ∑ j, R i j ≤ (#F:ℝ) := by
    simp only [R]
    rw [sum_comm]
    have e : (#F:ℝ) = ∑ _B ∈ F, (1:ℝ) := by simp
    rw [e]
    apply sum_le_sum
    intro B hB
    rw [← mul_sum]
    have t : ∑ j, z B j = 2 * (↑(n/2 : ℕ) : ℝ) - n := by
      simpa only [inter_univ,card_univ,Fintype.card_fin,(mem_powersetCard.mp hB).2] using
        total_sign B univ
    rw [t]
    have a : 2 * (↑(n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2*(n/2) ≤ n)
    have b : (n:ℝ) ≤ 2 * (↑(n/2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
    dsimp [z]
    split <;> linarith
  have one (i : Fin n) : #(F.filter fun B => i ∈ B) = (n-1).choose (n/2-1) := by
    simpa only [singleton_subset_iff,card_singleton,card_univ,Fintype.card_fin] using
      card_filter_powersetCard_subset {i} univ (n/2) (subset_univ _) (by simp; omega)
  have both (i j : Fin n) (h : i ≠ j) :
      #(F.filter fun B => i ∈ B ∧ j ∈ B) = (n-2).choose (n/2-2) := by
    simpa only [insert_subset_iff,singleton_subset_iff,card_pair h,card_univ,Fintype.card_fin] using
      card_filter_powersetCard_subset {i,j} univ (n/2) (subset_univ _) (by rw [card_pair h]; omega)
  have off (i j : Fin n) (h : i ≠ j) :
      R i j = 4 * ((n-2).choose (n/2-2) : ℝ) - 2 * ((n-1).choose (n/2-1) : ℝ) -
        2 * ((n-1).choose (n/2-1) : ℝ) + #F := by
    have point (B : Finset (Fin n)) :
        z B i * z B j = (if i ∈ B ∧ j ∈ B then (4:ℝ) else 0) -
          (if i ∈ B then (2:ℝ) else 0) - (if j ∈ B then (2:ℝ) else 0) + 1 := by
      by_cases a : i ∈ B <;> by_cases b : j ∈ B <;> norm_num [z,a,b]
    simp only [R,point,sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,
      nsmul_eq_mul,both i j h,one]
    ring
  have bound (i j : Fin n) (ne : i ≠ j) : R i j ≤ 0 := by
    by_contra! pos
    have h : 0 < ∑ a ∈ univ.erase i, R i a := by
      apply sum_pos _ ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
      intro a ha
      rw [off i a (mem_erase.mp ha).1.symm,← off i j ne]
      exact pos
    have w := row i
    rw [← add_sum_erase _ _ (mem_univ i),diag] at w
    linarith
  have sumX (i : Fin n) (hi : i ∈ X) : ∑ j ∈ X, R i j ≤ (#F:ℝ) := by
    rw [← add_sum_erase _ _ hi,diag]
    exact add_le_of_nonpos_right (sum_nonpos (fun j hj => bound i j (mem_erase.mp hj).1.symm))
  calc
    _ = ∑ i ∈ X, ∑ j ∈ X, R i j := by
      simp only [R]
      simp_rw [sum_comm (s := X) (t := F)]
      apply sum_congr rfl
      intro B _
      rw [← total_sign B X,pow_two,sum_mul]
      simp only [mul_sum,z]
    _ ≤ ∑ _i ∈ X, (#F:ℝ) := sum_le_sum sumX
    _ = _ := by simp [F]

/-! ## A cover of the tails -/

theorem tail_patch {n p : ℕ} (hn : 4 ≤ n) (hp : 8 ≤ p) (X : Finset (Fin n)) :
    ∃ C : Finset (Finset (Fin n)), (∀ B ∈ C, #B = n/2) ∧
      (p^2)*((n/2)* #C) ≤ 1552* #X * n.choose (n/2) ∧
      ∀ A : Finset (Fin n), #A = n/2-1 →
        (4* #(A ∩ X) + p < 2* #X ∨ 2* #X + p < 4* #(A ∩ X)) → ∃ B ∈ C, A ⊆ B := by
  let F := (univ : Finset (Fin n)).powersetCard (n/2)
  let T := F.filter (fun B => 8* #(B ∩ X) + p ≤ 4* #X ∨ 4* #X + p ≤ 8* #(B ∩ X))
  have ht : ∀ B ∈ T, #B = n/2 := fun B hB => (mem_powersetCard.mp (mem_filter.mp hB).1).2
  obtain ⟨C,ct,cc,cov⟩ := global_patch (by omega : 2 ≤ n) T ht
  refine ⟨C,fun B hB => ht B (ct hB),?_,?_⟩
  · have e : (#T:ℝ)* (p:ℝ)^2 ≤ 16* ((#X:ℝ)*n.choose (n/2)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (variance hn X) (by norm_num : (0:ℝ) ≤ 16))
      rw [mul_sum]
      let f := fun B : Finset (Fin n) => 16 * (2 * (#(B ∩ X):ℝ) - (#X:ℝ))^2
      have t : T ⊆ F := filter_subset _ _
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := f) t (fun _ _ _ => by unfold f; positivity))
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro B hB
      unfold f
      rcases (mem_filter.mp hB).2 with lo|hi
      · have a : 8* (#(B ∩ X):ℝ) + p ≤ 4* (#X:ℝ) := by exact_mod_cast lo
        nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) p),
          sq_nonneg (8*(#(B ∩ X):ℝ)+p-4*(#X:ℝ))]
      · have a : 4* (#X:ℝ) + p ≤ 8* (#(B ∩ X):ℝ) := by exact_mod_cast hi
        nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) p),
          sq_nonneg (4*(#X:ℝ)+p-8*(#(B ∩ X):ℝ))]
    have d : #T * p^2 ≤ 16 * (#X * n.choose (n/2)) := by exact_mod_cast e
    calc
      _ ≤ (p^2)*(97* #T) := Nat.mul_le_mul_left _ cc
      _ = 97*(#T*p^2) := by ring
      _ ≤ 97*(16*(#X*n.choose (n/2))) := Nat.mul_le_mul_left _ d
      _ = _ := by ring
  · intro A ha bad
    apply cov A ha
    intro x nx
    have h := add_point A X x
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_insert_of_notMem nx,ha]; omega⟩,by omega⟩

/-! ## Counting failed extensions -/

lemma incidence_bound {I : Type} {L a b : ℕ} (F : Finset I)
    (Q : Fin L → I → Prop) [∀ i x, Decidable (Q i x)]
    (hp : ∀ x ∈ F, a * #(univ.filter (fun i => Q i x)) ≤ b) :
    a * (∑ i, #(F.filter (Q i))) ≤ #F * b := by
  simp_rw [card_filter]
  rw [sum_comm,mul_sum]
  conv_rhs => rw [← Nat.cast_id #F,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => by simpa only [card_filter] using hp x hx)

lemma misses_bound {n L a k : ℕ} (Y P A : Finset (Fin n))
    (C : Fin L → Finset (Finset (Fin n))) (hk : 0 < k) (ha : 1 ≤ a)
    (hp : a * #P ≤ 3*k)
    (low : a * #(univ.filter fun i => ∀ x ∈ Y, x ∉ A → insert x A ∉ C i) ≤ L)
    (high : ∀ x ∈ P, x ∉ A → k*a* #(univ.filter fun i => insert x A ∈ C i) ≤ (a+1)*L) :
    a * #(univ.filter fun i => ∀ x ∈ Y, x ∉ A → x ∉ P → insert x A ∉ C i) ≤ 7*L := by
  let U := univ.filter fun i => ∀ x ∈ Y, x ∉ A → insert x A ∉ C i
  let V := fun x => univ.filter fun i => insert x A ∈ C i
  let W := univ.filter fun i => ∀ x ∈ Y, x ∉ A → x ∉ P → insert x A ∉ C i
  have sub : W ⊆ U ∪ (P \ A).biUnion V := by
    intro i hi
    by_cases hu : i ∈ U
    · exact mem_union_left _ hu
    have e : ¬ ∀ x ∈ Y, x ∉ A → insert x A ∉ C i := fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
    push Not at e
    obtain ⟨x,hx,nx,cx⟩ := e
    have px : x ∈ P := by
      by_contra np
      exact (mem_filter.mp hi).2 x hx nx np cx
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨px,nx⟩,
      mem_filter.mpr ⟨mem_univ _,cx⟩⟩)
  have aux : a * #((P \ A).biUnion V) ≤ 6*L := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = k*a* #((P \ A).biUnion V) := by ring
      _ ≤ k*a*(∑ x ∈ P \ A, #(V x)) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ P \ A, k*a* #(V x) := mul_sum _ _ _
      _ ≤ ∑ _x ∈ P \ A, (a+1)*L := sum_le_sum (fun x hx =>
        high x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
      _ = #(P \ A)*((a+1)*L) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ #P*((2*a)*L) := by gcongr; exact sdiff_subset; omega
      _ = (a* #P)*(2*L) := by ring
      _ ≤ (3*k)*(2*L) := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  calc
    _ ≤ a*(#U+#((P \ A).biUnion V)) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))
    _ = a * #U + a * #((P \ A).biUnion V) := mul_add _ _ _
    _ ≤ L + 6*L := Nat.add_le_add low aux
    _ = _ := by ring

/-! ## Choosing a relabeling -/

lemma pick_cover {l k j r N L : ℕ} (hl : 10 ≤ l) (hj : 0 < j) (hL : 0 < L)
    (near : l*k ≤ (l+6)*j) (reserve_size : k ≤ l*r)
    (c g : Fin L → ℕ)
    (small : (j*l^2) * (∑ i, c i) ≤ N * ((l^2+1)*L))
    (rare : l^2 * (∑ i, g i) ≤ N * (7*L)) :
    ∃ i : Fin L, l*k*(r*c i + 500*g i) ≤ r*((l+3507)*N) := by
  have h₁ : l*k*(∑ i, c i) ≤ L*((l+7)*N) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < j*l^2 by have : 0 < l := (by omega); positivity)
    calc
      _ = l*k*(j*l^2*(∑ i, c i)) := by ring
      _ ≤ ((l+6)*j)*(N*((l^2+1)*L)) := Nat.mul_le_mul near small
      _ = ((l+6)*(l^2+1))*(j*N*L) := by ring
      _ ≤ ((l+7)*l^2)*(j*N*L) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have h₂ : l*k*(∑ i, g i) ≤ r*(N*(7*L)) := by
    calc
      _ ≤ l*(l*r)*(∑ i, g i) := by gcongr
      _ = r*(l^2*(∑ i, g i)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rare
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  by_contra! h
  have a := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin L)) (fun i _ => h i)
  apply a.not_ge
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id]
  calc
    _ = r*(l*k*(∑ i, c i)) + 500*(l*k*(∑ i, g i)) := by ring
    _ ≤ r*(L*((l+7)*N)) + 500*(r*(N*(7*L))) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = _ := by ring

/-! ## Padding the typical sets -/

lemma padding {n k j : ℕ} (X P Y : Finset (Fin n))
    (px : P ⊆ X) (hy : Y = (univ \ X) ∪ P)
    (hk : 0 < k) (hj : 0 < j) (lower : 2*k + #P ≤ 2*j + #X + 1)
    (upper : 2*j + #X ≤ 2*k + #P + 1) (hP : 8 ≤ #P) :
    ∃ E R : Finset (Fin n) → Finset (Fin n),
      (∀ B, E B ⊆ Y) ∧ (∀ B, R B ⊆ Y) ∧
      (∀ A, #A = k-1 → 2* #X ≤ 4* #(A ∩ X) + #P → 4* #(A ∩ X) ≤ 2* #X + #P →
        #(E A) = j-1) ∧
      (∀ A x, x ∈ Y → x ∉ P → x ∉ E A → x ∉ A ∧ E (insert x A) = insert x (E A)) ∧
      ∀ A x, x ∈ X → x ∉ A → R (insert x A) = E A := by
  have pieces (a : ℕ) : ∃ D ⊆ P, #D = min #P (a+j-k) :=
    exists_subset_card_eq (min_le_left _ _)
  choose D ds dc using pieces
  let T := fun (B : Finset (Fin n)) (a : ℕ) => (B \ X) ∪ D a
  have sub (B : Finset (Fin n)) (a : ℕ) : T B a ⊆ Y := by
    rw [hy]
    exact union_subset_union (sdiff_subset_sdiff (subset_univ _) Subset.rfl) (ds _)
  refine ⟨fun B => T B #(B ∩ X), fun B => T B (#(B ∩ X) - 1),fun _ => sub _ _,
    fun _ => sub _ _,?_,?_,?_⟩
  · intro A hA lo hi
    have dis : Disjoint (A \ X) (D #(A ∩ X)) := by
      exact disjoint_left.mpr (fun x hx hd => (mem_sdiff.mp hx).2 (px (ds _ hd)))
    dsimp only [T]
    rw [card_union_of_disjoint dis,dc]
    have := card_sdiff_add_card_inter A X
    omega
  · intro A x xy xp nx
    rw [hy] at xy
    have xx : x ∉ X := (mem_sdiff.mp ((mem_union.mp xy).resolve_right xp)).2
    constructor
    · exact fun h => nx (mem_union_left _ (mem_sdiff.mpr ⟨h,xx⟩))
    · dsimp only [T]
      rw [insert_sdiff_of_notMem _ xx,insert_inter_of_notMem xx,insert_union]
  · intro A x xx nx
    dsimp only [T]
    rw [insert_sdiff_of_mem _ xx,insert_inter_of_mem xx,
      card_insert_of_notMem (by exact fun h => nx (mem_inter.mp h).1),Nat.add_sub_cancel]

/-! ## Combining the three coverings -/

set_option maxHeartbeats 2800000 in
lemma lift_cover {n j l L : ℕ} (X P Y : Finset (Fin n))
    (px : P ⊆ X) (hy : Y = (univ \ X) ∪ P) (hj : j = #Y/2)
    (hn : 4 ≤ n) (jp : 0 < j) (hl : 10 ≤ l) (hL : 0 < L)
    (near : l*(n/2) ≤ (l+6)*j) (reserve_size : n/2 ≤ l* #X)
    (hp : 8 ≤ #P) (pad_size : l^2 * #P ≤ 3*j) (hpx : 10* #P ≤ #X)
    (tail : l* #X ≤ (#P)^2)
    (C : Fin L → Finset (Finset (Fin n)))
    (high : ∀ D ⊆ Y, #D = j → j*l^2 * #(univ.filter fun i => D ∈ C i) ≤ (l^2+1)*L)
    (low : ∀ A ⊆ Y, #A = j-1 →
      l^2 * #(univ.filter fun i => ∀ x ∈ Y, x ∉ A → insert x A ∉ C i) ≤ L) :
    ∃ M, IsCover n M ∧ l*(n/2)* #M ≤ (l+5059)*n.choose (n/2) := by
  let k := n/2
  let F := (univ : Finset (Fin n)).powersetCard k
  have cf : #F = n.choose (n/2) := by simp [F,k]
  have cy : #Y = n - #X + #P := by
    rw [hy,card_union_of_disjoint (disjoint_left.mpr fun x hx h => (mem_sdiff.mp hx).2 (px h)),
      card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin]
  have xn : #X ≤ n := by simpa using card_le_univ X
  obtain ⟨E,R,es,rs,ecard,ereal,rr⟩ := padding (k := k) (j := j) X P Y px hy
    (by dsimp [k]; omega) jp (by dsimp [k]; omega) (by dsimp [k]; omega) hp
  let Q := fun (i : Fin L) (B : Finset (Fin n)) => #(E B) = j ∧ E B ∈ C i
  let V := fun (i : Fin L) (B : Finset (Fin n)) =>
    5* #(B ∩ X) ≤ 3* #X ∧ #(R B) = j-1 ∧
      ∀ x ∈ Y, x ∉ R B → x ∉ P → insert x (R B) ∉ C i
  let D := fun i => F.filter (Q i)
  let G := fun i => F.filter (V i)
  have small : j*l^2 * (∑ i, #(D i)) ≤ #F*((l^2+1)*L) := by
    apply incidence_bound F Q
    intro B _
    by_cases he : #(E B) = j
    · simpa only [Q,he,true_and] using high (E B) (es B) he
    · simp [Q,he]
  have rare : l^2 * (∑ i, #(G i)) ≤ #F*(7*L) := by
    apply incidence_bound F V
    intro B _
    by_cases he : #(R B) = j-1
    · have h := misses_bound Y P (R B) C jp (show 1 ≤ l^2 by nlinarith) pad_size
        (low _ (rs B) he) (by
          intro x xp nx
          apply high
          · exact insert_subset (by rw [hy]; exact mem_union_right _ xp) (rs B)
          · rw [card_insert_of_notMem nx,he]; omega)
      exact le_trans (Nat.mul_le_mul_left _ (card_le_card (fun i hi =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2.2⟩))) h
    · simp [V,he]
  obtain ⟨i,hi⟩ := pick_cover hl jp hL near reserve_size (fun i => #(D i)) (fun i => #(G i))
    small rare
  obtain ⟨S,sg,sc,ss⟩ := local_patch X (G i) (fun B hB => (mem_filter.mp hB).2.1)
  obtain ⟨T,tl,tc,ts⟩ := tail_patch hn hp X
  have est : l*k*(#(D i) + #S) ≤ (l+3507)* #F := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < #X by omega)
    calc
      _ = l*k*(#X* #(D i) + #X* #S) := by ring
      _ ≤ l*k*(#X* #(D i) + 500* #(G i)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left sc _)
      _ ≤ _ := hi
  have tst : l*k* #T ≤ 1552* #F := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < #X by omega)
    calc
      _ = (l * #X)*(k* #T) := by ring
      _ ≤ (#P)^2*(k* #T) := Nat.mul_le_mul_right _ tail
      _ ≤ 1552* #X * n.choose (n/2) := tc
      _ = _ := by rw [cf]; ring
  refine ⟨D i ∪ S ∪ T,⟨?_,?_⟩,?_⟩
  · intro B hB
    rcases mem_union.mp hB with h|h
    · rcases mem_union.mp h with h|h
      · exact (mem_powersetCard.mp (mem_filter.mp h).1).2
      · exact (mem_powersetCard.mp (mem_filter.mp (sg h)).1).2
    · exact tl _ h
  · intro A ha
    by_cases bad : 4* #(A ∩ X) + #P < 2* #X ∨ 2* #X + #P < 4* #(A ∩ X)
    · obtain ⟨B,h,ab⟩ := ts A ha bad
      exact ⟨B,mem_union_right _ h,ab⟩
    have ac := ecard A ha (by omega) (by omega)
    have af (x : Fin n) (nx : x ∉ A) : insert x A ∈ F :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem nx,ha]; dsimp [k]; omega⟩
    by_cases missing : ∀ x ∈ Y, x ∉ E A → x ∉ P → insert x (E A) ∉ C i
    · obtain ⟨B,h,ab⟩ := ss A (by omega) (by
        intro x hx nx
        refine mem_filter.mpr ⟨af x nx,?_⟩
        dsimp only [V]
        rw [rr A x hx nx]
        exact ⟨by have := add_point A X x; omega,ac,missing⟩)
      exact ⟨B,mem_union_left _ (mem_union_right _ h),ab⟩
    · push Not at missing
      obtain ⟨x,xy,xe,xp,xc⟩ := missing
      obtain ⟨nx,ex⟩ := ereal A x xy xp xe
      have dx : insert x A ∈ D i := by
        refine mem_filter.mpr ⟨af x nx,?_⟩
        dsimp only [Q]
        rw [ex,card_insert_of_notMem xe,ac]
        exact ⟨by omega,xc⟩
      exact ⟨_,mem_union_left _ (mem_union_left _ dx),subset_insert _ _⟩
  · calc
      _ ≤ l*k*((#(D i) + #S)+ #T) := Nat.mul_le_mul_left _
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      _ = l*k*(#(D i)+ #S) + l*k* #T := mul_add _ _ _
      _ ≤ (l+3507)* #F + 1552* #F := Nat.add_le_add est tst
      _ = _ := by rw [cf]; ring

/-! ## The two hypotheses and the parameter choice -/

/-- It suffices to have near-optimal approximate covers on a set of
lengths meeting every sufficiently large short multiplicative interval. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ N : ℕ, ∀ t ≥ N, ∃ m : ℕ, t ≤ m ∧ a*(m-t) ≤ t ∧
    ∃ C ⊆ (univ : Finset (Fin m)).powersetCard (m/2),
      (m/2)*a* #C ≤ (a+1)*m.choose (m/2) ∧
      a* #(((univ : Finset (Fin m)).powersetCard (m/2-1)).filter
        (fun A => ∀ x : Fin m, x ∉ A → insert x A ∉ C)) ≤ m.choose (m/2-1)

/-- Finite symmetrization. Average the family over bijections onto Y. -/
def H2 : Prop :=
  ∀ (a m n : ℕ) (Y : Finset (Fin n)), 2 ≤ m → #Y = m →
    ∀ C ⊆ (univ : Finset (Fin m)).powersetCard (m/2),
      (m/2)*a* #C ≤ (a+1)*m.choose (m/2) →
      a* #(((univ : Finset (Fin m)).powersetCard (m/2-1)).filter
        (fun A => ∀ x : Fin m, x ∉ A → insert x A ∉ C)) ≤ m.choose (m/2-1) →
      ∃ L : ℕ, 0 < L ∧ ∃ U : Fin L → Finset (Finset (Fin n)),
        (∀ D ⊆ Y, #D = m/2 → (m/2)*a * #(univ.filter fun i => D ∈ U i) ≤ (a+1)*L) ∧
        ∀ A ⊆ Y, #A = m/2-1 →
          a * #(univ.filter fun i => ∀ x ∈ Y, x ∉ A → insert x A ∉ U i) ≤ L

set_option maxHeartbeats 1600000 in
lemma parameters {l n m p : ℕ} (hl : 10 ≤ l) (ep : p = n/l^2) (big : 2*l^2 ≤ p)
    (mt : n-l*p ≤ m) (gap : l^2*(m-(n-l*p)) ≤ n-l*p) :
    let r := n-m+p
    2 ≤ m ∧ r ≤ n ∧ l*(n/2) ≤ (l+6)*(m/2) ∧ n/2 ≤ l*r ∧
      l^2*p ≤ 3*(m/2) ∧ 10*p ≤ r ∧ l*r ≤ p^2 ∧ p ≤ m := by
  let r := n-m+p
  have pos : 0 < l^2 := by nlinarith
  have pp : 8 ≤ p := by nlinarith
  have lo : l^2*p ≤ n := by rw [ep,mul_comm]; exact Nat.div_mul_le_self _ _
  have hi : n < l^2*(p+1) := by rw [ep]; exact Nat.lt_mul_div_succ _ pos
  have delta : m-(n-l*p) ≤ p := by
    conv_rhs => rw [ep]
    exact (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact gap.trans (Nat.sub_le _ _))
  have pl : 10*p ≤ l*p := Nat.mul_le_mul_right _ hl
  have e : 10*(l*p) ≤ l^2*p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have rr : l*p ≤ r ∧ r ≤ l*p + p := by dsimp [r]; omega
  have a : l^2*p ≤ l*r := by rw [pow_two,mul_assoc]; exact Nat.mul_le_mul_left _ rr.1
  have b : l*r ≤ l^2*p + l*p := by
    rw [pow_two,mul_assoc,← mul_add]
    exact Nat.mul_le_mul_left _ rr.2
  have t : l*r ≤ 3*(m/2) := by omega
  have d : l*r ≤ p^2 := by
    calc
      _ ≤ l^2*p + l*p := b
      _ = (l^2+l)*p := by ring
      _ ≤ p*p := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have k : n/2 ≤ m/2 + r := by omega
  have q := Nat.mul_le_mul_left l k
  rw [mul_add] at q
  have v : l^2*(p+1) ≤ l^2*(2*p) := Nat.mul_le_mul_left _ (by omega)
  rw [show l^2*(2*p) = 2*(l^2*p) by ring] at v
  change 2 ≤ m ∧ r ≤ n ∧ l*(n/2) ≤ (l+6)*(m/2) ∧ n/2 ≤ l*r ∧
      l^2*p ≤ 3*(m/2) ∧ 10*p ≤ r ∧ l*r ≤ p^2 ∧ p ≤ m
  rw [add_mul]
  omega


theorem eventually_small (approx : H1) (symm : H2) (l : ℕ) (hl : 10 ≤ l) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ D, IsCover n D ∧
      l*(n/2)* #D ≤ (l+5059)*n.choose (n/2) := by
  obtain ⟨N,hN⟩ := approx (l^2) (by nlinarith)
  refine ⟨max (2*N+4) (2*l^2*l^2),?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  let p := n/l^2
  let t := n-l*p
  have pos : 0 < l^2 := by nlinarith
  have big : 2*l^2 ≤ p := (Nat.le_div_iff_mul_le pos).mpr hn₂
  have lo : l^2*p ≤ n := by dsimp [p]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have e : 2*(l*p) ≤ l^2*p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have nt : N ≤ t := by dsimp [t]; omega
  obtain ⟨m,mt,gap,C,csub,high,low⟩ := hN t nt
  let r := n-m+p
  obtain ⟨hm,rn,near,size,ps,pxs,tail,pm⟩ :=
    parameters (m := m) (n := n) (p := p) hl rfl big mt gap
  obtain ⟨X,_,cx⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := r) (by simpa using rn)
  obtain ⟨P,px,cp⟩ := exists_subset_card_eq (s := X) (n := p) (by rw [cx]; dsimp [r]; omega)
  let Y := (univ \ X) ∪ P
  have cy : #Y = m := by
    dsimp only [Y]
    rw [card_union_of_disjoint (disjoint_left.mpr fun x hx h => (mem_sdiff.mp hx).2 (px h)),
      card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin,cx,cp]
    have pp : 8 ≤ p := by nlinarith
    dsimp [r]
    omega
  obtain ⟨L,hL,U,hu,lu⟩ := symm (l^2) m n Y hm cy C csub high low
  exact lift_cover X P Y px rfl (by rw [cy]) (by omega) (by omega) hl hL near
    (by rw [cx]; exact size) (by rw [cp]; nlinarith) (by rw [cp]; exact ps)
    (by rw [cp,cx]; exact pxs) (by rw [cp,cx]; exact tail) U hu lu

/-! ## The lower bound and the limit -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-121961.R1.lean#L9-L23 (via LTS Wiki)
private theorem minimum_exists (n : ℕ) : ∃ c, IsMinimumCoverSize n c := by
  classical
  let Q := (univ : Finset (Fin n)).powersetCard (n / 2)
  have hQ : IsCover n Q := by
    constructor
    · intro B hB
      exact (mem_powersetCard.mp hB).2
    · intro A hA
      obtain ⟨B, hAB, hBU, hB⟩ := exists_subsuperset_card_eq
        (subset_univ A) (n := n / 2) (by omega) (by simp; omega)
      exact ⟨B, mem_powersetCard.mpr ⟨hBU, hB⟩, hAB⟩
  let p : ℕ → Prop := fun c => ∃ C, IsCover n C ∧ C.card = c
  have hp : ∃ c, p c := ⟨Q.card, Q, hQ, rfl⟩
  refine ⟨Nat.find hp, Nat.find_spec hp, ?_⟩
  exact fun C hC => Nat.find_min' hp ⟨C, hC, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-121961.R1.lean#L26-L43 (via LTS Wiki)
private theorem cover_lower {n : ℕ} (hn : 2 ≤ n) {C : Finset (Finset (Fin n))} (h : IsCover n C) :
    n.choose (n / 2 - 1) ≤ C.card * (n / 2) := by
  calc
    n.choose (n / 2 - 1) = ((univ : Finset (Fin n)).powersetCard (n / 2 - 1)).card := by
      simp
    _ ≤ (C.biUnion fun B => B.powersetCard (n / 2 - 1)).card := by
      apply card_le_card
      intro A hA
      obtain ⟨B, hB, hAB⟩ := h.2 A (mem_powersetCard.mp hA).2
      exact mem_biUnion.mpr ⟨B, hB, mem_powersetCard.mpr ⟨hAB, (mem_powersetCard.mp hA).2⟩⟩
    _ ≤ ∑ B ∈ C, (B.powersetCard (n / 2 - 1)).card := card_biUnion_le
    _ ≤ C.card * (n / 2) := by
      rw [← sum_const_nat (fun _ _ => rfl)]
      apply sum_le_sum
      intro B hB
      rw [card_powersetCard, h.1 B hB]
      rw [← Nat.choose_symm (show n / 2 - 1 ≤ n / 2 by omega),
        show n / 2 - (n / 2 - 1) = 1 by omega, Nat.choose_one_right]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-121961.R1.lean#L100-L117 (via LTS Wiki)
private theorem normalized_lower {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Finset (Fin n))} (hC : IsCover n C) :
    (n / 2 : ℕ) / ((n / 2 : ℕ) + 2 : ℝ) ≤
      (C.card : ℝ) * ((n / 2 : ℕ) : ℝ) / (n.choose (n / 2) : ℝ) := by
  let k := n / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hnk : n - (k - 1) ≤ k + 2 := by dsimp [k] at *; omega
  have hpos : 0 < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ n by dsimp [k]; omega)
  have hchoose := Nat.choose_succ_right_eq n (k - 1)
  rw [show k - 1 + 1 = k by omega] at hchoose
  have hbound : n.choose k * k ≤ C.card * k * (k + 2) := by
    rw [hchoose]
    exact mul_le_mul' (cover_lower hn hC) hnk
  change (k : ℝ) / ((k : ℝ) + 2) ≤ (C.card : ℝ) * (k : ℝ) / (n.choose k : ℝ)
  apply (div_le_div_iff₀ (by positivity) hpos).mpr
  rw [mul_comm (k : ℝ) (n.choose k : ℝ)]
  exact_mod_cast hbound

theorem main : H1 → H2 → type_of% @OMA.S_mo_121961.main := by
  intro approx symm
  choose κ hκ using minimum_exists
  refine ⟨κ,fun n _ => hκ n,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨l,hl₀⟩ := exists_nat_gt (5059 / ε + 10)
  have hl : 10 ≤ l := by
    have : (10:ℝ) < l := by linarith [show (0:ℝ) < 5059/ε by positivity]
    exact_mod_cast this.le
  have hlp : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  obtain ⟨N,hN⟩ := eventually_small approx symm l hl
  refine ⟨max N (2*l),?_⟩
  intro n hn
  have nn : 2 ≤ n := by omega
  let k := n/2
  have kl : (l:ℝ) ≤ k := by exact_mod_cast (by dsimp [k]; omega : l ≤ k)
  have err : 5059 < (l:ℝ)*ε := (div_lt_iff₀ hε).mp (by linarith)
  let f := (κ n : ℝ)*(k:ℝ) / (n.choose k : ℝ)
  change dist f 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · obtain ⟨C,hC,ck⟩ := (hκ n).1
    have low : (k:ℝ)/((k:ℝ)+2) ≤ f := by
      simpa only [f,k,← ck] using normalized_lower nn hC
    have p : 2 < (k:ℝ)*ε := by nlinarith
    have d : 1-ε < (k:ℝ)/((k:ℝ)+2) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  · obtain ⟨C,hC,cc⟩ := hN n (by omega)
    have upper : l*k*κ n ≤ (l+5059)*n.choose k :=
      (Nat.mul_le_mul_left (l*k) ((hκ n).2 C hC)).trans cc
    have e : (l:ℝ)*k*κ n ≤ ((l:ℝ)+5059)*n.choose k := by exact_mod_cast upper
    have pos : 0 < (n.choose k:ℝ) := by
      exact_mod_cast Nat.choose_pos (show k ≤ n by dsimp [k]; omega)
    apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ pos).mpr
    apply lt_of_mul_lt_mul_left _ hlp.le
    calc
      _ = (l:ℝ)*k*κ n := by ring
      _ ≤ _ := e
      _ < ((l:ℝ) + l*ε)*n.choose k := mul_lt_mul_of_pos_right (by linarith) pos
      _ = _ := by ring

end OMA.R_mo_121961_R2
