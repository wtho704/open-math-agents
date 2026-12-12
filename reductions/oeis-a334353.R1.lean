import OMAStatements.S_oeis_a334353

/-!
# Completing a prescribed factor to a power by a squarefree divisor sum

Credit: @wtho704

For fixed k and a, it suffices to represent the negative of the exponent
vector of a modulo k by a subset of the vectors of distinct shifted primes.
The obstacle is prescribing this particular class rather than finding a
nonempty zero sum. The argument below gives a general character criterion.

For a sequence of N elements of a group of exponent dividing k, put
D at least k times one plus the logarithm of the group order. At least
2^(N-D) subsets sum to zero, by applying the Davenport bound also to the
sequence with signs reversed on a zero sum. If -v is missing, Fourier
inversion of the difference of the zero and -v fibers then gives a
character nontrivial at v which detects only O_k(D+1) sequence elements.

H1 follows from the uniform comparison of S. D. Hughes, Two-point Chowla
and multiplicative functions at shifted primes, arXiv:2612.15815v1,
Theorem 3 (preprint). Take slope and shift 1, eta = 1/4, w = (log X)^B
for a sufficiently large fixed positive integer B, and Y = floor(X/(log X)^3).
Compare the Y-smooth indicator and its product with f. Both are bounded
multiplicative functions. Subtract and take real parts. The prime sum
difference is at most 2 A (Y+1) log X. The model has weight at least 1
on sifted predecessors, and each smooth exception costs at least a fixed
positive constant depending only on k (k = 1 is trivial). Thus the number
of smooth exceptions is O_k(X/(log X)^(1/4) + A (Y+1) log X). The number
of nonsmooth integers up to X is at most the sum of pi(X/d) over positive
d ≤ X/Y, hence O(X log log X / log X) by Chebyshev. These bounds are
uniform in f. The required H1 follows for sufficiently large X.

H2 is the elementary lower sieve for (n-1)(a*n-1). The identical statement
occurs as H3 in our reduction of A334339. A direct proof uses odd truncation
of inclusion-exclusion at 2 ceil(log log X) + 1, complete periods for the
error terms and Mertens' second theorem for the products.

We keep both analytic hypotheses explicit. Applying them simultaneously
to the two arguments n and a*n rules out a character detecting only few
smooth shifts. All coordinates needed lie in [0,Y], so D is O_k(Y+1).
The stronger conclusion in correct lets a and the forbidden modulus b vary
independently and gives a squarefree witness.
-/

namespace OMA.R_oeis_a334353_R1
section

open Finset Real
open scoped Classical

/-! A finite character criterion for prescribing a subset sum.

The covering lemma and the ensuing zero-subset argument are adapted from
the proof of the van Emde Boas–Kruyswijk–Meshulam bound in the following file.
We use a slightly weaker threshold so that a single thinning stage suffices. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos1057.erdos_1057.variants.agp_infinite.R1.H1.lean#L11-L169 (via LTS Wiki)

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem thin (f : ℕ → α → β) (R : Finset β) (hR : R.Nonempty)
    {e : ℕ} (he : 0 < e) (hc : R.card≤e) (hf : ∀ i x, f i x∈R)
    (U : Finset ℕ) (S : Finset α) : ∃ w : ℕ → β, (∀ i, w i∈R) ∧
    ((S.filter fun x => ∀ j∈U, f j x ≠ w j)).card ≤ S.card-U.card ∧
    (((S.filter fun x => ∀ j∈U, f j x ≠ w j)).card:ℝ) ≤ S.card * exp (-(U.card:ℝ)/e) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := hR
    exact ⟨fun _ => y,fun _ => hy,by simp,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨w,hw,hlin,hexp⟩ := ih
    let A := (S.filter fun x => ∀ j∈U, f j x ≠ w j)
    let fiber (y : β) := A.filter fun x => f i x=y
    obtain ⟨y,hy,hm⟩ := exists_max_image R (fun b => (fiber b).card) hR
    have hsum : ∑ b∈R,(fiber b).card = A.card := by
      dsimp only [fiber]
      exact sum_card_fiberwise_eq_card_filter .. |>.trans (by rw [filter_eq_self.mpr (fun x _ => hf i x)])
    have hmul : A.card ≤ e*(fiber y).card := calc
      A.card = ∑ b∈R,(fiber b).card := hsum.symm
      _ ≤ ∑ _b∈R,(fiber y).card := sum_le_sum hm
      _ ≤ e*(fiber y).card := by simpa using Nat.mul_le_mul_right (fiber y).card hc
    let w' := Function.update w i y
    have eq : (S.filter fun x => ∀ j∈insert i U, f j x ≠ w' j) = A \ fiber y := by
      ext x
      simp only [mem_filter,Finset.forall_mem_insert,mem_sdiff,A,fiber]
      have H : (∀ j∈U,f j x ≠ w' j) ↔ (∀ j∈U,f j x ≠ w j) := by
        apply forall_congr'; intro j; apply forall_congr'; intro hj
        rw [show w' j=w j from Function.update_of_ne (show j ≠ i from fun E => hi (E ▸ hj)) ..]
      rw [H,show w' i=y from Function.update_self ..]
      tauto
    have hsize := card_sdiff_of_subset (filter_subset (fun x => f i x=y) A)
    have hle := card_le_card (filter_subset (fun x => f i x=y) A)
    change _ = A.card-(fiber y).card at hsize
    change (fiber y).card≤A.card at hle
    have hr : (0:ℝ)<e := by exact_mod_cast he
    refine ⟨w',fun j => by by_cases h : j=i <;> simp [w',h,hw,hy],?_,?_⟩
    · rw [eq,hsize,card_insert_of_notMem hi]
      change A.card ≤ _ at hlin
      by_cases h : (fiber y).card=0
      · have hzero : A.card=0 := by simpa only [h,mul_zero,Nat.le_zero] using hmul
        simp [hzero]
      · omega
    · rw [eq,hsize,Nat.cast_sub hle,card_insert_of_notMem hi,Nat.cast_add_one]
      have hreal : (A.card:ℝ) ≤ (e:ℝ)*(fiber y).card := by exact_mod_cast hmul
      have hfrac := (div_le_iff₀ hr).mpr (mul_comm (e:ℝ) _ ▸ hreal)
      have hfac := Real.add_one_le_exp (-(1:ℝ)/e)
      calc (A.card:ℝ)-(fiber y).card ≤ (A.card:ℝ)*(1-1/e) := by rw [mul_sub,mul_one,mul_one_div]; linarith
           _ ≤ (A.card:ℝ)*exp (-1/e) := mul_le_mul_of_nonneg_left (by simpa only [neg_div,sub_eq_add_neg,add_comm] using hfac) (by positivity)
           _ ≤ ((S.card:ℝ)*exp (-(U.card:ℝ)/e))*exp (-1/e) := mul_le_mul_of_nonneg_right hexp (exp_pos _).le
           _ = (S.card:ℝ)*exp (-((U.card:ℝ)+1)/e) := by rw [mul_assoc,←exp_add]; congr 2; ring
end

section
variable {G : Type} [AddCommGroup G]

lemma char_sum (ψ : AddChar G ℂ) (g : ℕ → G) (I : Finset ℕ) :
    ∏ i ∈ I, ψ (g i) = ψ (∑ i ∈ I, g i) := by
  induction I using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,AddChar.map_add_eq_mul]

lemma zero_subset [Fintype G] {k : ℕ} (hk : 0 < k) (hexp : ∀ x : G, k • x = 0)
    (T : Finset ℕ) (g : ℕ → G)
    (hT : (k:ℝ) * (1 + log (Fintype.card G)) ≤ T.card) :
    ∃ I ⊆ T, I.Nonempty ∧ ∑ i ∈ I, g i = 0 := by
  classical
  let R := Polynomial.nthRootsFinset k (1:ℂ)
  have hR : R.Nonempty := ⟨1,(Polynomial.mem_nthRootsFinset hk _).mpr (one_pow _)⟩
  have hcard : R.card ≤ k :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots k 1)
  let f (i : ℕ) (ψ : AddChar G ℂ) := ψ (g i)
  have hf (i : ℕ) (ψ : AddChar G ℂ) : f i ψ ∈ R := by
    apply (Polynomial.mem_nthRootsFinset hk _).mpr
    change (ψ (g i)) ^ k = 1
    rw [← AddChar.map_nsmul_eq_pow,hexp,AddChar.map_zero_eq_one]
  obtain ⟨w,hw,_,hcount⟩ := thin f R hR hk hcard hf T univ
  have hzero : (univ.filter fun ψ => ∀ i∈T, f i ψ ≠ w i) = ∅ := by
    rw [card_univ,AddChar.card_eq] at hcount
    have hn : (0:ℝ) < Fintype.card G := by positivity
    have hstep : -(T.card:ℝ) / k < -log (Fintype.card G) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [show (0:ℝ) < k by positivity]
    have hstrict := hcount.trans_lt (mul_lt_mul_of_pos_left (exp_lt_exp.mpr hstep) hn)
    rw [exp_neg,exp_log hn,mul_inv_cancel₀ hn.ne'] at hstrict
    exact card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hstrict))
  have hnz (i : ℕ) : w i ≠ 0 := by
    have eq := (Polynomial.mem_nthRootsFinset hk _).mp (hw i)
    rintro hz
    simp [hz,zero_pow hk.ne'] at eq
  let b (i : ℕ) := -(w i)⁻¹
  have kill (ψ : AddChar G ℂ) : ∏ i∈T,(1+b i*f i ψ)=0 := by
    have hnot : ψ ∉ (univ.filter fun ψ => ∀ i∈T, f i ψ ≠ w i) := by simp [hzero]
    simp only [mem_filter,mem_univ,true_and,not_forall,not_not] at hnot
    obtain ⟨i,hi,equal⟩ := hnot
    exact prod_eq_zero hi (by simp [b,equal,hnz i])
  by_contra! hfree
  have orth (I : Finset ℕ) (hI : I∈T.powerset) :
      (∑ ψ : AddChar G ℂ, ∏ i∈I,(b i*f i ψ)) = if I=∅ then (Fintype.card G:ℂ) else 0 := by
    by_cases hi : I=∅
    · simp [hi,AddChar.card_eq]
    · have hg := hfree I (mem_powerset.mp hI) (nonempty_iff_ne_empty.mpr hi)
      have H (ψ : AddChar G ℂ) : (∏ i∈I,f i ψ) = ψ (∑ i∈I,g i) :=
        char_sum ψ g I
      simp_rw [prod_mul_distrib,H]
      rw [←mul_sum,AddChar.sum_apply_eq_ite,if_neg hg,if_neg hi,mul_zero]
  have hall : (∑ ψ : AddChar G ℂ, ∏ i∈T,(1+b i*f i ψ)) = (Fintype.card G:ℂ) := by
    simp_rw [prod_one_add]
    rw [sum_comm,sum_congr rfl orth]
    simp
  simp only [kill,sum_const_zero] at hall
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hall.symm

end
end

section
open Finset Real
open scoped Classical symmDiff
variable {G : Type} [AddCommGroup G]

lemma flip_sum (g : ℕ → G) (I J : Finset ℕ) :
    (∑ i ∈ I ∆ J, g i) = (∑ i ∈ I, g i) +
      ∑ i ∈ J, if i ∈ I then -g i else g i := by
  classical
  have extSum (A : Finset ℕ) (hA : A ⊆ I ∪ J) (f : ℕ → G) :
      (∑ i ∈ A, f i) = ∑ i ∈ I ∪ J, if i ∈ A then f i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hA]
  have hs : I ∆ J ⊆ I ∪ J := by intro x; simp only [mem_symmDiff,mem_union]; tauto
  rw [extSum _ hs,extSum I subset_union_left,extSum J subset_union_right,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [mem_symmDiff,hi,hj]

/-- If D terms always suffice for one zero sum, each extra term doubles
a guaranteed count of zero sums. The two branches at the deleted index use
the original sequence and the one with signs reversed on a zero sum. -/
lemma many_zero {D : ℕ}
    (bound : ∀ (T : Finset ℕ) (g : ℕ → G), D ≤ T.card →
       ∃ I ⊆ T, I.Nonempty ∧ ∑ i ∈ I, g i = 0)
    (T : Finset ℕ) (g : ℕ → G) :
    2^T.card ≤ 2^D * (T.powerset.filter fun I => ∑ i ∈ I, g i = 0).card := by
  classical
  induction T using Finset.strongInductionOn generalizing g with
  | _ T ih =>
    let S := T.powerset.filter fun I => ∑ i ∈ I, g i = 0
    by_cases hsmall : T.card ≤ D
    · have hpos : 0 < S.card := card_pos.mpr ⟨∅,by simp [S]⟩
      exact (Nat.pow_le_pow_right (by decide : 0<2) hsmall).trans (Nat.le_mul_of_pos_right _ hpos)
    obtain ⟨I,hIT,⟨i,hi⟩,hz⟩ := bound T g (by omega)
    have hiT := hIT hi
    let U := T.erase i
    let g' := fun j => if j ∈ I then -g j else g j
    have hU : U ⊂ T := erase_ssubset hiT
    have hsub : (U.powerset.filter fun J => ∑ j ∈ J, g j = 0) ⊆ (S.filter (i ∉ ·)) := by
      intro J hJ
      obtain ⟨hj,hzj⟩ := mem_filter.mp hJ
      have hju := mem_powerset.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hju.trans hU.1),hzj⟩,
        fun h => notMem_erase i T (hju h)⟩
    have hu : (U.powerset.filter fun J => ∑ j ∈ J, g' j = 0).card ≤
        (S.filter (i ∈ ·)).card := by
      apply card_le_card_of_injOn (fun J => I ∆ J)
      · intro J hJ
        obtain ⟨hj,hzj⟩ := mem_filter.mp hJ
        have hju := mem_powerset.mp hj
        have hsub' : I ∆ J ⊆ T := by
          intro l hl
          exact (mem_symmDiff.mp hl).elim (fun h => hIT h.1) (fun h => hU.1 (hju h.1))
        have hsum : ∑ l ∈ I ∆ J, g l = 0 := by
          rw [flip_sum,hz,zero_add]
          exact hzj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hsub',hsum⟩,
          mem_symmDiff.mpr (Or.inl ⟨hi,fun h => notMem_erase i T (hju h)⟩)⟩
      · intro J _ K _ h
        simpa using congrArg (fun A => I ∆ A) h
    have h1 := (ih U hU g').trans (Nat.mul_le_mul_left _ hu)
    have h2 := (ih U hU g).trans (Nat.mul_le_mul_left _ (card_le_card hsub))
    have hh := add_le_add h1 h2
    rw [← Nat.mul_add,card_filter_add_card_filter_not,← Nat.mul_two,← pow_succ] at hh
    have he : U.card+1=T.card := card_erase_add_one hiT
    rw [he] at hh
    exact hh

end

section

open Finset Real
open scoped Classical

lemma root_gap {k : ℕ} (hk : 0 < k) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z : ℂ, z^k = 1 → z ≠ 1 → ‖1+z‖ ≤ 2*r := by
  let R := Polynomial.nthRootsFinset k (1:ℂ)
  let f (z : ℂ) := if z=1 then (0:ℝ) else ‖1+z‖ / 2
  have hn : R.Nonempty := ⟨1,(Polynomial.mem_nthRootsFinset hk _).mpr (one_pow _)⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image R f hn
  have bounds (z : ℂ) (hz : z ∈ R) : 0 ≤ f z ∧ f z < 1 := by
    dsimp [f]
    split_ifs with he
    · norm_num
    refine ⟨by positivity,?_⟩
    have hu := Complex.norm_eq_one_of_pow_eq_one
      ((Polynomial.mem_nthRootsFinset hk _).mp hz) hk.ne'
    have hi : 0 < ‖1-z‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))) _
    have hid : ‖1+z‖^2 + ‖1-z‖^2 = 2 + 2*‖z‖^2 := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
        Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
      ring
    rw [hu] at hid
    nlinarith
  refine ⟨f y,(bounds y hy).1,(bounds y hy).2,?_⟩
  intro z hz hne
  have h := hmax z ((Polynomial.mem_nthRootsFinset hk _).mpr hz)
  rw [show f z = ‖1+z‖/2 by simp [f,hne]] at h
  linarith

variable {G : Type} [AddCommGroup G]

lemma decay {k : ℕ} (hexp : ∀ x : G, k • x = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (gap : ∀ z : ℂ, z^k = 1 → z ≠ 1 → ‖1+z‖ ≤ 2*r)
    {L D : ℕ} (hL : r^L < 1/2) (T : Finset ℕ) (g : ℕ → G)
    (ψ : AddChar G ℂ) (hs : L*(D+2) ≤ (T.filter fun i => ψ (g i) ≠ 1).card) :
    2^D * ‖∏ i ∈ T, (1+ψ (g i))‖ ≤ (2:ℝ)^T.card / 4 := by
  let U := T.filter fun i => ψ (g i) ≠ 1
  have hu : ‖∏ i ∈ T, (1+ψ (g i))‖ ≤ (2:ℝ)^T.card * r^U.card := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i ∈ T, ((2:ℝ) * (if ψ (g i) ≠ 1 then r else 1)) := by
        refine prod_le_prod (fun i _ => norm_nonneg _) ?_
        intro i _
        by_cases hz : ψ (g i) = 1
        · simp [hz,show (1:ℂ)+1=2 by norm_num]
        · rw [if_pos hz]
          apply gap _ _ hz
          rw [← AddChar.map_nsmul_eq_pow, hexp, AddChar.map_zero_eq_one]
      _ = _ := by
        rw [prod_mul_distrib,prod_const,prod_ite,prod_const,prod_const,one_pow,mul_one]
  have hp : r^U.card ≤ (1/2:ℝ)^(D+2) := by
    calc
      _ ≤ r^(L*(D+2)) := pow_le_pow_of_le_one hr hr'.le hs
      _ = (r^L)^(D+2) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hL.le _
  calc
    _ ≤ (2:ℝ)^D * ((2:ℝ)^T.card * (1/2:ℝ)^(D+2)) := by
      exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hp (by positivity))) (by positivity)
    _ = _ := by rw [pow_add,div_pow,one_pow]; field_simp; ring

end

section

open Finset Real
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- If the target -a is absent, taking the difference of its fiber and
the zero fiber leaves exactly the zero fiber in Fourier inversion. -/
lemma missing_identity (T : Finset ℕ) (g : ℕ → G) (a : G)
    (hmiss : ∀ I ⊆ T, a + ∑ i ∈ I, g i ≠ 0) :
    (∑ ψ : AddChar G ℂ, (1-ψ a) * ∏ i ∈ T, (1+ψ (g i))) =
    (Fintype.card G : ℂ) * ((T.powerset.filter fun I => ∑ i ∈ I, g i = 0).card : ℂ) := by
  simp_rw [prod_one_add,mul_sum]
  rw [sum_comm]
  have hinner (I : Finset ℕ) (hI : I ∈ T.powerset) :
      (∑ ψ : AddChar G ℂ, (1-ψ a) * ∏ i ∈ I, ψ (g i)) =
      if ∑ i ∈ I, g i = 0 then (Fintype.card G : ℂ) else 0 := by
    simp_rw [char_sum,sub_mul,one_mul,← AddChar.map_add_eq_mul]
    rw [sum_sub_distrib,AddChar.sum_apply_eq_ite,AddChar.sum_apply_eq_ite,
      if_neg (hmiss I (mem_powerset.mp hI)),sub_zero]
  rw [sum_congr rfl hinner,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

/-- A uniform linear bound in the logarithm of the group order. A missing
target forces a character with few nontrivial values on the sequence. -/
theorem prescribed {k : ℕ} (hk : 0 < k) :
    ∃ L : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, k • x = 0) → ∀ (D : ℕ), (k:ℝ)*(1+log (Fintype.card G)) ≤ D →
      ∀ (T : Finset ℕ) (g : ℕ → G) (a : G),
      (∀ ψ : AddChar G ℂ, ψ a ≠ 1 →
        L*(D+2) ≤ (T.filter fun i => ψ (g i) ≠ 1).card) →
      ∃ I ⊆ T, a + ∑ i ∈ I, g i = 0 := by
  obtain ⟨r,hr,hr',hgap⟩ := root_gap hk
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) hr'
  refine ⟨L,?_⟩
  intro G hG hfin hexp D hD T g a hs
  by_contra! hmiss
  let S := T.powerset.filter fun I => ∑ i ∈ I, g i = 0
  have hmany : (2:ℝ)^T.card ≤ 2^D * S.card := by
    have hm := many_zero (D:=D)
      (fun U f h => zero_subset hk hexp U f (hD.trans (by exact_mod_cast h))) T g
    exact_mod_cast hm
  let F := fun ψ : AddChar G ℂ => (1-ψ a) * ∏ i ∈ T, (1+ψ (g i))
  have hb (ψ : AddChar G ℂ) : 2^D * ‖F ψ‖ ≤ (2:ℝ)^T.card / 2 := by
    by_cases hψ : ψ a = 1
    · simp [F,hψ]
      positivity
    have hdec := decay hexp hr hr' hgap hL T g ψ (hs ψ hψ)
    have htriangle : ‖1-ψ a‖ ≤ 2 := by
      simpa using (norm_sub_le (1:ℂ) (ψ a)).trans
        (by rw [norm_one,AddChar.norm_apply]; norm_num : ‖(1:ℂ)‖+‖ψ a‖ ≤ 2)
    dsimp [F]
    rw [norm_mul,mul_left_comm]
    exact (mul_le_mul htriangle hdec (by positivity) (by norm_num)).trans_eq (by ring)
  have hsum : 2^D * ‖∑ ψ, F ψ‖ ≤ (Fintype.card G:ℝ) * (2^T.card / 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)) ?_
    rw [mul_sum]
    refine (sum_le_sum (fun ψ _ => hb ψ)).trans_eq ?_
    rw [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul]
  have he : ∑ ψ, F ψ = (Fintype.card G:ℂ) * S.card := missing_identity T g a hmiss
  rw [he,norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_left_comm] at hsum
  have hc : 0 < (Fintype.card G:ℝ) := by positivity
  have hf := (mul_le_mul_iff_right₀ hc).mp hsum
  linarith [show (0:ℝ) < 2^T.card by positivity]

end

section
open ArithmeticFunction Finset Filter
open scoped Classical

/-- A consequence of the shifted-prime comparison, uniform in the multiplicative
function. Only a sparse family of exceptions among smooth shifts is allowed.
The threshold Y must be common to all the characters at that X. -/
def H1 : Prop :=
  ∀ k A : ℕ, 0 < k → ∃ B : ℕ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
    ∃ Y : ℕ, A ≤ Y ∧ ∀ f : ℕ → ℂ,
      (∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x * f y) →
      (∀ x : ℕ, 0 < x → f x ^ k = 1) →
      (((Icc 2 X).filter fun p => p.Prime ∧ (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧
        f (p+1) ≠ 1).card ≤ A*(Y+1)) →
      (((Icc 2 X).filter fun n => f n ≠ 1 ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1).card : ℝ)
        ≤ (X : ℝ) / (Real.log (Real.log X))^3

/-- A lower bound for a two-form sieve with polylogarithmic cutoff. -/
def H2 : Prop :=
  ∀ B a : ℕ, 0 < B → 0 < a → ∀ᶠ X : ℕ in atTop,
    2 * ((X : ℝ) / (Real.log (Real.log X))^3) <
      (((Icc 2 X).filter fun n => a*n ≤ X ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1 ∧ ¬ p ∣ a*n-1).card : ℝ)

lemma detected (h1 : H1) (h2 : H2) (k A a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    ∃ X Y : ℕ, A ≤ Y ∧ ∀ f : ℕ → ℂ,
      (∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x * f y) →
      (∀ x : ℕ, 0 < x → f x ^ k = 1) →
      f a ≠ 1 → A*(Y+1) < ((Icc 2 X).filter fun p => p.Prime ∧
        (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ f (p+1) ≠ 1).card := by
  obtain ⟨B,hB,hshift⟩ := h1 k A hk
  obtain ⟨X,⟨Y,hY,htransfer⟩,hlarge⟩ := (hshift.and (h2 B a hB ha)).exists
  refine ⟨X,Y,hY,?_⟩
  intro f hm he hne
  by_contra! hcount
  have hsmall := htransfer f hm he hcount
  let E := (Icc 2 X).filter fun n => f n ≠ 1 ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1
  let S := (Icc 2 X).filter fun n => a*n ≤ X ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log X)^B → ¬ p ∣ n-1 ∧ ¬ p ∣ a*n-1
  change (E.card : ℝ) ≤ _ at hsmall
  change _ < (S.card : ℝ) at hlarge
  have hmap : ∀ n ∈ S \ E, a*n ∈ E := by
    intro n hn
    obtain ⟨hs, he⟩ := mem_sdiff.mp hn
    obtain ⟨hnx, hx, hd⟩ := mem_filter.mp hs
    have hlow := (mem_Icc.mp hnx).1
    have hz : f n = 1 := by
      by_contra h
      exact he (mem_filter.mpr ⟨hnx, h, fun p hpr ht => (hd p hpr ht).1⟩)
    have hlt : n ≤ a*n := Nat.le_mul_of_pos_left _ ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow.trans hlt, hx⟩, ?_,
      fun p hpr ht => (hd p hpr ht).2⟩
    rwa [hm a n ha (by omega), hz, mul_one]
  have hcard : (S \ E).card ≤ E.card :=
    card_le_card_of_injOn (fun n => a*n) (fun n hn => hmap n hn)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h)
  have hh : S.card ≤ E.card + E.card := by
    have hsub : S ⊆ (S \ E) ∪ E := by
      intro n hn
      by_cases h : n ∈ E
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hn, h⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hcard _))
  have hh' : (S.card : ℝ) ≤ (E.card : ℝ) + E.card := by exact_mod_cast hh
  linarith

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

/-- Record the coordinates through Y, and check that all higher ones vanish. -/
lemma power_of_smooth {k Y n : ℕ} (hn : 0 < n)
    (hs : ∀ q ∈ n.primeFactors, q ≤ Y)
    (hv : (fun q : Fin (Y+1) => (n.factorization q.val : ZMod k)) = 0) :
    ∃ c : ℕ, n = c^k := by
  refine ⟨∏ p ∈ n.factorization.support, p^(n.factorization p / k), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.factorization.support, p^(n.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hn.ne').symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpy : p ≤ Y := hs p (by rwa [Nat.support_factorization] at hp)
      have hd := (ZMod.natCast_eq_zero_iff _ k).mp
        (show (n.factorization p : ZMod k) = 0 from congrFun hv ⟨p, Nat.lt_succ_of_le hpy⟩)
      rw [← pow_mul, Nat.div_mul_cancel hd]

lemma product_data {k Y b : ℕ} (hb : 0 < b)
    (v : ℕ → Fin (Y+1) → ZMod k)
    (hv : ∀ x y, 0 < x → 0 < y → v (x*y) = v x + v y)
    (hv1 : v 1 = 0)
    (I : Finset ℕ)
    (hi : ∀ p ∈ I, p.Prime ∧ (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ b < p) :
    let n := ∏ p ∈ I, p
    0 < n ∧ Squarefree n ∧ n.Coprime b ∧
     (∀ q ∈ (sigma 1 n).primeFactors, q ≤ Y) ∧
     v (sigma 1 n) = ∑ p ∈ I, v (p+1) := by
  induction I using Finset.induction_on with
  | empty =>
    simp [sigma_apply,hv1]
  | @insert p I hp ih =>
    obtain ⟨pp,ps,pb⟩ := hi p (mem_insert_self ..)
    have hi' := fun r (hr : r ∈ I) => hi r (mem_insert_of_mem hr)
    obtain ⟨hn,sn,cn,sm,ev⟩ := ih hi'
    let n := ∏ r ∈ I, r
    have hpn : p.Coprime n := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pp (hi' q hq).1).mpr (fun h => hp (h ▸ hq))
    have hpb : p.Coprime b := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb pb)
    rw [prod_insert hp,sum_insert hp]
    refine ⟨Nat.mul_pos pp.pos hn,(Nat.squarefree_mul hpn).mpr ⟨pp.squarefree,sn⟩,
      hpb.mul_left cn,?_⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime hpn,sigma_prime pp]
    have hsn := sigma_pos 1 n hn.ne'
    constructor
    · intro q hq
      rw [Nat.primeFactors_mul (Nat.succ_ne_zero p) hsn.ne'] at hq
      exact (mem_union.mp hq).elim (ps q) (sm q)
    · rw [hv _ _ (Nat.succ_pos _) hsn,ev]

end

section
open ArithmeticFunction Finset Filter
open scoped Classical

lemma dimension_cost (k Y : ℕ) [NeZero k] :
    (k:ℝ)*(1+Real.log (Fintype.card (Fin (Y+1) → ZMod k))) ≤
      (((k+k*k)*(Y+1):ℕ):ℝ) := by
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow, Real.log_pow]
  push_cast
  have hl := Real.log_le_sub_one_of_pos hk
  have ht := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (k:ℝ)*((Y:ℝ)+1) by positivity)
  nlinarith [mul_nonneg hk.le (Nat.cast_nonneg (α:=ℝ) Y)]

lemma remove_small (X Y b A D L : ℕ) (f : ℕ → ℂ)
    (h : A*(Y+1) < ((Icc 2 X).filter fun p => p.Prime ∧
      (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ f (p+1) ≠ 1).card)
    (hcost : L*(D+2)+(b+1) ≤ A*(Y+1)) :
    L*(D+2) ≤ (((Icc 2 X).filter fun p => p.Prime ∧
      (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ b < p).filter fun p => f (p+1) ≠ 1).card := by
  let P := (Icc 2 X).filter fun p => p.Prime ∧
      (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ f (p+1) ≠ 1
  let T := (Icc 2 X).filter fun p => p.Prime ∧
      (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ b < p
  let U := T.filter fun p => f (p+1) ≠ 1
  have hs : P ⊆ U ∪ range (b+1) := by
    intro p hp
    obtain ⟨hx,pp,hy,hf⟩ := mem_filter.mp hp
    by_cases hbp : b < p
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,pp,hy,hbp⟩,hf⟩))
    · exact mem_union.mpr (.inr (mem_range.mpr (by omega)))
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hh
  change A*(Y+1) < P.card at h
  change _ ≤ U.card
  omega

/-- A stronger statement with the prescribed multiplier independent of the
set of primes to avoid, and a squarefree correcting factor. -/
theorem correct (h1 : H1) (h2 : H2) (k a b : ℕ)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    ∃ n t : ℕ, 0 < n ∧ Squarefree n ∧ n.Coprime b ∧ a * sigma 1 n = t^k := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨L,hL⟩ := prescribed hk
  let A := a + b + 1 + L*(k+k*k+2)
  obtain ⟨X,Y,hY,hd⟩ := detected h1 h2 k A a hk ha
  let G := Fin (Y+1) → ZMod k
  let v : ℕ → G := fun n p => n.factorization p.val
  let T := (Icc 2 X).filter fun p => p.Prime ∧
    (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ b < p
  let D := (k+k*k)*(Y+1)
  have hc : L*(D+2)+(b+1) ≤ A*(Y+1) := by
    dsimp [A,D]
    nlinarith [Nat.zero_le (a*Y),Nat.zero_le (b*Y),Nat.zero_le (L*Y)]
  have hexp (x : G) : k • x = 0 := by
    funext p
    simp [nsmul_eq_mul]
  have vmul (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : v (x*y) = v x + v y := by
    funext p
    simp [v,G,Nat.factorization_mul hx.ne' hy.ne']
  have hv1 : v 1 = 0 := by funext p; simp [v,G]
  have active (ψ : AddChar G ℂ) (hψ : ψ (v a) ≠ 1) :
      L*(D+2) ≤ (T.filter fun p => ψ (v (p+1)) ≠ 1).card := by
    refine remove_small X Y b A D L (fun n => ψ (v n)) (hd (fun n => ψ (v n)) ?_ ?_ hψ) hc
    · intro x y hx hy
      rw [vmul x y hx hy,AddChar.map_add_eq_mul]
    · intro x _
      rw [← AddChar.map_nsmul_eq_pow,hexp,AddChar.map_zero_eq_one]
  obtain ⟨I,hIT,hzero⟩ := hL G hexp D (dimension_cost k Y) T (fun p => v (p+1)) (v a) active
  have hi : ∀ p ∈ I, p.Prime ∧ (∀ q ∈ (p+1).primeFactors, q ≤ Y) ∧ b < p :=
    fun p hp => (mem_filter.mp (hIT hp)).2
  let n := ∏ p ∈ I, p
  obtain ⟨hn,sn,cn,hs,ev⟩ := product_data hb v vmul hv1 I hi
  have hsn := sigma_pos 1 n hn.ne'
  have smooth : ∀ q ∈ (a * sigma 1 n).primeFactors, q ≤ Y := by
    intro q hq
    rw [Nat.primeFactors_mul ha.ne' hsn.ne'] at hq
    rcases mem_union.mp hq with hqa | hqn
    · have := Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors hqa)
      dsimp [A] at hY
      omega
    · exact hs q hqn
  have hv : v (a * sigma 1 n) = 0 := by rw [vmul _ _ ha hsn,ev,hzero]
  obtain ⟨t,ht⟩ := power_of_smooth (k:=k) (Nat.mul_pos ha hsn) smooth hv
  exact ⟨n,t,hn,sn,cn,ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334353.main := by
  intro h1 h2 k m hk hm
  obtain ⟨n,t,hn,_,cn,ht⟩ := correct h1 h2 k (sigma 1 m) m hk (sigma_pos 1 m hm.ne') hm
  refine ⟨n,hn,cn,t,?_⟩
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime cn.symm,ht]

end
end OMA.R_oeis_a334353_R1
