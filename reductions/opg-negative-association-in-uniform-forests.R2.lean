import OMAStatements.S_opg_negative_association_in_uniform_forests
import Mathlib

/-
Negative correlation in uniform unrooted forests.
Reduction to two restricted crossing estimates after eliminating incident
pairs and every pair certified by either translated discriminant.

The method of optional vertex marks is due to Chen, Zhan, Wang and Tang
(Zenodo 23181238) and Schubr (Zenodo 24404885). We use a full matrix
of marks and a direct update at each edge. For a forest F, K records
membership in the same tree. Summing det(I + K X) over all forests
gives a nonvanishing polynomial on the matrix upper half-plane.
Evaluating two rank-one directions gives a universal four-thirds bound.
Translating by a real Hermitian matrix gives the sharper discriminant.

The leaf conditions concern connectivity on the graph with both edges
removed. For the two open estimates, see H1 and H2. All of matrix_bound,
sharp_forest_bound, incident_uniform and four_thirds are unconditional.
-/

namespace OMA.R_opg_negative_association_in_uniform_forests_R2

open Matrix Finset SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
open scoped Classical ComplexOrder
open Filter Topology

/- The background is the edge set after deleting ab and cd. Z counts its forests.
The residual condition is strict failure of the sufficient discriminant test.
The cross terms count the two possible pairings of disjoint connections.
The remaining bound is on the covariance of ordinary connectivity events. -/

/-- At most one of the two pairings is realizable. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Sym2 V)),
  (∀ e ∈ L, ¬ e.IsDiag) →
  ∀ a b c d : V, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
  s(a,b) ∉ L → s(c,d) ∉ L →
  let Z := fun (P : SimpleGraph V → Prop) => ∑ F ∈ L.powerset,
    (if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ _e ∈ F, (1 : ℝ) else 0) *
      if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0
  let z := Z (fun _ => True)
  let r := fun i j => Z (fun G => ¬G.Reachable i j)
  let hit := fun (G : SimpleGraph V) i k l =>
    ¬G.Reachable k l ∧ (G.Reachable i k ∨ G.Reachable i l)
  let one := fun i j k l => Z (fun G => hit G i k l ∧ ¬hit G j k l)
  let residual := fun i j k l =>
    let u := Z (fun G => hit G i k l ∧ hit G j k l)
    let x := one i j k l
    let y := one j i k l
    r i j*u^2 < (z-r i j)*((x+y)*u+x*y)
  let cross := fun i j => Z (fun G => ¬G.Reachable a b ∧ G.Reachable a i ∧ G.Reachable b j)
  residual a b c d → residual c d a b →
  (cross c d = 0 ∨ cross d c = 0) →
  z * Z (fun G => G.Reachable a b ∧ G.Reachable c d) ≤
    (z-r a b)*(z-r c d) + z * (cross c d + cross d c)

/-- Both disjoint pairings are realizable. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Sym2 V)),
  (∀ e ∈ L, ¬ e.IsDiag) →
  ∀ a b c d : V, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
  s(a,b) ∉ L → s(c,d) ∉ L →
  let Z := fun (P : SimpleGraph V → Prop) => ∑ F ∈ L.powerset,
    (if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ _e ∈ F, (1 : ℝ) else 0) *
      if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0
  let z := Z (fun _ => True)
  let r := fun i j => Z (fun G => ¬G.Reachable i j)
  let hit := fun (G : SimpleGraph V) i k l =>
    ¬G.Reachable k l ∧ (G.Reachable i k ∨ G.Reachable i l)
  let one := fun i j k l => Z (fun G => hit G i k l ∧ ¬hit G j k l)
  let residual := fun i j k l =>
    let u := Z (fun G => hit G i k l ∧ hit G j k l)
    let x := one i j k l
    let y := one j i k l
    r i j*u^2 < (z-r i j)*((x+y)*u+x*y)
  let cross := fun i j => Z (fun G => ¬G.Reachable a b ∧ G.Reachable a i ∧ G.Reachable b j)
  residual a b c d → residual c d a b →
  0 < cross c d → 0 < cross d c →
  z * Z (fun G => G.Reachable a b ∧ G.Reachable c d) ≤
    (z-r a b)*(z-r c d) + z * (cross c d + cross d c)

variable {V : Type} [Fintype V] [DecidableEq V]

lemma quadratic_strip (a b c : ℂ) (w : ℝ) (hw : 0 ≤ w)
    (h : ∀ z : ℂ, 0 ≤ z.im → a + b*z + c*z^2 ≠ 0) :
    a - w*c ≠ 0 := by
  intro bad
  have ha : a ≠ 0 := by simpa using h 0 (by simp)
  have eq : a = w*c := sub_eq_zero.mp bad
  have hc : c ≠ 0 := by rintro rfl; simp_all
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((b/c)^2 - 4*(w:ℂ)) (by decide : 0 < 2)
  let r := (-b/c+s)/2
  let t := (-b/c-s)/2
  have prod : r*t = w := by
    dsimp [r,t]
    linear_combination -hs/4
  have lin : b = -c*(r+t) := by dsimp [r,t]; field_simp; ring
  have hr : r.im < 0 := by
    by_contra! hn
    apply h r hn
    rw [eq,lin,← prod]
    ring
  have ht : t.im < 0 := by
    by_contra! hn
    apply h t hn
    rw [eq,lin,← prod]
    ring
  have hz : r ≠ 0 := fun hr0 => by simp [hr0] at hr
  have tt : t = (w:ℂ) / r := (eq_div_iff hz).mpr (by rw [mul_comm, prod])
  rw [tt,Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,zero_sub] at ht
  exact (not_lt_of_ge (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hw hr.le) (Complex.normSq_pos.mpr hz).le))) ht

lemma herm_re {U : Type} [Fintype U] (K : Matrix U U ℂ) (hK : K.IsHermitian) (v : U → ℂ) :
    (star v ⬝ᵥ K *ᵥ v).im = 0 := by
  have e : star v ⬝ᵥ K *ᵥ v = star (star v ⬝ᵥ K *ᵥ v) := by
    calc
      _ = star (star (K *ᵥ v) ⬝ᵥ v) := star_dotProduct v _
      _ = _ := by rw [star_mulVec,hK.eq,dotProduct_mulVec]
  have k := congrArg Complex.im e
  rw [← starRingEnd_apply (R := ℂ),Complex.conj_im] at k
  exact eq_zero_of_neg_eq k.symm

lemma affine_no_root (A B : ℂ) (h : ∀ z : ℂ, 0 ≤ z.im → A + B*z ≠ 0) :
    0 ≤ A.im * B.re - A.re * B.im := by
  by_cases hb : B = 0
  · simp [hb]
  have positive : 0 < (A/B).im := by
    by_contra! hneg
    apply h (-(A/B)) (by simpa using hneg)
    rw [mul_neg,mul_div_cancel₀ _ hb,add_neg_cancel]
  rw [Complex.div_im,← sub_div] at positive
  simpa using ((lt_div_iff₀ (Complex.normSq_pos.mpr hb)).mp positive).le

lemma reach_join {U : Type} (G : SimpleGraph U) (a b x y : U) (ne : a ≠ b) :
    (G ⊔ edge a b).Reachable x y ↔ G.Reachable x y ∨
     (G.Reachable x a ∧ G.Reachable b y) ∨ (G.Reachable x b ∧ G.Reachable a y) := by
  constructor
  · rw [reachable_iff_reflTransGen]
    intro p
    induction p with
    | refl => exact .inl Reachable.rfl
    | @tail i j _ e ih =>
      change G.Adj i j ∨ (edge a b).Adj i j at e
      rcases e with h|h
      · rcases ih with h' | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact .inl (h'.trans h.reachable)
        · exact .inr (.inl ⟨h₁,h₂.trans h.reachable⟩)
        · exact .inr (.inr ⟨h₁,h₂.trans h.reachable⟩)
      · rcases (edge_adj a b i j).mp h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
        · rcases ih with h' | ⟨h₁,_⟩ | ⟨h₁,_⟩
          · exact .inr (.inl ⟨h',Reachable.rfl⟩)
          · exact .inr (.inl ⟨h₁,Reachable.rfl⟩)
          · exact .inl h₁
        · rcases ih with h' | ⟨h₁,_⟩ | ⟨h₁,_⟩
          · exact .inr (.inr ⟨h',Reachable.rfl⟩)
          · exact .inl h₁
          · exact .inr (.inr ⟨h₁,Reachable.rfl⟩)
  · have hab : (G ⊔ edge a b).Reachable a b :=
      (show (G ⊔ edge a b).Adj a b from Or.inr ((edge_adj a b a b).mpr
        ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)).reachable
    rintro (h | ⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact h.mono le_sup_left
    · exact (ha.mono le_sup_left).trans (hab.trans (hb.mono le_sup_left))
    · exact (hb.mono le_sup_left).trans (hab.symm.trans (ha.mono le_sup_left))

lemma graph_insert {U : Type} [DecidableEq U] (F : Finset (Sym2 U)) (a b : U) :
    fromEdgeSet (↑(insert s(a,b) F) : Set (Sym2 U)) = fromEdgeSet (F : Set (Sym2 U)) ⊔ edge a b := by
  unfold edge
  rw [← fromEdgeSet_union,coe_insert,Set.union_singleton]

lemma forest_insert {U : Type} [DecidableEq U] (F : Finset (Sym2 U)) (a b : U) (ne : a ≠ b) (h : s(a,b) ∉ F) :
    (fromEdgeSet (↑(insert s(a,b) F) : Set (Sym2 U))).IsAcyclic ↔
      (fromEdgeSet (F : Set (Sym2 U))).IsAcyclic ∧ ¬(fromEdgeSet (F : Set (Sym2 U))).Reachable a b := by
  rw [graph_insert,isAcyclic_sup_fromEdgeSet_iff]
  simp [ne,h]

lemma count_as_sum {U : Type} [Fintype U] (G : SimpleGraph U) (S : Set (Sym2 U)) :
    (numForests G S : ℝ) = ∑ F ∈ G.edgeFinset.powerset,
      if (fromEdgeSet (F : Set (Sym2 U))).IsAcyclic ∧ S ⊆ (F : Set (Sym2 U)) then (1:ℝ) else 0 := by
  let T := G.edgeFinset.powerset.filter fun (F : Finset (Sym2 U)) =>
    (fromEdgeSet (F : Set (Sym2 U))).IsAcyclic ∧ S ⊆ (F : Set (Sym2 U))
  have e : {F : Set (Sym2 U) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F} =
      (fun F : Finset (Sym2 U) => (F : Set (Sym2 U))) '' (T : Set (Finset (Sym2 U))) := by
    ext F
    constructor
    · rintro ⟨s,h,k⟩
      refine ⟨F.toFinset,?_,Set.coe_toFinset _⟩
      unfold T
      rw [mem_coe,mem_filter,mem_powerset]
      simpa only [Set.toFinset_subset,coe_edgeFinset,Set.coe_toFinset] using And.intro s (And.intro h k)
    · rintro ⟨U,hU,rfl⟩
      change U ∈ T at hU
      rcases mem_filter.mp hU with ⟨h1,h2⟩
      refine ⟨?_,h2⟩
      rw [← coe_edgeFinset,Finset.coe_subset]
      exact mem_powerset.mp h1
  unfold numForests
  rw [e,Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  unfold T
  rw [card_filter,Nat.cast_sum]
  simp only [apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero]

lemma shifted_quadratic (z r s t u a b : ℝ)
    (p : ∀ A B C m : ℝ, m ≠ 0 → A+B-2*C=m+1 → A*B-C^2=m →
       z * (2*(m+1)*t-a-b) ≤ (m+1)*r*(2*s+(A-1)*a+(B-1)*b+(m-1)*u))
    (x : ℝ) :
    (r*s-z*t-r*u)^2 ≤ r*(z-r)*(a+b)*(u + x^2*a + (1-x)^2*b) := by
  let D := r*(u + x^2*a + (1-x)^2*b)
  let F := fun h : ℝ => D*(h*h) + 2*(r*s-z*t-r*u)*h + (z-r)*(a+b)
  have i : Dense (({0}ᶜ : Set ℝ) \ {1}) := (dense_compl_singleton 0).sdiff_singleton 1
  have c : IsClosed {h | 0 ≤ F h} :=
    isClosed_le continuous_const (show Continuous F from by unfold F; fun_prop)
  have subset : (({0}ᶜ : Set ℝ) \ {1}) ⊆ {h | 0 ≤ F h} := by
    intro h hmem
    have h0 : h ≠ 0 := hmem.1
    have h1 : h ≠ 1 := hmem.2
    let A := x^2*h + (h-1)/h
    let B := (1-x)^2*h + (h-1)/h
    let C := x*(x-1)*h + (h-1)/h
    have t1 : A+B-2*C=h-1+1 := by unfold A B C; ring
    have t2 : A*B-C^2=h-1 := by unfold A B C; field_simp; ring
    have q := p A B C (h-1) (sub_ne_zero.mpr h1) t1 t2
    change 0 ≤ F h
    have eq : F h =
        (h-1+1)*r*(2*s+(A-1)*a+(B-1)*b+(h-1-1)*u) - z*(2*(h-1+1)*t-a-b) := by
      unfold F D A B
      field_simp
      ring
    rw [eq]
    exact sub_nonneg.mpr q
  have nn : ∀ h, 0 ≤ F h := fun h => closure_minimal subset c (i h)
  have nd := discrim_le_zero (a := D) (b := 2*(r*s-z*t-r*u)) (c := (z-r)*(a+b)) nn
  unfold discrim D at nd
  linarith only [nd]

lemma shifted_best (z r s t u a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : ∀ A B C m : ℝ, m ≠ 0 → A+B-2*C=m+1 → A*B-C^2=m →
       z * (2*(m+1)*t-a-b) ≤ (m+1)*r*(2*s+(A-1)*a+(B-1)*b+(m-1)*u)) :
    (r*s-z*t-r*u)^2 ≤ r*(z-r)*((a+b)*u + a*b) := by
  by_cases e : a+b = 0
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simpa [a0,b0] using shifted_quadratic z r s t u a b p 0
  apply le_trans (shifted_quadratic z r s t u a b p (b/(a+b)))
  apply le_of_eq
  field_simp
  ring

lemma exact_criterion (z r s t u a b : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h : (r*s-z*t-r*u)^2 ≤ r*(z-r)*((a+b)*u + a*b))
    (e : (z-r)*((a+b)*u + a*b) ≤ r*u^2) :
    z*t ≤ r*s := by
  by_contra! neg
  have n := mul_le_mul_of_nonneg_left e hr
  have k := mul_nonneg (mul_nonneg hr hu) (sub_nonneg.mpr neg.le)
  nlinarith only [h,n,sq_pos_of_pos (sub_pos.mpr neg),k]

lemma incident_numeric (z r s t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hrz : r ≤ z) (hts : t ≤ s)
    (key : (r*s-z*t-r*(s-t))^2 ≤ r*(z-r)*((t+0)*(s-t)+t*0)) : z*t ≤ r*s := by
  rw [← sub_nonneg]
  have h : 0 ≤ (z-r)*t*(r*s-z*t) := by linarith only [key]
  rcases hrz.eq_or_lt with eq|lt
  · rw [← eq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hts hr)
  rcases ht.eq_or_lt with eq|lt'
  · rw [← eq,mul_zero,sub_zero]
    exact mul_nonneg hr (ht.trans hts)
  exact nonneg_of_mul_nonneg_right h (mul_pos (sub_pos.mpr lt) lt')

/- Nonvanishing over the matrix half-plane, followed by a real translation. -/

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
lemma matrix_bound (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) :
    let stamp (x y : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) := !![x,0;0,y]
    let mark (K X : Matrix V V ℂ) : ℂ := (1 + K * X).det
    let mix (S : Finset (Finset (Sym2 V))) (W : (Finset (Sym2 V)) → ℂ) (K : (Finset (Sym2 V)) → Matrix V V ℂ)
        (X : Matrix V V ℂ) : ℂ := ∑ i ∈ S, W i * mark (K i) X
    let connM (G : SimpleGraph V) : Matrix V V ℂ :=
      Matrix.of fun i j => if G.Reachable i j then 1 else 0
    let forestMat (F : Finset (Sym2 V)) :=
      connM (fromEdgeSet (F : Set (Sym2 V)))
    let forestActivity (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
      if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ e ∈ F, w e else 0
    ∀ (X : Matrix V V ℂ), X.IsHermitian → ∀ m : ℂ, m ≠ 0 →
      ∀ (E : Matrix V (Fin 2) ℂ) (a b c d : ℝ),
      (∀ y : ℂ, m * mix L.powerset (fun F => (forestActivity w F : ℂ)) forestMat
          (X + E * stamp Complex.I y * Eᴴ) =
        (a:ℂ) + b*Complex.I + ((c:ℂ)+d*Complex.I)*y) → a*d ≤ b*c := by
  intro stamp mark mix connM forestMat forestActivity
  let Upper (X : Matrix V V ℂ) : Prop :=
    ∀ v : V → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ X *ᵥ v).im

  have upper_det (K X : Matrix V V ℂ) (hK : K.IsHermitian) (hx : Upper X) :
      IsUnit (1 + K * X).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v,hv,eq⟩ := exists_mulVec_eq_zero_iff.mpr h
    have pos := hx v hv
    rw [add_mulVec,one_mulVec,← mulVec_mulVec] at eq
    let u := X *ᵥ v
    have neg : v = -(K *ᵥ u) := eq_neg_of_add_eq_zero_left eq
    change 0 < (star v ⬝ᵥ u).im at pos
    rw [neg,star_neg,neg_dotProduct,star_mulVec,hK.eq,← dotProduct_mulVec,
      Complex.neg_im,herm_re K hK u,neg_zero] at pos
    exact (lt_irrefl _ pos)

  have upper_diag (t : ℝ) (ht : 0 < t) : Upper ((t*Complex.I) • (1 : Matrix V V ℂ)) := by
    intro v hv
    rw [smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,mul_assoc,Complex.im_ofReal_mul,
      Complex.I_mul_im]
    exact mul_pos ht (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1

  let across (w : ℝ) (z : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) := !![(w:ℂ)+z,-(w:ℂ);-(w:ℂ),(w:ℂ)+z]

  let swapM : (Matrix (Fin 2) (Fin 2) ℂ) := !![0,1;1,0]

  have upper_update (X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (W : (Matrix (Fin 2) (Fin 2) ℂ))
      (hx : Upper X) (hw : ∀ u, 0 ≤ (star u ⬝ᵥ W *ᵥ u).im) :
      Upper (X + E * W * Eᴴ) := by
    intro v hv
    rw [add_mulVec,dotProduct_add,Complex.add_im]
    apply add_pos_of_pos_of_nonneg (hx v hv)
    have k := hw (Eᴴ *ᵥ v)
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec] at k
    exact k

  have stamp_im (x y : ℂ) (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) (u : Fin 2 → ℂ) :
      0 ≤ (star u ⬝ᵥ stamp x y *ᵥ u).im := by
    have eq : (star u ⬝ᵥ stamp x y *ᵥ u) =
        Complex.normSq (u 0)*x + Complex.normSq (u 1)*y := by
      simp [stamp, dotProduct, mulVec, Fin.sum_univ_two, ← Complex.mul_conj]
      ring
    rw [eq,Complex.add_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
    exact add_nonneg (mul_nonneg (Complex.normSq_nonneg _) hx)
      (mul_nonneg (Complex.normSq_nonneg _) hy)

  have across_im (w : ℝ) (z : ℂ) (hz : 0 ≤ z.im) (u : Fin 2 → ℂ) :
      0 ≤ (star u ⬝ᵥ across w z *ᵥ u).im := by
    have e : across w z = across w 0 + stamp z z := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [across, stamp]
    have h : (across w 0).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [across]
    rw [e,add_mulVec,dotProduct_add,Complex.add_im,herm_re _ h,zero_add]
    exact stamp_im z z hz hz u

  let compress (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) :=
    Eᴴ * (1 + K * X)⁻¹ * K * E

  let joinK (K : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) :=
    K + K * E * swapM * Eᴴ * K

  let slope (B : (Matrix (Fin 2) (Fin 2) ℂ)) := B 0 0 + B 1 1 - B 0 1 - B 1 0

  let tilt (B : (Matrix (Fin 2) (Fin 2) ℂ)) (w : ℝ) := B 0 0 + B 1 1 + 2*w*B.det

  have mark_add (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (D : (Matrix (Fin 2) (Fin 2) ℂ))
      (h : IsUnit (1 + K * X).det) :
      mark K (X + E * D * Eᴴ) = mark K X * (1 + D * compress K X E).det := by
    have e : 1 + K * (X + E * D * Eᴴ) = (1 + K * X) + (K * E) * (D * Eᴴ) := by
      simp only [mul_add, add_assoc, Matrix.mul_assoc]
    unfold mark compress
    rw [e, Matrix.det_add_mul _ _ h]
    simp only [Matrix.mul_assoc]

  have mark_join (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ)
      (h : IsUnit (1 + K * X).det) (p : Eᴴ * K * E = 1) :
      mark (joinK K E) X = mark K X * (slope (compress K X E) - (compress K X E).det) := by
    let M := 1 + K * X
    have hu : IsUnit M.det := h
    have e : 1 + joinK K E * X = M + (K * E) * (swapM * Eᴴ * (K * X)) := by
      simp only [M,joinK,add_mul, add_assoc,Matrix.mul_assoc]
    have t : K * X * M⁻¹ = 1 - M⁻¹ := by
      have eq : K * X = M - 1 := by simp [M]
      rw [eq,sub_mul,mul_nonsing_inv _ hu, one_mul]
    have a : swapM * Eᴴ * (K * X) * M⁻¹ * (K * E) = swapM * (1 - compress K X E) := by
      calc
        _ = swapM * (Eᴴ * (K * X * M⁻¹) * K * E) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [t,Matrix.mul_sub Eᴴ,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,p]
    have small (B : (Matrix (Fin 2) (Fin 2) ℂ)) : (1 + swapM * (1 - B)).det = slope B - B.det := by
      simp [swapM,det_fin_two,slope,vecMul,dotProduct,Fin.sum_univ_two]
      ring
    unfold mark
    rw [e,det_add_mul _ _ hu,a,small]

  have mark_across (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (w : ℝ) (z : ℂ)
      (h : IsUnit (1 + K * X).det) :
      let B := compress K X E
      mark K (X + E * across w z * Eᴴ) =
        mark K X * (1 + w * slope B) + mark K X * tilt B w * z + mark K X * B.det * z^2 := by
    intro B
    rw [mark_add _ _ _ _ h]
    change mark K X * (1 + across w z * B).det = _
    simp [across,tilt,det_fin_two,slope,vecMul,dotProduct,Fin.sum_univ_two]
    ring

  have mark_stamp (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (x y : ℂ)
      (h : IsUnit (1 + K * X).det) :
      let B := compress K X E
      mark K (X + E * stamp x y * Eᴴ) =
        mark K X * (1 + B 0 0 * x + B 1 1 * y + B.det * x * y) := by
    intro B
    rw [mark_add _ _ _ _ h]
    change mark K X * (1 + stamp x y * B).det = _
    congr 1
    simp [stamp,det_fin_two,vecMul,dotProduct,Fin.sum_univ_two]
    ring

  have compress_same (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ)
      (p : ∀ i, (K * E) i 0 = (K * E) i 1) :
      slope (compress K X E) - (compress K X E).det = 0 := by
    have q (i : Fin 2) : compress K X E i 0 = compress K X E i 1 := by
      unfold compress
      rw [Matrix.mul_assoc _ K E]
      simp only [mul_apply (N := K * E),p]
    unfold slope
    rw [det_fin_two,q,q]
    ring

  have halfplane_delta (P : Matrix V V ℂ → ℂ) (E : Matrix V (Fin 2) ℂ)
      (cont : Continuous P) (nz : ∀ X, Upper X → P X ≠ 0)
      (aff : ∀ (X : Matrix V V ℂ), Upper X → ∀ y : ℂ,
        P (X + E * stamp Complex.I y * Eᴴ) = P (X + E * stamp Complex.I 0 * Eᴴ) +
          (P (X + E * stamp Complex.I 1 * Eᴴ) - P (X + E * stamp Complex.I 0 * Eᴴ)) * y)
      (a b c d : ℝ)
      (term : ∀ y : ℂ, P (E * stamp Complex.I y * Eᴴ) =
        (a:ℂ) + b*Complex.I + ((c:ℂ)+d*Complex.I)*y) : a*d ≤ b*c := by
    let L := fun (t : ℝ) => (t * Complex.I) • (1 : Matrix V V ℂ)
    let F := fun (t : ℝ) (y : ℂ) => P (L t + E * stamp Complex.I y * Eᴴ)
    let A := fun t => F t 0
    let B := fun t => F t 1 - F t 0
    let f := fun t => (A t).im * (B t).re - (A t).re * (B t).im
    have cL : Continuous L := by unfold L; fun_prop
    have cF (y : ℂ) : Continuous fun t => F t y := cont.comp (cL.add continuous_const)
    have cf : Continuous f := by
      have ca : Continuous A := cF _
      have cb : Continuous B := (cF 1).sub (cF 0)
      unfold f
      fun_prop
    have atpos (t : ℝ) (ht : 0 < t) : 0 ≤ f t := by
      refine affine_no_root (A t) (B t) ?_
      intro z hz
      change F t 0 + (F t 1 - F t 0) * z ≠ 0
      unfold F
      have pos : Upper (L t) := upper_diag t ht
      rw [← aff _ pos z]
      exact nz _ (upper_update _ _ _ pos (stamp_im _ _ (by simp) hz))
    have h0 : 0 ≤ f 0 :=
      ge_of_tendsto (cf.continuousWithinAt (s := Set.Ioi 0) (x := 0))
        (eventually_mem_nhdsWithin.mono fun t ht => atpos t ht)
    have fa : A 0 = (a:ℂ) + b*Complex.I := by simp [A,F,L,term]
    have fb : B 0 = (c:ℂ) + d*Complex.I := by
      simp [B,F,L,term]
    unfold f at h0
    rw [fa,fb] at h0
    simpa [Complex.mul_re,Complex.mul_im,sub_nonneg] using h0

  have stable_update (P : Matrix V V ℂ → ℂ) (E : Matrix V (Fin 2) ℂ)
      (hp : ∀ X, Upper X → P X ≠ 0)
      (X : Matrix V V ℂ) (hx : Upper X) (w : ℝ) (hw : 0 ≤ w)
      (a b c : ℂ)
      (e : ∀ z, P (X + E * across w z * Eᴴ) = a + b*z + c*z^2) :
      a - w*c ≠ 0 := by
    apply quadratic_strip _ _ _ _ hw
    intro z hz
    rw [← e]
    exact hp _ (upper_update X E _ hx (across_im w z hz))

  let gain (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) : ℂ :=
    mark K X * (slope (compress K X E) - (compress K X E).det)

  have mix_update (S : Finset (Finset (Sym2 V))) (W : (Finset (Sym2 V)) → ℂ) (K : (Finset (Sym2 V)) → Matrix V V ℂ)
      (hK : ∀ i, (K i).IsHermitian)
      (hp : ∀ X, Upper X → mix S W K X ≠ 0)
      (X : Matrix V V ℂ) (hx : Upper X) (E : Matrix V (Fin 2) ℂ)
      (w : ℝ) (hw : 0 ≤ w) :
      mix S W K X + w * (∑ i ∈ S, W i * gain (K i) X E) ≠ 0 := by
    let B := fun i => compress (K i) X E
    let M := fun i => W i * mark (K i) X
    let a := ∑ i ∈ S, M i * (1 + w * slope (B i))
    let b := ∑ i ∈ S, M i * tilt (B i) w
    let c := ∑ i ∈ S, M i * (B i).det
    have e (z : ℂ) : mix S W K (X + E * across w z * Eᴴ) = a + b*z + c*z^2 := by
      unfold a b c mix
      rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mark_across _ _ _ _ _ (upper_det _ _ (hK i) hx)]
      dsimp only [M,B]
      ring
    have q := stable_update (mix S W K) E hp X hx w hw a b c e
    apply ne_of_eq_of_ne _ q
    unfold mix a c
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold gain M B
    ring

  let points (a b : V) : Matrix V (Fin 2) ℂ :=
    Matrix.of fun i j => if i = ![a,b] j then 1 else 0

  have Kpoints (K : Matrix V V ℂ) (a b i : V) (j : Fin 2) :
      (K * points a b) i j = K i (![a,b] j) := by
    simp [points,mul_apply]

  have pointsK (K : Matrix V V ℂ) (a b : V) (i : Fin 2) (j : V) :
      ((points a b)ᴴ * K) i j = K (![a,b] i) j := by
    simp [points,mul_apply]

  have pointsPair (K : Matrix V V ℂ) (a b c d : V) (i j : Fin 2) :
      ((points a b)ᴴ * K * points c d) i j = K (![a,b] i) (![c,d] j) := by
    rw [Matrix.mul_apply]
    simp only [pointsK]
    simp [points]

  have points_join (K : Matrix V V ℂ) (a b i j : V) :
      joinK K (points a b) i j = K i j + (K i b * K a j + K i a * K b j) := by
    unfold joinK
    rw [Matrix.mul_assoc _ (points a b)ᴴ K,Matrix.add_apply,
      Matrix.mul_apply (N := ((points a b)ᴴ * K)), Fin.sum_univ_two,pointsK,pointsK]
    simp only [Matrix.mul_apply (M := K * points a b),Kpoints,Fin.sum_univ_two]
    simp [swapM]

  have conn_herm (G : SimpleGraph V) : (connM G).IsHermitian := by
    ext i j
    simp [connM,reachable_comm (u := j) (v := i)]

  have conn_merge (G : SimpleGraph V) (a b : V) (ne : a ≠ b) (h : ¬ G.Reachable a b) :
      connM (G ⊔ edge a b) = joinK (connM G) (points a b) := by
    ext i j
    have dis₁ : G.Reachable i j → G.Reachable i a → G.Reachable b j → False :=
      fun ij ia bj => h (ia.symm.trans (ij.trans bj.symm))
    have dis₂ : G.Reachable i j → G.Reachable i b → G.Reachable a j → False :=
      fun ij ib aj => h (aj.trans (ij.symm.trans ib))
    have dis₃ : G.Reachable i a → G.Reachable i b → False :=
      fun ia ib => h (ia.symm.trans ib)
    rw [points_join]
    simp only [connM,of_apply,reach_join G a b i j ne]
    split_ifs <;> first | ring1 | tauto

  have conn_gain (G : SimpleGraph V) (a b : V) (ne : a ≠ b) (X : Matrix V V ℂ) (hx : Upper X) :
      gain (connM G) X (points a b) =
        if G.Reachable a b then 0 else mark (connM (G ⊔ edge a b)) X := by
    by_cases h : G.Reachable a b
    · have kol (i : V) : (connM G * points a b) i 0 = (connM G * points a b) i 1 := by
        have sub : G.Reachable i a ↔ G.Reachable i b :=
          ⟨fun p => p.trans h,fun p => p.trans h.symm⟩
        rw [Kpoints,Kpoints]
        simp [connM,sub]
      unfold gain
      rw [if_pos h,compress_same _ _ _ kol,mul_zero]
    · have eq : (points a b)ᴴ * connM G * points a b = 1 := by
        ext i j
        rw [pointsPair]
        fin_cases i <;> fin_cases j <;>
          simp [connM,h,show ¬ G.Reachable b a from fun p => h p.symm,Reachable.rfl]
      rw [if_neg h,conn_merge G a b ne h,
          mark_join _ _ _ (upper_det _ _ (conn_herm G) hx) eq]

  have forestMat_herm (F : Finset (Sym2 V)) : (forestMat F).IsHermitian := conn_herm _

  have insert_mark (w : Sym2 V → ℝ) (X : Matrix V V ℂ) (hx : Upper X)
      (F : Finset (Sym2 V)) (a b : V) (ne : a ≠ b) (h : s(a,b) ∉ F) :
      (forestActivity w (insert s(a,b) F) : ℂ) * mark (forestMat (insert s(a,b) F)) X =
      (w s(a,b) : ℂ) * ((forestActivity w F : ℂ) * gain (forestMat F) X (points a b)) := by
    unfold forestActivity forestMat
    rw [forest_insert _ _ _ ne h,graph_insert,prod_insert h,conn_gain _ a b ne X hx]
    split_ifs <;> first | (push_cast; ring1) | tauto

  have forest_stable (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) :
      ∀ X, Upper X →
        mix L.powerset (fun F => (forestActivity w F : ℂ)) forestMat X ≠ 0 := by
    induction L using Finset.induction_on with
    | empty =>
      intro X hx
      have q := (upper_det _ _ (forestMat_herm (∅ : Finset (Sym2 V))) hx).ne_zero
      simpa [mix,forestActivity,mark] using q
    | @insert e L he ih =>
      induction e using Sym2.inductionOn with
      | _ a b =>
      have h : a ≠ b := fun hab => simple _ (mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr hab)
      have hp := ih (fun f hf => simple _ (mem_insert_of_mem hf))
      intro X hx
      have q := mix_update L.powerset _ forestMat forestMat_herm hp X hx (points a b)
        (w s(a,b)) (hw _)
      apply ne_of_eq_of_ne _ q
      unfold mix
      rw [sum_powerset_insert he,mul_sum]
      congr 1
      exact sum_congr rfl (fun F hF => insert_mark w X hx F a b h
        (fun inF => he (mem_powerset.mp hF inF)))

  have stab_shift (K X : Matrix V V ℂ) (hK : K.IsHermitian) (hx : Upper X) :
      Upper (K+X) := by
    intro v hv
    rw [add_mulVec,dotProduct_add,Complex.add_im,herm_re K hK, zero_add]
    exact hx v hv

  have shifted_delta (S : Finset (Finset (Sym2 V))) (W : (Finset (Sym2 V)) → ℂ) (K : (Finset (Sym2 V)) → Matrix V V ℂ)
      (hK : ∀ i, (K i).IsHermitian)
      (hp : ∀ X, Upper X → mix S W K X ≠ 0)
      (X : Matrix V V ℂ) (hx : X.IsHermitian) (m : ℂ) (hm : m ≠ 0)
      (E : Matrix V (Fin 2) ℂ) (a b c d : ℝ)
      (term : ∀ y : ℂ, m * mix S W K (X + E * stamp Complex.I y * Eᴴ) =
        (a:ℂ) + b*Complex.I + ((c:ℂ)+d*Complex.I)*y) : a*d ≤ b*c := by
    refine halfplane_delta (fun Y => m * mix S W K (X+Y)) E ?_ ?_ ?_ a b c d term
    · unfold mix mark
      fun_prop
    · intro Y hy
      exact mul_ne_zero hm (hp _ (stab_shift _ _ hx hy))
    · intro Y hy y
      simp only [← add_assoc]
      rw [← mul_sub, mul_assoc m _ y,← mul_add]
      congr 1
      unfold mix
      rw [← sum_sub_distrib,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hu := upper_det _ _ (hK i) (stab_shift _ _ hx hy)
      rw [mark_stamp _ _ _ _ _ hu, mark_stamp _ _ _ _ _ hu, mark_stamp _ _ _ _ _ hu]
      ring

  exact shifted_delta _ _ _ forestMat_herm (forest_stable w hw L simple)

/- Specialize to the two-parameter family of shifts and optimize the discriminant. -/

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
lemma sharp_forest_bound (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) (a b c d : V) (ne : a ≠ b) :
    let forestActivity (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
      if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ e ∈ F, w e else 0
    let measure (w : Sym2 V → ℝ) (L : Finset (Sym2 V))
        (P : SimpleGraph V → Prop) : ℝ :=
      ∑ F ∈ L.powerset, forestActivity w F * if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0
    let bothOK (G : SimpleGraph V) (a b c d : V) :=
      ¬ G.Reachable a b ∧ ¬ (G ⊔ edge a b).Reachable c d
    let touch (G : SimpleGraph V) (x c d : V) : Prop :=
      ¬G.Reachable c d ∧ (G.Reachable x c ∨ G.Reachable x d)
    let contact (G : SimpleGraph V) (a b c d : V) :=
      touch G a c d ∧ touch G b c d
    let solo (G : SimpleGraph V) (a b c d : V) :=
      touch G a c d ∧ ¬touch G b c d
    let Z := measure w L
    let z := Z (fun _ => True)
    let r := Z (fun G => ¬G.Reachable a b)
    let s := Z (fun G => ¬G.Reachable c d)
    let t := Z (fun G => bothOK G a b c d)
    let u := Z (fun G => contact G a b c d)
    let x := Z (fun G => solo G a b c d)
    let y := Z (fun G => solo G b a c d)
    (r*s-z*t-r*u)^2 ≤ r*(z-r)*((x+y)*u + x*y) := by
  intro forestActivity measure bothOK touch contact solo
  let stamp (x y : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) := !![x,0;0,y]

  let mark (K X : Matrix V V ℂ) : ℂ := (1 + K * X).det

  let mix (S : Finset (Finset (Sym2 V))) (W : (Finset (Sym2 V)) → ℂ) (K : (Finset (Sym2 V)) → Matrix V V ℂ)
      (X : Matrix V V ℂ) : ℂ := ∑ i ∈ S, W i * mark (K i) X

  let connM (G : SimpleGraph V) : Matrix V V ℂ :=
    Matrix.of fun i j => if G.Reachable i j then 1 else 0

  let forestMat (F : Finset (Sym2 V)) :=
    connM (fromEdgeSet (F : Set (Sym2 V)))

  let compress (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) :=
    Eᴴ * (1 + K * X)⁻¹ * K * E

  have mark_add (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (D : (Matrix (Fin 2) (Fin 2) ℂ))
      (h : IsUnit (1 + K * X).det) :
      mark K (X + E * D * Eᴴ) = mark K X * (1 + D * compress K X E).det := by
    have e : 1 + K * (X + E * D * Eᴴ) = (1 + K * X) + (K * E) * (D * Eᴴ) := by
      simp only [mul_add, add_assoc, Matrix.mul_assoc]
    unfold mark compress
    rw [e, Matrix.det_add_mul _ _ h]
    simp only [Matrix.mul_assoc]

  have mark_stamp (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (x y : ℂ)
      (h : IsUnit (1 + K * X).det) :
      let B := compress K X E
      mark K (X + E * stamp x y * Eᴴ) =
        mark K X * (1 + B 0 0 * x + B 1 1 * y + B.det * x * y) := by
    intro B
    rw [mark_add _ _ _ _ h]
    change mark K X * (1 + stamp x y * B).det = _
    congr 1
    simp [stamp,det_fin_two,vecMul,dotProduct,Fin.sum_univ_two]
    ring

  let points (a b : V) : Matrix V (Fin 2) ℂ :=
    Matrix.of fun i j => if i = ![a,b] j then 1 else 0

  have Kpoints (K : Matrix V V ℂ) (a b i : V) (j : Fin 2) :
      (K * points a b) i j = K i (![a,b] j) := by
    simp [points,mul_apply]

  have pointsK (K : Matrix V V ℂ) (a b : V) (i : Fin 2) (j : V) :
      ((points a b)ᴴ * K) i j = K (![a,b] i) j := by
    simp [points,mul_apply]

  have pointsPair (K : Matrix V V ℂ) (a b c d : V) (i j : Fin 2) :
      ((points a b)ᴴ * K * points c d) i j = K (![a,b] i) (![c,d] j) := by
    rw [Matrix.mul_apply]
    simp only [pointsK]
    simp [points]

  let dirs (a b c d : V) := points a c - points b d

  have dirsPair (K : Matrix V V ℂ) (a b c d : V) (i j : Fin 2) :
      ((dirs a b c d)ᴴ * K * dirs a b c d) i j =
        K (![a,c] i) (![a,c] j) - K (![b,d] i) (![a,c] j) -
          (K (![a,c] i) (![b,d] j) - K (![b,d] i) (![b,d] j)) := by
    simp only [dirs, conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_apply,pointsPair]

  have compression_shift (K : Matrix V V ℂ) (E U : Matrix V (Fin 2) ℂ) (A C : (Matrix (Fin 2) (Fin 2) ℂ))
      (h : IsUnit (1 + K * (E * A * Eᴴ)).det)
      (eq : C + A * (Eᴴ * K * E) * C = A) :
      compress K (E * A * Eᴴ) U =
        Uᴴ * K * U - (Uᴴ * K * E) * C * (Eᴴ * K * U) := by
    let R := 1 + K * (E * A * Eᴴ)
    have right : R * (K * U - K * E * C * (Eᴴ * K * U)) = K * U := by
      have j : K*E*C*(Eᴴ*K*U) + K*E*(A*(Eᴴ*K*E)*C)*(Eᴴ*K*U) = K*E*A*(Eᴴ*K*U) := by
        rw [← Matrix.add_mul,← Matrix.mul_add,eq]
      unfold R
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub]
      have n : K * (E * A * Eᴴ) * (K * U) -
          K * (E * A * Eᴴ) * (K * E * C * (Eᴴ * K * U)) = K * E * C * (Eᴴ * K * U) := by
        apply sub_eq_of_eq_add
        simpa only [Matrix.mul_assoc] using j.symm
      rw [n, sub_add_cancel]
    have rr : R⁻¹ * (K * U) = K * U - K * E * C * (Eᴴ * K * U) := by
      have w := congrArg (fun T => R⁻¹ * T) right
      rw [← Matrix.mul_assoc,nonsing_inv_mul _ h,Matrix.one_mul] at w
      exact w.symm
    unfold compress
    change Uᴴ * R⁻¹ * K * U = _
    rw [Matrix.mul_assoc _ K U, Matrix.mul_assoc,rr]
    simp only [Matrix.mul_sub,Matrix.mul_assoc]

  have shifted_mark (K : Matrix V V ℂ) (E U : Matrix V (Fin 2) ℂ) (A C : (Matrix (Fin 2) (Fin 2) ℂ))
      (m : ℂ) (normal : m * (1 + A * (Eᴴ * K * E)).det = 1)
      (eq : C + A * (Eᴴ * K * E) * C = A)
      (x y : ℂ) :
      let R := Uᴴ * K * U - (Uᴴ * K * E) * C * (Eᴴ * K * U)
      m * mark K (E * A * Eᴴ + U * stamp x y * Uᴴ) =
        1 + R 0 0 * x + R 1 1 * y + R.det * x * y := by
    intro R
    have h0 : m * mark K (E * A * Eᴴ) = 1 := by
      have k := mark_add K 0 E A (by simp)
      simp only [zero_add, compress, Matrix.mul_zero,add_zero,inv_one,Matrix.mul_one] at k
      rw [k]
      simpa [mark] using normal
    have h : IsUnit (1 + K * (E * A * Eᴴ)).det :=
      isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h0)
    rw [mark_stamp _ _ _ _ _ h,← mul_assoc,h0,one_mul,compression_shift K E U A C h eq]

  let tri (a b c : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) := !![a,c;c,b]

  let tiltX (a b c m : ℂ) := tri ((b-m)/m) ((a-m)/m) (-c/m)

  have tilt_herm (a b c m : ℝ) :
      (tiltX (a:ℂ) b c m).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltX,tri]

  have all_det (a b c m : ℂ) (hm : m ≠ 0)
      (h : a+b-2*c = m+1) (k : a*b-c^2 = m) (j : ℂ) (hj : j=0 ∨ j=1) :
      m * (1 + tiltX a b c m * tri 1 1 j).det = 1 := by
    rcases hj with rfl | rfl <;> simp [tiltX,tri,det_fin_two] <;>
      field_simp
    · linear_combination k
    · linear_combination m * h

  let corrM (a b c m j : ℂ) :=
    if j = 0 then tri (1-a) (1-b) (-c)
    else tiltX a b c m - m • (tiltX a b c m * tri 1 1 1 * tiltX a b c m)

  have corr_zero (a b c m : ℂ) (hm : m ≠ 0)
      (k : a*b-c^2 = m) :
      let A := tiltX a b c m
      let C := corrM a b c m 0
      C + A * tri 1 1 0 * C = A := by
    intro A C
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,C,corrM,tiltX,tri] <;>
      field_simp <;> first | ring1 | linear_combination -k

  have ones_sandwich (A : (Matrix (Fin 2) (Fin 2) ℂ)) (s : ℂ)
      (hs : A 0 0 + A 0 1 + A 1 0 + A 1 1 = s) :
      tri 1 1 1 * A * tri 1 1 1 = s • tri 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tri,vecMul,dotProduct,mul_apply,Fin.sum_univ_two,← hs] <;> ring

  have corr_one (a b c m : ℂ) (hm : m ≠ 0) (h : a+b-2*c = m+1) :
      let A := tiltX a b c m
      let C := corrM a b c m 1
      C + A * tri 1 1 1 * C = A := by
    intro A C
    let J := tri 1 1 1
    have t : A 0 0 + A 0 1 + A 1 0 + A 1 1 = (1-m)/m := by
      simp [A,tiltX,tri]
      field_simp
      linear_combination h
    have sand : A * J * (A * J * A) = ((1-m)/m) • (A * J * A) := by
      calc
        _ = A * (J * A * J) * A := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [show J * A * J = ((1-m)/m) • J from ones_sandwich A _ t, Matrix.mul_smul, Matrix.smul_mul]
    have ce : C = A - m • (A * J * A) := if_neg one_ne_zero
    rw [ce, Matrix.mul_sub, Matrix.mul_smul]
    change A - m • (A*J*A) + (A*J*A - m • (A*J*(A*J*A))) = A
    rw [sand,smul_smul,mul_div_cancel₀ _ hm,sub_smul,one_smul]
    abel

  let transfer (r s u v : ℂ) (C : (Matrix (Fin 2) (Fin 2) ℂ)) :=
    tri (2*r) (2*s) (u-v) - !![r,-r;u,v] * C * !![r,u;-r,v]

  have transfer_sep (a b c m u v s : ℂ) (h : a+b-2*c = m+1) (k : a*b-c^2 = m) :
      let R := transfer 1 s u v (corrM a b c m 0)
      R 0 0 = m+1 ∧
      R 1 1 = 2*s + (a-1)*u^2 + (b-1)*v^2 + 2*c*u*v ∧
      R.det = 2*(m+1)*s - u^2 - v^2 + 2*m*u*v := by
    intro R
    have eq : R = tri (m+1) (2*s + (a-1)*u^2 + (b-1)*v^2 + 2*c*u*v)
        ((a-c)*u - (b-c)*v) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R,transfer,tri,corrM] <;> first | ring1 | linear_combination h
    rw [eq]
    refine ⟨rfl,rfl,?_⟩
    simp [tri,det_fin_two]
    linear_combination (u+v)^2 * k - ((a-1)*u^2+(b-1)*v^2+2*c*u*v+u^2+v^2) * h

  have corr_one_sum (a b c m : ℂ) (hm : m ≠ 0) (h : a+b-2*c = m+1) :
      let C := corrM a b c m 1
      C 0 0 + C 0 1 + C 1 0 + C 1 1 = 1-m := by
    intro C
    have h₁ : a = m+1-b+2*c := by linear_combination h
    unfold C
    rw [h₁]
    simp [corrM,tiltX,tri]
    field_simp
    ring

  have transfer_join (a b c m u s : ℂ) (hm : m ≠ 0) (h : a+b-2*c = m+1) :
      let R := transfer 0 s u u (corrM a b c m 1)
      R 0 0 = 0 ∧ R 1 1 = 2*s + (m-1)*u^2 ∧ R.det = 0 := by
    let C := corrM a b c m 1
    have sum : C 0 0 + C 0 1 + C 1 0 + C 1 1 = 1-m := corr_one_sum a b c m hm h
    change let R := transfer 0 s u u C; R 0 0 = 0 ∧ R 1 1 = 2*s + (m-1)*u^2 ∧ R.det = 0
    intro R
    have eq : R = tri 0 (2*s + (m-1)*u^2) 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [R,transfer,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
        simp [tri]
      all_goals first | ring1 | linear_combination -u^2 * sum
    rw [eq]
    simp [tri,det_fin_two]

  let bit (P : Prop) : ℂ := if P then 1 else 0

  let gap (G : SimpleGraph V) (a c d : V) := connM G a c - connM G a d

  have marker_R (G : SimpleGraph V) (a b c d : V) (C : (Matrix (Fin 2) (Fin 2) ℂ)) :
      let E := points a b
      let U := dirs a b c d
      let K := connM G
      Uᴴ * K * U - (Uᴴ * K * E) * C * (Eᴴ * K * U) =
      transfer (bit (¬G.Reachable a b)) (bit (¬G.Reachable c d))
        (gap G a c d) (gap G b c d) C := by
    intro E U K
    have entry (i j : V) : K i j = bit (G.Reachable i j) := by simp [K,connM,bit]
    have sym (i j : V) : K i j = K j i := by
      rw [entry,entry,reachable_comm]
    have diag (i : V) : K i i = 1 := by simp [entry,bit,Reachable.rfl]
    have opp (i j : V) : K i j = 1 - bit (¬G.Reachable i j) := by
      rw [entry]
      unfold bit
      split_ifs <;> norm_num
    have hh : Eᴴ * K * U =
        !![bit (¬G.Reachable a b),gap G a c d;-bit (¬G.Reachable a b),gap G b c d] := by
      unfold E U dirs
      rw [Matrix.mul_sub]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.sub_apply,pointsPair,diag,sym b a,opp a b,gap,K]
    have hh' : Uᴴ * K * E =
        !![bit (¬G.Reachable a b),-bit (¬G.Reachable a b);gap G a c d,gap G b c d] := by
      unfold E U dirs
      rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.sub_apply,pointsPair,diag,sym b a,opp a b,sym c a,sym c b,sym d a,sym d b,gap,K]
    have uu : Uᴴ * K * U = tri (2*bit (¬G.Reachable a b)) (2*bit (¬G.Reachable c d))
        (gap G a c d - gap G b c d) := by
      unfold U
      ext i j
      rw [dirsPair]
      fin_cases i <;> fin_cases j <;>
        simp [tri,diag,sym b a,opp a b,sym d c,opp c d,sym c a,sym c b,sym d a,sym d b,gap,K] <;> ring
    rw [hh,hh',uu]

  have shift_graph (G : SimpleGraph V) (a b c d : V) (A B C m : ℂ)
      (hm : m ≠ 0) (h : A+B-2*C = m+1) (k : A*B-C^2 = m) (x y : ℂ) :
      let E := points a b
      let U := dirs a b c d
      let R := transfer (bit (¬G.Reachable a b)) (bit (¬G.Reachable c d))
        (gap G a c d) (gap G b c d) (corrM A B C m (bit (G.Reachable a b)))
      m * mark (connM G) (E * tiltX A B C m * Eᴴ + U * stamp x y * Uᴴ) =
        1 + R 0 0 * x + R 1 1 * y + R.det * x * y := by
    intro E U R
    let j := bit (G.Reachable a b)
    have hj : j = 0 ∨ j = 1 := by unfold j bit; split <;> simp
    have e : Eᴴ * connM G * E = tri 1 1 j := by
      ext i l
      unfold E
      rw [pointsPair]
      fin_cases i <;> fin_cases l <;>
        simp [tri,connM,j,bit,Reachable.rfl,reachable_comm (u := b) (v := a)]
    have det : m * (1 + tiltX A B C m * (Eᴴ * connM G * E)).det = 1 := by
      rw [e,all_det _ _ _ _ hm h k _ hj]
    have upd : corrM A B C m j + tiltX A B C m * (Eᴴ * connM G * E) * corrM A B C m j =
        tiltX A B C m := by
      rw [e]
      rcases hj with h0|h1
      · rw [h0]; exact corr_zero _ _ _ _ hm k
      · rw [h1]; exact corr_one _ _ _ _ hm h
    have q := shifted_mark (connM G) E U _ _ m det upd x y
    dsimp only at q
    have r : R = Uᴴ * connM G * U - (Uᴴ * connM G * E) * corrM A B C m j * (Eᴴ * connM G * U) :=
      (marker_R G a b c d _).symm
    rw [r]
    exact q

  have gap_sq (G : SimpleGraph V) (a c d : V) :
      (gap G a c d)^2 = bit (touch G a c d) := by
    by_cases e : G.Reachable c d
    · have f : G.Reachable a c ↔ G.Reachable a d := ⟨fun h => h.trans e,fun h => h.trans e.symm⟩
      simp [gap,connM,f,touch,e,bit]
    have t : G.Reachable a c → G.Reachable a d → False := fun p q => e (p.symm.trans q)
    by_cases h : G.Reachable a c <;> by_cases k : G.Reachable a d <;>
      first | solve | tauto | norm_num [gap,connM,touch,h,k,bit,e]

  have cross_rules (G : SimpleGraph V) (a b c d : V) (ne : a ≠ b) (nab : ¬G.Reachable a b) :
      gap G a c d * gap G b c d = -bit (contact G a b c d) ∧
      bit (bothOK G a b c d) = bit (¬G.Reachable c d) - bit (contact G a b c d) := by
    by_cases h : G.Reachable c d
    · have f : G.Reachable a c ↔ G.Reachable a d := ⟨fun t => t.trans h,fun t => t.trans h.symm⟩
      have u : (G ⊔ edge a b).Reachable c d := h.mono le_sup_left
      simp [gap,connM,f,bit,touch,bothOK,u,contact,h]
    have x1 : G.Reachable a c → G.Reachable a d → False :=
      fun e e' => h (e.symm.trans e')
    have x2 : G.Reachable b c → G.Reachable b d → False :=
      fun e e' => h (e.symm.trans e')
    have x3 : G.Reachable a c → G.Reachable b c → False :=
      fun e e' => nab (e.trans e'.symm)
    have x4 : G.Reachable a d → G.Reachable b d → False :=
      fun e e' => nab (e.trans e'.symm)
    simp only [bothOK,contact,touch,bit,gap,connM,of_apply,reach_join G a b c d ne,
      reachable_comm (u := c) (v := a), reachable_comm (u := c) (v := b)]
    by_cases q₁ : G.Reachable a c <;> by_cases q₂ : G.Reachable a d <;>
      by_cases q₃ : G.Reachable b c <;> by_cases q₄ : G.Reachable b d <;>
      first | solve | tauto | norm_num [q₁,q₂,q₃,q₄,h,nab]

  have solo_rules (G : SimpleGraph V) (a b c d : V) :
      bit (solo G a b c d) = bit (touch G a c d) - bit (contact G a b c d) ∧
      bit (solo G b a c d) = bit (touch G b c d) - bit (contact G a b c d) := by
    by_cases e : touch G a c d <;> by_cases f : touch G b c d <;> simp [bit,solo,contact,e,f]

  have transfer_count (G : SimpleGraph V) (a b c d : V) (ne : a ≠ b)
      (A B C m : ℂ) (hm : m ≠ 0) (h : A+B-2*C=m+1) (k : A*B-C^2=m) :
      let R := transfer (bit (¬G.Reachable a b)) (bit (¬G.Reachable c d))
        (gap G a c d) (gap G b c d) (corrM A B C m (bit (G.Reachable a b)))
      R 0 0 = (m+1) * bit (¬G.Reachable a b) ∧
      R 1 1 = 2 * bit (¬G.Reachable c d) + (A-1)*bit (solo G a b c d) +
        (B-1)*bit (solo G b a c d) + (m-1)*bit (contact G a b c d) ∧
      R.det = 2*(m+1)*bit (bothOK G a b c d) - bit (solo G a b c d) - bit (solo G b a c d) := by
    intro R
    by_cases hab : G.Reachable a b
    · have f (i : V) : G.Reachable b i ↔ G.Reachable a i := ⟨hab.trans,hab.symm.trans⟩
      have g : gap G b c d = gap G a c d := by simp [gap,connM,f]
      have q : touch G b c d ↔ touch G a c d := by simp [touch,f]
      have j := transfer_join A B C m (gap G a c d) (bit (¬G.Reachable c d)) hm h
      dsimp only at j
      rw [gap_sq] at j
      unfold R
      rw [g]
      simpa [bit,contact,bothOK,solo,q,hab] using j
    · have r0 : bit (G.Reachable a b) = 0 := by simp [bit,hab]
      have r1 : bit (¬G.Reachable a b) = 1 := by simp [bit,hab]
      have j := transfer_sep A B C m (gap G a c d) (gap G b c d) (bit (¬G.Reachable c d)) h k
      dsimp only at j
      unfold R
      rw [r0,r1,j.1,j.2.1,j.2.2]
      obtain ⟨e₁,e₂⟩ := cross_rules G a b c d ne hab
      obtain ⟨f₁,f₂⟩ := solo_rules G a b c d
      rw [gap_sq,gap_sq,mul_assoc (2*C),mul_assoc (2*m),e₁,e₂,f₁,f₂]
      refine ⟨by ring,?_,by ring⟩
      linear_combination bit (contact G a b c d) * h

  have cast_measure (w : Sym2 V → ℝ) (L : Finset (Sym2 V)) (P : SimpleGraph V → Prop) :
      (measure w L P : ℂ) = ∑ F ∈ L.powerset,
        (forestActivity w F : ℂ) * bit (P (fromEdgeSet (F : Set (Sym2 V)))) := by
    unfold measure
    push_cast
    apply sum_congr rfl
    intro F _
    unfold bit
    split_ifs <;> push_cast <;> ring

  have measure_shift (w : Sym2 V → ℝ) (L : Finset (Sym2 V)) (a b c d : V)
      (ne : a ≠ b) (A B C m : ℝ) (hm : m ≠ 0) (h : A+B-2*C=m+1) (k : A*B-C^2=m)
      (x y : ℂ) :
      let E := points a b
      let U := dirs a b c d
      let Z := measure w L
      (m:ℂ) * mix L.powerset (fun F => (forestActivity w F : ℂ)) forestMat
          (E * tiltX A B C m * Eᴴ + U * stamp x y * Uᴴ) =
        (Z (fun _ => True) : ℂ) + (((m+1) * Z (fun G => ¬ G.Reachable a b) : ℝ) : ℂ) * x +
        (((2 * Z (fun G => ¬ G.Reachable c d) + (A-1) * Z (fun G => solo G a b c d) +
          (B-1) * Z (fun G => solo G b a c d) + (m-1) * Z (fun G => contact G a b c d) : ℝ) : ℂ) +
          ((2 * (m+1) * Z (fun G => bothOK G a b c d) - Z (fun G => solo G a b c d) -
            Z (fun G => solo G b a c d) : ℝ) : ℂ) * x) * y := by
    intro E U Z
    unfold Z mix E U
    push_cast
    simp only [cast_measure,mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro F _
    let G := fromEdgeSet (F : Set (Sym2 V))
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    have he : (A:ℂ)+B-2*C=m+1 := by exact_mod_cast h
    have hk : (A:ℂ)*B-(C:ℂ)^2=m := by exact_mod_cast k
    have u := shift_graph G a b c d _ _ _ _ hn he hk x y
    have v := transfer_count G a b c d ne _ _ _ _ hn he hk
    dsimp only at u v
    rw [v.1,v.2.1,v.2.2] at u
    rw [mul_left_comm (m:ℂ)]
    unfold forestMat
    rw [u,show bit True = 1 from by simp [bit]]
    dsimp only [G]
    ring

  have translate_rayleigh (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) (a b c d : V) (ne : a ≠ b)
      (A B C m : ℝ) (hm : m ≠ 0) (h : A+B-2*C=m+1) (k : A*B-C^2=m) :
      let Z := measure w L
      Z (fun _ => True) * (2 * (m+1) * Z (fun G => bothOK G a b c d) - Z (fun G => solo G a b c d) -
            Z (fun G => solo G b a c d)) ≤
        ((m+1) * Z (fun G => ¬ G.Reachable a b)) *
          (2 * Z (fun G => ¬ G.Reachable c d) + (A-1) * Z (fun G => solo G a b c d) +
           (B-1) * Z (fun G => solo G b a c d) + (m-1) * Z (fun G => contact G a b c d)) := by
    intro Z
    have hs : (points a b * tiltX A B C m * (points a b)ᴴ).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        (tilt_herm A B C m).eq,Matrix.mul_assoc]
    exact matrix_bound w hw L simple
      _ hs _ (Complex.ofReal_ne_zero.mpr hm) (dirs a b c d) _ _ _ _
      (measure_shift w L a b c d ne A B C m hm h k Complex.I)

  have measure_nonneg (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (P : SimpleGraph V → Prop) : 0 ≤ measure w L P := by
    apply sum_nonneg
    intro F _
    apply mul_nonneg
    · unfold forestActivity
      split
      · exact prod_nonneg fun e _ => hw e
      · exact le_refl _
    · split <;> norm_num

  intro Z z r s t u x y
  exact shifted_best z r s t u x y (measure_nonneg w hw L (fun H => solo H a b c d))
    (measure_nonneg w hw L (fun H => solo H b a c d))
    (translate_rayleigh w hw L simple a b c d ne)

/- Recover the four original counts by adjoining the two distinguished edges. -/

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
lemma four_counts (G : SimpleGraph V) (a b c d : V) (ha : s(a,b) ∈ G.edgeSet)
    (hc : s(c,d) ∈ G.edgeSet) (diff : s(a,b) ≠ s(c,d)) :
    let forestActivity (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
      if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ e ∈ F, w e else 0
    let measure (w : Sym2 V → ℝ) (L : Finset (Sym2 V))
        (P : SimpleGraph V → Prop) : ℝ :=
      ∑ F ∈ L.powerset, forestActivity w F * if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0
    let bothOK (G : SimpleGraph V) (a b c d : V) :=
      ¬ G.Reachable a b ∧ ¬ (G ⊔ edge a b).Reachable c d
    let L := (G.edgeFinset.erase s(c,d)).erase s(a,b)
    let Z := measure (fun _ => 1) L
    let A := Z (fun _ => True)
    let B := Z (fun H => ¬H.Reachable a b)
    let C := Z (fun H => ¬H.Reachable c d)
    let D := Z (fun H => bothOK H a b c d)
    (numForests G ∅ : ℝ) = A + B + (C + D) ∧
    (numForests G {s(a,b)} : ℝ) = B + D ∧
    (numForests G {s(c,d)} : ℝ) = C + D ∧
    (numForests G {s(a,b),s(c,d)} : ℝ) = D := by
  intro forestActivity measure bothOK
  have counting_patterns (G : SimpleGraph V) (a b c d : V)
      (ne : a ≠ b) (nf : c ≠ d) (diff : s(a,b) ≠ s(c,d))
      (L : Finset (Sym2 V)) (hL : G.edgeFinset = insert s(c,d) (insert s(a,b) L))
      (he : s(a,b) ∉ L) (hf : s(c,d) ∉ L)
      (S : Set (Sym2 V)) (P : Prop → Prop → Prop)
      (hp : ∀ F : Finset (Sym2 V), S ⊆ (F : Set (Sym2 V)) ↔ P (s(a,b) ∈ F) (s(c,d) ∈ F)) :
      let Z := measure (fun _ : Sym2 V => 1) L
      (numForests G S : ℝ) =
        ((if P False False then Z (fun _ => True) else 0) +
         (if P True False then Z (fun H => ¬H.Reachable a b) else 0)) +
        ((if P False True then Z (fun H => ¬H.Reachable c d) else 0) +
         (if P True True then Z (fun H => bothOK H a b c d) else 0)) := by
    intro Z
    have hf' : s(c,d) ∉ insert s(a,b) L := by simp [diff.symm,hf]
    rw [count_as_sum,hL,sum_powerset_insert hf',sum_powerset_insert he,sum_powerset_insert he]
    unfold Z measure
    have carry (p : Prop) [Decidable p] (g : Finset (Sym2 V) → ℝ) :
        (if p then ∑ F ∈ L.powerset, g F else 0) = ∑ F ∈ L.powerset, if p then g F else 0 := by
      rw [sum_ite_irrel,sum_const_zero]
    simp only [carry,← sum_add_distrib]
    refine sum_congr rfl (fun F hF => ?_)
    have e : s(a,b) ∉ F := fun h => he (mem_powerset.mp hF h)
    have f : s(c,d) ∉ F := fun h => hf (mem_powerset.mp hF h)
    have f' : s(c,d) ∉ insert s(a,b) F := by simp [diff.symm,f]
    rw [forest_insert _ c d nf f',forest_insert _ c d nf f,forest_insert _ a b ne e]
    simp only [hp,mem_insert,diff,diff.symm,e,f,
      true_or,false_or,forestActivity,prod_const_one,
      graph_insert,bothOK]
    congr 2 <;> split_ifs <;> norm_num <;> tauto

  intro L Z A B C D
  have ne := (G.mem_edgeSet.mp ha).ne
  have nf := (G.mem_edgeSet.mp hc).ne
  have h1 : s(a,b) ∈ G.edgeFinset.erase s(c,d) := mem_erase.mpr ⟨diff,mem_edgeFinset.mpr ha⟩
  have h2 : s(c,d) ∈ G.edgeFinset := mem_edgeFinset.mpr hc
  have hl : G.edgeFinset = insert s(c,d) (insert s(a,b) L) := by
    unfold L
    rw [insert_erase h1,insert_erase h2]
  have e : s(a,b) ∉ L := notMem_erase _ _
  have f : s(c,d) ∉ L := by simp [L]
  have q := counting_patterns G a b c d ne nf diff L hl e f
  refine ⟨?_,?_,?_,?_⟩
  · simpa using q ∅ (fun _ _ => True) (by simp)
  · simpa using q {s(a,b)} (fun p _ => p) (by simp)
  · simpa using q {s(c,d)} (fun _ p => p) (by simp)
  · simpa using q {s(a,b),s(c,d)} (fun p q => p ∧ q) (by intro F; rw [Set.insert_subset_iff,Set.singleton_subset_iff]; rfl)

/- The incident case follows from the optimized inequality without any hypotheses on the graph. -/

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
lemma incident_uniform (G : SimpleGraph V) (a b c : V)
    (e : s(a,b) ∈ G.edgeSet) (f : s(a,c) ∈ G.edgeSet) (diff : s(a,b) ≠ s(a,c)) :
    numForests G {s(a,b),s(a,c)} * numForests G ∅ ≤
       numForests G {s(a,b)} * numForests G {s(a,c)} := by
  let forestActivity (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
    if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ e ∈ F, w e else 0

  let measure (w : Sym2 V → ℝ) (L : Finset (Sym2 V))
      (P : SimpleGraph V → Prop) : ℝ :=
    ∑ F ∈ L.powerset, forestActivity w F * if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0

  let bothOK (G : SimpleGraph V) (a b c d : V) :=
    ¬ G.Reachable a b ∧ ¬ (G ⊔ edge a b).Reachable c d

  let touch (G : SimpleGraph V) (x c d : V) : Prop :=
    ¬G.Reachable c d ∧ (G.Reachable x c ∨ G.Reachable x d)

  let contact (G : SimpleGraph V) (a b c d : V) :=
    touch G a c d ∧ touch G b c d

  let solo (G : SimpleGraph V) (a b c d : V) :=
    touch G a c d ∧ ¬touch G b c d

  have measure_nonneg (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (P : SimpleGraph V → Prop) : 0 ≤ measure w L P := by
    apply sum_nonneg
    intro F _
    apply mul_nonneg
    · unfold forestActivity
      split
      · exact prod_nonneg fun e _ => hw e
      · exact le_refl _
    · split <;> norm_num

  have measure_mono (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (P Q : SimpleGraph V → Prop) (h : ∀ G, P G → Q G) :
      measure w L P ≤ measure w L Q := by
    unfold measure
    apply sum_le_sum
    intro F _
    apply mul_le_mul_of_nonneg_left
    · by_cases hp : P (fromEdgeSet (F : Set (Sym2 V)))
      · rw [if_pos hp,if_pos (h _ hp)]
      · rw [if_neg hp]; split <;> norm_num
    · unfold forestActivity
      split
      · exact prod_nonneg fun e _ => hw e
      · exact le_rfl

  have incident_coeff (G : SimpleGraph V) (a b c : V) (ne : a ≠ b) :
      (solo G a b a c ↔ bothOK G a b a c) ∧
      ¬solo G b a a c ∧
      (contact G a b a c ↔ ¬G.Reachable a c ∧ ¬bothOK G a b a c) := by
    simp only [solo,contact,touch,bothOK,reach_join G a b a c ne,
      reachable_comm (u := b) (v := a),Reachable.rfl]
    tauto

  have incident_split (w : Sym2 V → ℝ) (L : Finset (Sym2 V)) (a b c : V) (ne : a ≠ b) :
      let Z := measure w L
      Z (fun G => solo G a b a c) = Z (fun G => bothOK G a b a c) ∧
      Z (fun G => solo G b a a c) = 0 ∧
      Z (fun G => contact G a b a c) =
         Z (fun G => ¬G.Reachable a c) - Z (fun G => bothOK G a b a c) := by
    intro Z
    refine ⟨?_,?_,?_⟩
    · exact congrArg Z (funext fun G => propext (incident_coeff G a b c ne).1)
    · unfold Z measure
      apply sum_eq_zero
      intro F _
      rw [if_neg (incident_coeff _ a b c ne).2.1,mul_zero]
    · unfold Z measure
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro F _
      let G := fromEdgeSet (F : Set (Sym2 V))
      have k : bothOK G a b a c → ¬G.Reachable a c := fun h p => h.2 (p.mono le_sup_left)
      have t := (incident_coeff G a b c ne).2.2
      dsimp only [G] at k t
      split_ifs <;> first | solve | ring1 | tauto

  have sharp_forest_bound (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) (a b c d : V) (ne : a ≠ b) :
      let Z := measure w L
      let z := Z (fun _ => True)
      let r := Z (fun G => ¬G.Reachable a b)
      let s := Z (fun G => ¬G.Reachable c d)
      let t := Z (fun G => bothOK G a b c d)
      let u := Z (fun G => contact G a b c d)
      let x := Z (fun G => solo G a b c d)
      let y := Z (fun G => solo G b a c d)
      (r*s-z*t-r*u)^2 ≤ r*(z-r)*((x+y)*u + x*y) :=
    sharp_forest_bound w hw L simple a b c d ne

  have incident_weighted (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) (a b c : V) (ne : a ≠ b) :
      let Z := measure w L
      Z (fun _ => True) * Z (fun G => bothOK G a b a c) ≤
        Z (fun G => ¬G.Reachable a b) * Z (fun G => ¬G.Reachable a c) := by
    intro Z
    have j := sharp_forest_bound w hw L simple a b a c ne
    obtain ⟨e₁,e₂,e₃⟩ := incident_split w L a b c ne
    dsimp only at j
    rw [e₁,e₂,e₃] at j
    exact incident_numeric _ _ _ _ (measure_nonneg w hw L (fun G => ¬G.Reachable a b))
      (measure_nonneg w hw L (fun G => bothOK G a b a c))
      (measure_mono w hw L (fun G => ¬G.Reachable a b) (fun _ => True) (fun _ _ => trivial))
      (measure_mono w hw L (fun G => bothOK G a b a c) (fun G => ¬G.Reachable a c)
        (fun _ h p => h.2 (p.mono le_sup_left))) j

  have four_counts (G : SimpleGraph V) (a b c d : V) (ha : s(a,b) ∈ G.edgeSet)
      (hc : s(c,d) ∈ G.edgeSet) (diff : s(a,b) ≠ s(c,d)) :
      let L := (G.edgeFinset.erase s(c,d)).erase s(a,b)
      let Z := measure (fun _ => 1) L
      let A := Z (fun _ => True)
      let B := Z (fun H => ¬H.Reachable a b)
      let C := Z (fun H => ¬H.Reachable c d)
      let D := Z (fun H => bothOK H a b c d)
      (numForests G ∅ : ℝ) = A + B + (C + D) ∧
      (numForests G {s(a,b)} : ℝ) = B + D ∧
      (numForests G {s(c,d)} : ℝ) = C + D ∧
      (numForests G {s(a,b),s(c,d)} : ℝ) = D :=
    four_counts G a b c d ha hc diff

  let L := (G.edgeFinset.erase s(a,c)).erase s(a,b)
  have h0 : ∀ e ∈ L, ¬ e.IsDiag := by
    intro z hz
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp
      (mem_of_mem_erase (mem_of_mem_erase hz)))
  have q := incident_weighted (fun _ => 1) (fun _ => zero_le_one) L h0 a b c
    (G.mem_edgeSet.mp e).ne
  obtain ⟨e1,e2,e3,e4⟩ := four_counts G a b a c e f diff
  have ans : (numForests G {s(a,b),s(a,c)} : ℝ) * numForests G ∅ ≤
       (numForests G {s(a,b)} : ℝ) * numForests G {s(a,c)} := by
    rw [e1,e2,e3,e4]
    dsimp only at q
    linarith only [q]
  exact_mod_cast ans

/- A universal numerical bound from the unshifted determinant. -/

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
lemma uniform_strengthened (G : SimpleGraph V) (a b c d : V) (ha : s(a,b) ∈ G.edgeSet)
    (hc : s(c,d) ∈ G.edgeSet) (diff : s(a,b) ≠ s(c,d)) :
    let N := (numForests G ∅ : ℝ)
    let B := (numForests G {s(a,b)} : ℝ)
    let C := (numForests G {s(c,d)} : ℝ)
    let D := (numForests G {s(a,b),s(c,d)} : ℝ)
    3 * D * N + D * D ≤ 4 * B * C := by
  let forestActivity (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
    if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ e ∈ F, w e else 0

  let measure (w : Sym2 V → ℝ) (L : Finset (Sym2 V))
      (P : SimpleGraph V → Prop) : ℝ :=
    ∑ F ∈ L.powerset, forestActivity w F * if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0

  let bothOK (G : SimpleGraph V) (a b c d : V) :=
    ¬ G.Reachable a b ∧ ¬ (G ⊔ edge a b).Reachable c d

  let apart4 (G : SimpleGraph V) (a b c d : V) :=
    ¬ G.Reachable a b ∧ ¬ G.Reachable c d ∧ ¬ G.Reachable a c ∧ ¬ G.Reachable a d ∧
    ¬ G.Reachable b c ∧ ¬ G.Reachable b d

  let stamp (x y : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) := !![x,0;0,y]

  let mark (K X : Matrix V V ℂ) : ℂ := (1 + K * X).det

  let mix (S : Finset (Finset (Sym2 V))) (W : (Finset (Sym2 V)) → ℂ) (K : (Finset (Sym2 V)) → Matrix V V ℂ)
      (X : Matrix V V ℂ) : ℂ := ∑ i ∈ S, W i * mark (K i) X

  let connM (G : SimpleGraph V) : Matrix V V ℂ :=
    Matrix.of fun i j => if G.Reachable i j then 1 else 0

  let forestMat (F : Finset (Sym2 V)) :=
    connM (fromEdgeSet (F : Set (Sym2 V)))

  let compress (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) : (Matrix (Fin 2) (Fin 2) ℂ) :=
    Eᴴ * (1 + K * X)⁻¹ * K * E

  have mark_add (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (D : (Matrix (Fin 2) (Fin 2) ℂ))
      (h : IsUnit (1 + K * X).det) :
      mark K (X + E * D * Eᴴ) = mark K X * (1 + D * compress K X E).det := by
    have e : 1 + K * (X + E * D * Eᴴ) = (1 + K * X) + (K * E) * (D * Eᴴ) := by
      simp only [mul_add, add_assoc, Matrix.mul_assoc]
    unfold mark compress
    rw [e, Matrix.det_add_mul _ _ h]
    simp only [Matrix.mul_assoc]

  have mark_stamp (K X : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (x y : ℂ)
      (h : IsUnit (1 + K * X).det) :
      let B := compress K X E
      mark K (X + E * stamp x y * Eᴴ) =
        mark K X * (1 + B 0 0 * x + B 1 1 * y + B.det * x * y) := by
    intro B
    rw [mark_add _ _ _ _ h]
    change mark K X * (1 + stamp x y * B).det = _
    congr 1
    simp [stamp,det_fin_two,vecMul,dotProduct,Fin.sum_univ_two]
    ring

  let points (a b : V) : Matrix V (Fin 2) ℂ :=
    Matrix.of fun i j => if i = ![a,b] j then 1 else 0

  have Kpoints (K : Matrix V V ℂ) (a b i : V) (j : Fin 2) :
      (K * points a b) i j = K i (![a,b] j) := by
    simp [points,mul_apply]

  have pointsK (K : Matrix V V ℂ) (a b : V) (i : Fin 2) (j : V) :
      ((points a b)ᴴ * K) i j = K (![a,b] i) j := by
    simp [points,mul_apply]

  have pointsPair (K : Matrix V V ℂ) (a b c d : V) (i j : Fin 2) :
      ((points a b)ᴴ * K * points c d) i j = K (![a,b] i) (![c,d] j) := by
    rw [Matrix.mul_apply]
    simp only [pointsK]
    simp [points]

  let dirs (a b c d : V) := points a c - points b d

  have dirsPair (K : Matrix V V ℂ) (a b c d : V) (i j : Fin 2) :
      ((dirs a b c d)ᴴ * K * dirs a b c d) i j =
        K (![a,c] i) (![a,c] j) - K (![b,d] i) (![a,c] j) -
          (K (![a,c] i) (![b,d] j) - K (![b,d] i) (![b,d] j)) := by
    simp only [dirs, conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_apply,pointsPair]

  have stamp_zero (K : Matrix V V ℂ) (E : Matrix V (Fin 2) ℂ) (x y : ℂ) :
      let B := Eᴴ * K * E
      mark K (E * stamp x y * Eᴴ) = 1 + B 0 0 * x + B 1 1 * y + B.det * x * y := by
    simpa [compress,mark] using mark_stamp K 0 E x y (by simp)

  have dir_coeff (G : SimpleGraph V) (i j : V) :
      connM G i i - connM G j i - (connM G i j - connM G j j) =
        if ¬G.Reachable i j then (2:ℂ) else 0 := by
    simp [connM,reachable_comm (u := j) (v := i),Reachable.rfl]
    split <;> norm_num

  have minor_coeff (G : SimpleGraph V) (a b c d : V) (ne : a ≠ b) :
      ((dirs a b c d)ᴴ * connM G * dirs a b c d).det =
        (if bothOK G a b c d then (3:ℂ) else 0) + if apart4 G a b c d then (1:ℂ) else 0 := by
    rw [det_fin_two,dirsPair,dirsPair,dirsPair,dirsPair]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,dir_coeff]
    by_cases hab : G.Reachable a b
    · have f (u : V) : G.Reachable a u ↔ G.Reachable b u :=
        ⟨fun h => hab.symm.trans h,fun h => hab.trans h⟩
      simp [connM,hab,apart4,bothOK,f c,f d]
    by_cases hcd : G.Reachable c d
    · have f (u : V) : G.Reachable c u ↔ G.Reachable d u :=
        ⟨fun h => hcd.symm.trans h,fun h => hcd.trans h⟩
      have he : (G ⊔ edge a b).Reachable c d := hcd.mono le_sup_left
      simp [connM,hcd,he,apart4,bothOK,f a,f b]
    have x1 : G.Reachable a c → G.Reachable a d → False :=
      fun h h' => hcd (h.symm.trans h')
    have x2 : G.Reachable b c → G.Reachable b d → False :=
      fun h h' => hcd (h.symm.trans h')
    have x3 : G.Reachable a c → G.Reachable b c → False :=
      fun h h' => hab (h.trans h'.symm)
    have x4 : G.Reachable a d → G.Reachable b d → False :=
      fun h h' => hab (h.trans h'.symm)
    simp only [bothOK,apart4,reach_join G a b c d ne, connM, of_apply,
      reachable_comm (u := c) (v := a),reachable_comm (u := c) (v := b),
      reachable_comm (u := d) (v := a),reachable_comm (u := d) (v := b),
      hab,hcd,not_false_eq_true,true_and,false_or,if_true]
    by_cases q₁ : G.Reachable a c <;> by_cases q₂ : G.Reachable a d <;>
      by_cases q₃ : G.Reachable b c <;> by_cases q₄ : G.Reachable b d <;>
      first | solve | tauto | norm_num [q₁,q₂,q₃,q₄]

  have forest_coeff (G : SimpleGraph V) (a b c d : V) (ne : a ≠ b) (x y : ℂ) :
      mark (connM G) (dirs a b c d * stamp x y * (dirs a b c d)ᴴ) =
        1 + (if ¬G.Reachable a b then (2:ℂ) else 0) * x +
        (if ¬G.Reachable c d then (2:ℂ) else 0) * y +
        ((if bothOK G a b c d then (3:ℂ) else 0) +
          if apart4 G a b c d then (1:ℂ) else 0) * x * y := by
    rw [stamp_zero,minor_coeff G a b c d ne]
    simp only [dirsPair, Matrix.cons_val_zero, Matrix.cons_val_one, dir_coeff]

  have measure_expansion (w : Sym2 V → ℝ) (L : Finset (Sym2 V)) (a b c d : V)
      (ne : a ≠ b) (x y : ℂ) :
      let E := dirs a b c d
      let Z := measure w L
      mix L.powerset (fun F => (forestActivity w F : ℂ)) forestMat (E * stamp x y * Eᴴ) =
        ((Z (fun _ => True) : ℝ) : ℂ) +
        ((2 * Z (fun G => ¬ G.Reachable a b) : ℝ) : ℂ) * x +
        (((2 * Z (fun G => ¬ G.Reachable c d) : ℝ) : ℂ) +
          ((3 * Z (fun G => bothOK G a b c d) + Z (fun G => apart4 G a b c d) : ℝ) : ℂ) * x) * y := by
    intro E Z
    unfold Z measure mix E
    push_cast
    simp only [mul_sum, sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro F _
    unfold forestMat
    rw [forest_coeff _ a b c d ne]
    split_ifs <;> push_cast <;> ring

  have forest_rayleigh_bound (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
      (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) (a b c d : V) (ne : a ≠ b) :
      let Z := measure w L
      Z (fun _ => True) * (3 * Z (fun G => bothOK G a b c d) + Z (fun G => apart4 G a b c d))
        ≤ 4 * Z (fun G => ¬ G.Reachable a b) * Z (fun G => ¬ G.Reachable c d) := by
    intro Z
    have q := matrix_bound w hw L simple 0 (by simp [IsHermitian]) 1 one_ne_zero (dirs a b c d)
      (Z (fun _ => True)) (2 * Z (fun G => ¬ G.Reachable a b)) (2 * Z (fun G => ¬ G.Reachable c d))
      (3 * Z (fun G => bothOK G a b c d) + Z (fun G => apart4 G a b c d))
      (fun y => by simpa only [one_mul,zero_add] using measure_expansion w L a b c d ne Complex.I y)
    linarith

  have mass_nonneg (L : Finset (Sym2 V)) (P : SimpleGraph V → Prop) :
      0 ≤ measure (fun _ => 1) L P := by
    apply sum_nonneg
    intro F _
    unfold forestActivity
    simp only [prod_const_one]
    split_ifs <;> norm_num

  have four_counts (G : SimpleGraph V) (a b c d : V) (ha : s(a,b) ∈ G.edgeSet)
      (hc : s(c,d) ∈ G.edgeSet) (diff : s(a,b) ≠ s(c,d)) :
      let L := (G.edgeFinset.erase s(c,d)).erase s(a,b)
      let Z := measure (fun _ => 1) L
      let A := Z (fun _ => True)
      let B := Z (fun H => ¬H.Reachable a b)
      let C := Z (fun H => ¬H.Reachable c d)
      let D := Z (fun H => bothOK H a b c d)
      (numForests G ∅ : ℝ) = A + B + (C + D) ∧
      (numForests G {s(a,b)} : ℝ) = B + D ∧
      (numForests G {s(c,d)} : ℝ) = C + D ∧
      (numForests G {s(a,b),s(c,d)} : ℝ) = D :=
    four_counts G a b c d ha hc diff

  intro N B C D
  let L := (G.edgeFinset.erase s(c,d)).erase s(a,b)
  have h0 : ∀ e ∈ L, ¬ e.IsDiag := by
    intro e he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp
      (mem_of_mem_erase (mem_of_mem_erase he)))
  have q := forest_rayleigh_bound (fun _ => 1) (fun _ => zero_le_one) L h0 a b c d
    (G.mem_edgeSet.mp ha).ne
  obtain ⟨e1,e2,e3,e4⟩ := four_counts G a b c d ha hc diff
  unfold N B C D
  rw [e1,e2,e3,e4]
  dsimp only at q
  linarith only [q,mul_nonneg (mass_nonneg L (fun _ => True)) (mass_nonneg L (fun H => apart4 H a b c d)),
    mul_nonneg (mass_nonneg L (fun H => ¬H.Reachable a b)) (mass_nonneg L (fun H => bothOK H a b c d)),
    mul_nonneg (mass_nonneg L (fun H => ¬H.Reachable c d)) (mass_nonneg L (fun H => bothOK H a b c d))]

lemma four_thirds (G : SimpleGraph V) (e f : Sym2 V)
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (diff : e ≠ f) :
    3 * numForests G {e,f} * numForests G ∅ + (numForests G {e,f}) ^ 2 ≤
    4 * numForests G {e} * numForests G {f} := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      rw [sq]
      have q := uniform_strengthened G a b c d he hf diff
      dsimp only at q
      exact_mod_cast q

/- The mixed coefficient counts all jointly addable pairs. Its difference
from the two marginal counts is the usual crossing correction. -/

lemma crossing_balance (G : SimpleGraph V) (a b c d : V) (ne : a ≠ b) :
    let B := fun P : Prop => if P then (1 : ℝ) else 0
    1 + B (¬ G.Reachable a b ∧ ¬ (G ⊔ edge a b).Reachable c d) +
       (B (¬G.Reachable a b ∧ G.Reachable a c ∧ G.Reachable b d) +
        B (¬G.Reachable a b ∧ G.Reachable a d ∧ G.Reachable b c)) =
    B (¬G.Reachable a b) + B (¬G.Reachable c d) + B (G.Reachable a b ∧ G.Reachable c d) := by
  intro B
  by_cases h : G.Reachable a b
  · by_cases k : G.Reachable c d <;> norm_num [B,h,k]
  by_cases k : G.Reachable c d
  · have p : (G ⊔ edge a b).Reachable c d := k.mono le_sup_left
    have q : ¬ (G.Reachable a c ∧ G.Reachable b d) :=
      fun t => h ((t.1.trans k).trans t.2.symm)
    have r : ¬ (G.Reachable a d ∧ G.Reachable b c) :=
      fun t => h ((t.1.trans k.symm).trans t.2.symm)
    norm_num [B,h,k,p,q,r]
  have m : (G.Reachable a c ∧ G.Reachable b d) → ¬ (G.Reachable a d ∧ G.Reachable b c) :=
    fun t u => k (t.1.symm.trans u.1)
  have e : (G ⊔ edge a b).Reachable c d ↔
      (G.Reachable a c ∧ G.Reachable b d) ∨ (G.Reachable a d ∧ G.Reachable b c) := by
    rw [reach_join G a b c d ne,reachable_comm (u := c) (v := a),
      reachable_comm (u := c) (v := b),and_comm (a := G.Reachable b c)]
    simp [k]
  by_cases p : G.Reachable a c ∧ G.Reachable b d
  · norm_num [B,h,k,e,p,m p]
  by_cases q : G.Reachable a d ∧ G.Reachable b c <;> norm_num [B,h,k,e,p,q]

/- If the test succeeds in either orientation, the desired inequality holds. In the remaining case use the crossing budget. -/

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
lemma separated (h₁ : H1) (h₂ : H2) (G : SimpleGraph V) (a b c d : V)
    (ha : s(a,b) ∈ G.edgeSet) (hc : s(c,d) ∈ G.edgeSet) (df : s(a,b) ≠ s(c,d))
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    numForests G {s(a,b),s(c,d)} * numForests G ∅ ≤
       numForests G {s(a,b)} * numForests G {s(c,d)} := by
  let forestActivity (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) : ℝ :=
    if (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then ∏ e ∈ F, w e else 0

  let measure (w : Sym2 V → ℝ) (L : Finset (Sym2 V))
      (P : SimpleGraph V → Prop) : ℝ :=
    ∑ F ∈ L.powerset, forestActivity w F * if P (fromEdgeSet (F : Set (Sym2 V))) then 1 else 0

  let bothOK (G : SimpleGraph V) (a b c d : V) :=
    ¬ G.Reachable a b ∧ ¬ (G ⊔ edge a b).Reachable c d

  let touch (G : SimpleGraph V) (x c d : V) : Prop :=
    ¬G.Reachable c d ∧ (G.Reachable x c ∨ G.Reachable x d)

  let contact (G : SimpleGraph V) (a b c d : V) :=
    touch G a c d ∧ touch G b c d

  let solo (G : SimpleGraph V) (a b c d : V) :=
    touch G a c d ∧ ¬touch G b c d

  have mass_nonneg (L : Finset (Sym2 V)) (P : SimpleGraph V → Prop) :
      0 ≤ measure (fun _ => 1) L P := by
    apply sum_nonneg
    intro F _
    unfold forestActivity
    simp only [prod_const_one]
    split_ifs <;> norm_num

  have sharp_forest_bound (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : Finset (Sym2 V)) (simple : ∀ e ∈ L, ¬e.IsDiag) (a b c d : V) (ne : a ≠ b) :
      let Z := measure w L
      let z := Z (fun _ => True)
      let r := Z (fun G => ¬G.Reachable a b)
      let s := Z (fun G => ¬G.Reachable c d)
      let t := Z (fun G => bothOK G a b c d)
      let u := Z (fun G => contact G a b c d)
      let x := Z (fun G => solo G a b c d)
      let y := Z (fun G => solo G b a c d)
      (r*s-z*t-r*u)^2 ≤ r*(z-r)*((x+y)*u + x*y) :=
    sharp_forest_bound w hw L simple a b c d ne

  have four_counts (G : SimpleGraph V) (a b c d : V) (ha : s(a,b) ∈ G.edgeSet)
      (hc : s(c,d) ∈ G.edgeSet) (diff : s(a,b) ≠ s(c,d)) :
      let L := (G.edgeFinset.erase s(c,d)).erase s(a,b)
      let Z := measure (fun _ => 1) L
      let A := Z (fun _ => True)
      let B := Z (fun H => ¬H.Reachable a b)
      let C := Z (fun H => ¬H.Reachable c d)
      let D := Z (fun H => bothOK H a b c d)
      (numForests G ∅ : ℝ) = A + B + (C + D) ∧
      (numForests G {s(a,b)} : ℝ) = B + D ∧
      (numForests G {s(c,d)} : ℝ) = C + D ∧
      (numForests G {s(a,b),s(c,d)} : ℝ) = D :=
    four_counts G a b c d ha hc diff

  let L := (G.edgeFinset.erase s(c,d)).erase s(a,b)
  have h0 : ∀ e ∈ L, ¬ e.IsDiag := by
    intro e he
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp
      (mem_of_mem_erase (mem_of_mem_erase he)))
  have he : s(a,b) ∉ L := notMem_erase _ _
  have hf : s(c,d) ∉ L := by simp [L]
  have ne := (G.mem_edgeSet.mp ha).ne
  have nf := (G.mem_edgeSet.mp hc).ne
  let Z := measure (fun _ => 1) L
  let z := Z (fun _ => True)
  let r := fun i j => Z (fun H => ¬H.Reachable i j)
  let t := fun i j k l => Z (fun H => bothOK H i j k l)
  let w := Z (fun H => H.Reachable a b ∧ H.Reachable c d)
  let cross := fun i j => Z (fun H => ¬H.Reachable a b ∧ H.Reachable a i ∧ H.Reachable b j)
  let residual := fun i j k l =>
    let u := Z (fun H => contact H i j k l)
    let x := Z (fun H => solo H i j k l)
    let y := Z (fun H => solo H j i k l)
    r i j*u^2 < (z-r i j)*((x+y)*u+x*y)
  have resolve (i j k l : V) (n : i ≠ j) (neg : ¬residual i j k l) :
      z * t i j k l ≤ r i j * r k l := by
    let u := Z (fun H => contact H i j k l)
    let x := Z (fun H => solo H i j k l)
    let y := Z (fun H => solo H j i k l)
    exact exact_criterion z (r i j) (r k l) (t i j k l) u x y
      (mass_nonneg L (fun H => ¬H.Reachable i j)) (mass_nonneg L (fun H => contact H i j k l))
      (sharp_forest_bound (fun _ => 1) (fun _ => zero_le_one) L h0 i j k l n) (le_of_not_gt neg)
  have finish (i j k l : V) (hi : s(i,j) ∈ G.edgeSet) (hk : s(k,l) ∈ G.edgeSet)
      (neq : s(i,j) ≠ s(k,l)) (same : (G.edgeFinset.erase s(k,l)).erase s(i,j) = L)
      (q : z * t i j k l ≤ r i j * r k l) :
      numForests G {s(i,j),s(k,l)} * numForests G ∅ ≤
        numForests G {s(i,j)} * numForests G {s(k,l)} := by
    have A := four_counts G i j k l hi hk neq
    dsimp only at A
    rw [same] at A
    have p : (numForests G {s(i,j),s(k,l)} : ℝ) * numForests G ∅ ≤
        (numForests G {s(i,j)} : ℝ) * numForests G {s(k,l)} := by
      rw [A.1,A.2.1,A.2.2.1,A.2.2.2]
      change t i j k l * (z + r i j + (r k l + t i j k l)) ≤
        (r i j + t i j k l) * (r k l + t i j k l)
      linarith only [q]
    exact_mod_cast p
  by_cases h : residual c d a b
  case neg =>
    have ans := finish c d a b hc ha df.symm (Finset.erase_right_comm) (resolve c d a b nf h)
    rw [Set.pair_comm,mul_comm (numForests G {s(a,b)})]
    exact ans
  apply finish a b c d ha hc df rfl
  by_cases k : residual a b c d
  case neg => exact resolve a b c d ne k
  have covarianceBound : z*w ≤ (z-r a b)*(z-r c d) + z*(cross c d + cross d c) := by
    have non (i j : V) : 0 ≤ cross i j :=
      mass_nonneg L (fun H => ¬H.Reachable a b ∧ H.Reachable a i ∧ H.Reachable b j)
    rcases (non c d).eq_or_lt with x|x
    · exact h₁ V L h0 a b c d ne nf ac ad bc bd he hf k h (Or.inl x.symm)
    rcases (non d c).eq_or_lt with y|y
    · exact h₁ V L h0 a b c d ne nf ac ad bc bd he hf k h (Or.inr y.symm)
    exact h₂ V L h0 a b c d ne nf ac ad bc bd he hf k h x y
  have balance : z + t a b c d + (cross c d + cross d c) = r a b + r c d + w := by
    unfold z t cross r w Z measure
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro F _
    simp only [← mul_add,if_true]
    exact congrArg (fun d => forestActivity (fun _ => 1) F * d)
      (crossing_balance (fromEdgeSet (F : Set (Sym2 V))) a b c d ne)
  linarith only [covarianceBound,congrArg (fun u => z*u) balance]

lemma all_pairs (h₁ : H1) (h₂ : H2) (G : SimpleGraph V) (a b c d : V)
    (ha : s(a,b) ∈ G.edgeSet) (hc : s(c,d) ∈ G.edgeSet) (df : s(a,b) ≠ s(c,d)) :
    numForests G {s(a,b),s(c,d)} * numForests G ∅ ≤
       numForests G {s(a,b)} * numForests G {s(c,d)} := by
  by_cases ac : a = c
  · subst c
    exact incident_uniform G a b d ha hc df
  by_cases ad : a = d
  · subst d
    rw [Sym2.eq_swap (a := c) (b := a)] at hc df ⊢
    exact incident_uniform G a b c ha hc df
  by_cases bc : b = c
  · subst c
    rw [Sym2.eq_swap (a := a) (b := b)] at ha df ⊢
    exact incident_uniform G b a d ha hc df
  by_cases bd : b = d
  · subst d
    rw [Sym2.eq_swap (a := a) (b := b)] at ha df ⊢
    rw [Sym2.eq_swap (a := c) (b := b)] at hc df ⊢
    exact incident_uniform G b a c ha hc df
  exact separated h₁ h₂ G a b c d ha hc df ac ad bc bd

theorem main : H1 → H2 → type_of% @OMA.S_opg_negative_association_in_uniform_forests.main := by
  intro h₁ h₂ U inst G e f he hf diff
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d => exact all_pairs h₁ h₂ G a b c d he hf diff

end OMA.R_opg_negative_association_in_uniform_forests_R2
