import OMAStatements.S_mo_440608
import Mathlib

-- Problem: Does every infinite, connected, locally finite, vertex-transitive graph have a leafless spanning tree?
-- Credit: @wtho704
-- Uses: #88168, #1603736

/-!
# Double rays in locally finite graphs

We prove several sufficient conditions, including all nonunimodular cases.
The two copies of a vertex let one force an uphill edge and still achieve
degree two, by perfect matching. The edges not used for these uphill steps
pair the starts of one-way paths. We obtain full decompositions into
double-ray factors for bipartite regular graphs satisfying a finite degree
condition, and for every asymmetric undirected edge orbit.

Independently, expansion by a factor of two in open neighborhoods gives
a double-ray factor even with odd cycles. Hall gives two children per vertex,
globally distinct. Order the children so that both successor functions are
aperiodic, then use the second to pair the starting points for the first.

Reduction by degree leaves minimal balanced graphs with two finite
obstructions and no nonconstant height with homogeneous local increments.
One case is edge-transitive. In the other case the edges split into two
invariant sets with only finite components. The last two implications
from a double-ray factor to the remaining conclusions use note #88168.
-/

namespace OMA.R_mo_440608_R2
open SimpleGraph Finset MulAction Function
open scoped Classical
universe u
variable {V : Type u}

/-! ## Weighted Hall inequalities and matching -/

lemma weighted_hall (N : V → Finset V) (w : V → V → ℕ) (K : ℕ) (hk : 0 < K)
    (sym : ∀ x y, w x y = w y x)
    (cover : ∀ x y, 0 < w x y → y ∈ N x)
    (tot : ∀ x, ∑ y ∈ N x, w x y = K) :
    ∃ f : V → V, Injective f ∧ ∀ x, 0 < w x (f x) := by
  let T (x : V) := (N x).filter fun y => 0 < w x y
  have same (x : V) : ∑ y ∈ T x, w x y = K := by
    rw [← tot x]
    apply sum_subset (filter_subset _ _)
    intro y h hy
    by_contra hn
    exact hy (mem_filter.mpr ⟨h,Nat.pos_of_ne_zero hn⟩)
  have sub (x : V) (S : Finset V) (h : T x ⊆ S) : ∑ y ∈ S, w x y = K := by
    rw [← same x]
    symm
    apply sum_subset h
    intro y _ hy
    by_contra hn
    have p := Nat.pos_of_ne_zero hn
    exact hy (mem_filter.mpr ⟨cover x y p,p⟩)
  have hall (S : Finset V) : #S ≤ #(S.biUnion T) := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      #S * K = ∑ _x ∈ S, K := by simp
      _ = ∑ x ∈ S, ∑ y ∈ S.biUnion T, w x y :=
        sum_congr rfl fun x hx => (sub x _ (subset_biUnion_of_mem T hx)).symm
      _ = ∑ y ∈ S.biUnion T, ∑ x ∈ S, w y x := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sym x y
      _ ≤ ∑ _y ∈ S.biUnion T, K := by
        refine sum_le_sum fun y _ => ?_
        rw [← sub y (S ∪ T y) subset_union_right]
        exact sum_le_sum_of_subset subset_union_left
      _ = #(S.biUnion T) * K := by simp
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  exact ⟨f,hf,fun x => (mem_filter.mp (h x)).2⟩

lemma regular_matching (N : V → Finset V) (w : V → V → ℕ) (K : ℕ) (hk : 0 < K)
    (sym : ∀ x y, w x y = w y x)
    (cover : ∀ x y, 0 < w x y → y ∈ N x)
    (tot : ∀ x, ∑ y ∈ N x, w x y = K)
    (P : V → Prop) (flip : ∀ x y, 0 < w x y → (P y ↔ ¬P x)) :
    ∃ M : V → V, Involutive M ∧ ∀ x, 0 < w x (M x) := by
  obtain ⟨f,hf,h⟩ := weighted_hall N w K hk sym cover tot
  obtain ⟨g,hg,hpos⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hf
    (fun x y => 0 < w x y) h (fun y => (sym _ y).symm ▸ h y)
  let e := Equiv.ofBijective g hg
  have hp (x : V) : 0 < w x (e x) := hpos x
  have hm (x : V) : 0 < w x (e.symm x) := by
    rw [sym]
    simpa using hp (e.symm x)
  refine ⟨fun x => if P x then e x else e.symm x, ?_, ?_⟩
  · intro x
    by_cases hx : P x
    · have h' := (flip x _ (hp x)).not.mpr (not_not.mpr hx)
      simp [hx,h']
    · have h' := (flip x _ (hm x)).mpr hx
      simp [hx,h']
  · intro x
    dsimp only
    split
    · exact hp x
    · exact hm x

/-! ## Factorization with integer edge multiplicities -/

lemma regular_factorization [DecidableEq V] (N : V → Finset V) (P : V → Prop)
    (k : ℕ) (w : V → V → ℕ)
    (sym : ∀ x y, w x y = w y x)
    (cover : ∀ x y, 0 < w x y → y ∈ N x)
    (tot : ∀ x, ∑ y ∈ N x, w x y = k)
    (flip : ∀ x y, 0 < w x y → (P y ↔ ¬P x)) :
    ∃ M : Fin k → V → V, (∀ i, Involutive (M i)) ∧
      (∀ i x, 0 < w x (M i x)) ∧
      ∀ x y, ∑ i, (if M i x = y then 1 else 0 : ℕ) = w x y := by
  induction k generalizing w with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun x y => ?_⟩
    simp only [Finset.univ_eq_empty, sum_empty]
    by_contra ne
    have p := Nat.pos_of_ne_zero (Ne.symm ne)
    have h := single_le_sum (f := w x) (fun z _ => Nat.zero_le _) (cover x y p)
    rw [tot] at h
    omega
  | succ k ih =>
    obtain ⟨f,inv,hf⟩ := regular_matching N w _ (Nat.succ_pos k) sym cover tot P flip
    let v (x y : V) := w x y - if f x = y then 1 else 0
    have eq (x y : V) : (if f x = y then 1 else 0) + v x y = w x y := by
      unfold v
      refine Nat.add_sub_of_le ?_
      split
      · next e => rw [← e]; exact hf x
      · exact Nat.zero_le _
    have sub (x y : V) : v x y ≤ w x y := Nat.sub_le _ _
    have sy (x y : V) : v x y = v y x := by
      have e : f x = y ↔ f y = x := by
        constructor
        · rintro rfl
          exact inv x
        · rintro rfl
          exact inv y
      simp only [v,e,sym x y]
    have tv (x : V) : ∑ y ∈ N x, v x y = k := by
      have h := tot x
      have t : ∑ y ∈ N x, ((if f x = y then 1 else 0) + v x y) = k+1 :=
        (sum_congr rfl (fun y _ => eq x y)).trans h
      rw [sum_add_distrib,sum_ite_eq_of_mem (N x) (f x) (fun _ => (1 : ℕ)) (cover x _ (hf x))] at t
      omega
    obtain ⟨M,invM,hm,cnt⟩ := ih v sy
      (fun x y h => cover x y (h.trans_le (sub x y))) tv
      (fun x y h => flip x y (h.trans_le (sub x y)))
    refine ⟨Fin.cons f M,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact inv
      · next j => exact invM j
    · intro i x
      cases i using Fin.cases
      · exact hf x
      · next j => exact (hm j x).trans_le (sub _ _)
    · intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, cnt]
      exact eq x y

/-! ## Allocation to the two copies of a vertex -/

lemma incidence_sum (A B : Finset V) (c : ℕ) :
    ∑ z ∈ A ∪ B, (if z ∈ A then c else 0) = #A * c := by
  rw [← sum_filter]
  have he : {z ∈ A ∪ B | z ∈ A} = A := by ext; simp
  rw [he]
  simp

lemma port_allocation (S : Finset V) (m r : ℕ) (hr : r ≤ #S * m) :
    ∃ a : V → Bool → ℕ, (∀ y, a y false + a y true = if y ∈ S then m else 0) ∧
      ∑ y ∈ S, a y false = r := by
  have bound : r ≤ #(S ×ˢ range m) := by rwa [card_product,card_range]
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq bound
  let k (y : V) := ∑ i ∈ range m, if (y,i) ∈ T then (1 : ℕ) else 0
  have le (y : V) : k y ≤ m := by
    dsimp only [k]
    simpa only [sum_boole, Nat.cast_id, card_range] using
      (card_filter_le (range m) (fun i => (y,i) ∈ T))
  have zero (y : V) (hy : y ∉ S) : k y = 0 := by
    apply sum_eq_zero
    intro i _
    exact if_neg (fun h => hy (mem_product.mp (sub h)).1)
  refine ⟨fun y b => if b then (if y ∈ S then m else 0) - k y else k y,?_,?_⟩
  · intro y
    simp only [Bool.false_eq_true,if_false,if_true]
    apply Nat.add_sub_of_le
    split
    · exact le y
    · next hy => exact (zero y hy).le
  · simp only [Bool.false_eq_true,if_false,k]
    rw [← sum_product',← card_eq_sum_ite sub,card]

lemma port_factorization (O I : V → Finset V) (rev : ∀ x y, y ∈ O x ↔ x ∈ I y)
    (m r : ℕ) (cap : ∀ x, r ≤ #(O x) * m)
    (size : ∀ x, #(O x) * m + #(I x) * m = 2 * r)
    (P : V → Prop) (flip : ∀ x y, y ∈ O x → (P y ↔ ¬ P x)) :
    ∃ M : Fin r → V × Bool → V × Bool, (∀ i, Involutive (M i)) ∧
      (∀ i p, ((M i p).2 = true ∧ (M i p).1 ∈ O p.1) ∨
        (p.2 = true ∧ (M i p).1 ∈ I p.1)) ∧
      ∀ x y, y ∈ O x → x ∉ O y →
        (∑ i, if (M i (y,true)).1 = x then 1 else 0 : ℕ) = m := by
  choose a ha ht using fun x => port_allocation (O x) m r (cap x)
  let w (p q : V × Bool) :=
    (if q.2 then a p.1 q.1 p.2 else 0) +
    (if p.2 then a q.1 p.1 q.2 else 0)
  let N (p : V × Bool) := (O p.1 ∪ I p.1) ×ˢ (Finset.univ : Finset Bool)
  have sym (p q : V × Bool) : w p q = w q p := add_comm _ _
  have zero (x y : V) (hy : y ∉ O x) (b : Bool) : a x y b = 0 := by
    have e := ha x y
    rw [if_neg hy] at e
    cases b <;> omega
  have supp (p q : V × Bool) (hw : 0 < w p q) :
      (q.2 = true ∧ q.1 ∈ O p.1) ∨ (p.2 = true ∧ q.1 ∈ I p.1) := by
    by_contra! hn
    have eo : (if q.2 then a p.1 q.1 p.2 else 0) = 0 := by
      split
      · next h => exact zero _ _ (hn.1 h) _
      · rfl
    have ei : (if p.2 then a q.1 p.1 q.2 else 0) = 0 := by
      split
      · next h => exact zero _ _ (mt (rev _ _).mp (hn.2 h)) _
      · rfl
    simp only [w,eo,ei,add_zero,lt_self_iff_false] at hw
  have cover (p q : V × Bool) (hw : 0 < w p q) : q ∈ N p :=
    mem_product.mpr ⟨mem_union.mpr ((supp _ _ hw).imp And.right And.right),mem_univ _⟩
  have turns (p q : V × Bool) (hw : 0 < w p q) : P q.1 ↔ ¬ P p.1 := by
    rcases supp _ _ hw with u|v
    · exact flip _ _ u.2
    · rw [flip _ _ ((rev _ _).mpr v.2),not_not]
  have tot (p : V × Bool) : ∑ q ∈ N p, w p q = r := by
    rcases p with ⟨x,b⟩
    let U := O x ∪ I x
    have sf : ∑ y ∈ U, a x y false = r := by
      rw [← ht x]
      exact (sum_subset subset_union_left (fun y _ hy => zero x y hy false)).symm
    have st : ∑ y ∈ U, a x y false + ∑ y ∈ U, a x y true = #(O x) * m := by
      rw [← sum_add_distrib]
      simp_rw [ha]
      exact incidence_sum _ _ _
    have si : ∑ y ∈ U, a y x false + ∑ y ∈ U, a y x true = #(I x) * m := by
      rw [← sum_add_distrib]
      simp_rw [ha,rev]
      dsimp [U]
      rw [union_comm]
      exact incidence_sum _ _ _
    dsimp only [N]
    rw [sum_product]
    cases b
    · simpa only [Fintype.sum_bool,w,Bool.false_eq_true,if_false,if_true,add_zero] using sf
    · simp only [Fintype.sum_bool,w,Bool.false_eq_true,if_false,if_true,sum_add_distrib,sum_const_zero]
      unfold U at sf st si
      have := size x
      omega
  obtain ⟨M,inv,pos,cnt⟩ := regular_factorization N (fun p => P p.1) r w sym cover tot turns
  refine ⟨M,inv,fun i p => supp _ _ (pos i p),?_⟩
  intro x y hy hx
  have split (p : V × Bool) : (if p.1 = x then 1 else 0 : ℕ) =
      (if p = (x,false) then 1 else 0) + (if p = (x,true) then 1 else 0) := by
    rcases p with ⟨z,_|_⟩ <;> simp
  simp_rw [split, sum_add_distrib]
  refine (congrArg₂ (· + ·) (cnt (y,true) (x,false)) (cnt (y,true) (x,true))).trans ?_
  simpa only [w,Bool.false_eq_true,if_false,if_true,zero y x hx,zero_add,if_pos hy] using ha x y

/-! ## Splicing one-way paths -/

lemma join_paths_strict (G : SimpleGraph V) (h : V → ℝ) (f b : V → V)
    (hf : ∀ v, G.Adj v (f v)) (hb : ∀ v, G.Adj v (b v))
    (rise : ∀ v, h v < h (f v))
    (left : LeftInverse b f)
    (pair : ∀ v, f (b v) ≠ v →
      b (b v) = v ∧ f (b (b v)) ≠ b v ∧ h (b v) ≠ h v) :
    ∃ (g : Equiv.Perm V) (L : V → ℝ), ∀ v, G.Adj v (g v) ∧ L v < L (g v) := by
  -- Reverse exactly those forward rays that start at the lower member of a pair.
  let R (v : V) := ∃ (s : V) (n : ℕ), f (b s) ≠ s ∧ h s < h (b s) ∧ f^[n] s = v
  have keep (v : V) : R (f v) ↔ R v := by
    constructor
    · rintro ⟨s,(_|n),hs,lt,eq⟩
      · change s = f v at eq
        subst s
        exact False.elim (hs (congrArg f (left v)))
      · rw [iterate_succ_apply'] at eq
        exact ⟨s,n,hs,lt,left.injective eq⟩
    · rintro ⟨s,n,hs,lt,rfl⟩
      exact ⟨s,n+1,hs,lt,iterate_succ_apply' _ _ _⟩
  have source (v : V) (hv : f (b v) ≠ v) : R v ↔ h v < h (b v) := by
    refine ⟨?_,fun lt => ⟨v,0,hv,lt,rfl⟩⟩
    rintro ⟨s,(_|n),_,lt,rfl⟩
    · exact lt
    · rw [iterate_succ_apply'] at hv
      exact False.elim (hv (congrArg f (left _)))
  have cross (v : V) (hv : f (b v) ≠ v) : b (b v) = v ∧ (R (b v) ↔ ¬ R v) := by
    obtain ⟨e,t,n⟩ := pair v hv
    refine ⟨e,?_⟩
    rw [source _ t,source _ hv,e]
    exact lt_iff_not_ge.trans (by simp [le_iff_lt_or_eq,n.symm])
  let g (v : V) := if R v then b v else f v
  let j (v : V) := if R v then f v else b v
  have ji : LeftInverse j g := by
    intro x
    by_cases hr : R x
    · by_cases t : f (b x) = x
      · have k := (keep (b x)).mp (t.symm ▸ hr)
        simp [g,j,hr,k,t]
      · obtain ⟨e,k⟩ := cross x t
        simp [g,j,hr,k,e]
    · simp [g,j,hr,keep,left x]
  have ij : RightInverse j g := by
    intro x
    by_cases hr : R x
    · simp [g,j,hr,keep,left x]
    · by_cases t : f (b x) = x
      · have k : ¬R (b x) := fun z => hr (t ▸ (keep _).mpr z)
        simp [g,j,hr,k,t]
      · obtain ⟨e,k⟩ := cross x t
        simp [g,j,hr,k,e]
  let L (v : V) := if R v then -Real.exp (h v) else Real.exp (h v)
  refine ⟨⟨g,j,ji,ij⟩,L,fun x => ?_⟩
  change G.Adj x (g x) ∧ L x < L (g x)
  constructor
  · unfold g
    split
    · exact hb x
    · exact hf x
  · by_cases hr : R x
    · by_cases t : f (b x) = x
      · have k := (keep (b x)).mp (t.symm ▸ hr)
        have r := rise (b x)
        rw [t] at r
        simp only [g, L, if_pos hr, if_pos k, neg_lt_neg_iff,Real.exp_lt_exp]
        exact r
      · obtain ⟨e,k⟩ := cross x t
        have rn : ¬R (b x) := fun a => k.mp a hr
        simp only [g,L,if_pos hr,if_neg rn]
        exact lt_trans (neg_neg_of_pos (Real.exp_pos _)) (Real.exp_pos _)
    · have rn : ¬R (f x) := mt (keep x).mp hr
      simp only [g,L,if_neg hr,if_neg rn,Real.exp_lt_exp]
      exact rise x

/-! ## Indexing infinite orbits -/

lemma lines_of_increase (G : SimpleGraph V) (g : Equiv.Perm V) (L : V → ℝ)
    (hg : ∀ x, G.Adj x (g x) ∧ L x < L (g x)) :
    ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  let S := Equiv.Perm.SameCycle.setoid g
  let C := Quotient S
  let F (p : C × ℤ) := (g ^ p.2) (Quotient.out p.1)
  have link (c : C) (i : ℤ) : F (c,i+1) = g (F (c,i)) := by
    change (g ^ (i+1)) c.out = g ((g ^ i) c.out)
    rw [add_comm,zpow_one_add,Equiv.Perm.mul_apply]
  have mon (c : C) : StrictMono (fun i : ℤ => L (F (c,i))) := by
    apply strictMono_int_of_lt_succ
    intro i
    rw [link]
    exact (hg _).2
  have rep (c : C) (i : ℤ) : Quotient.mk S (F (c,i)) = c := by
    apply Eq.trans _ (Quotient.out_eq c)
    exact Quotient.sound (show g.SameCycle (F (c,i)) c.out from
      (show g.SameCycle c.out (F (c,i)) from ⟨i,rfl⟩).symm)
  have inj : Injective F := by
    rintro ⟨c,i⟩ ⟨d,j⟩ he
    have eq : c = d := (rep c i).symm.trans ((congrArg (Quotient.mk S) he).trans (rep d j))
    subst d
    exact Prod.ext rfl ((mon c).injective (congrArg L he))
  have surj : Surjective F := by
    intro v
    let c : C := Quotient.mk S v
    have same : g.SameCycle c.out v := Quotient.exact (Quotient.out_eq c)
    obtain ⟨i,hi⟩ := same
    exact ⟨(c,i),hi⟩
  refine ⟨C,Equiv.ofBijective F ⟨inj,surj⟩,fun c i => ?_⟩
  change G.Adj (F (c,i)) (F (c,i+1))
  rw [link]
  exact (hg _).1

lemma lines_of_ports_strict (G : SimpleGraph V) (O I : V → Finset V)
    (rev : ∀ v w, w ∈ O v ↔ v ∈ I w)
    (adj : ∀ v w, w ∈ O v → G.Adj v w)
    (h : V → ℝ) (rise : ∀ v w, w ∈ O v → h v < h w)
    (M : V × Bool → V × Bool) (inv : Involutive M)
    (hm : ∀ p, ((M p).2 = true ∧ (M p).1 ∈ O p.1) ∨
        (p.2 = true ∧ (M p).1 ∈ I p.1)) :
    ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  let f (v : V) := (M (v,false)).1
  let b (v : V) := (M (v,true)).1
  have hf (v : V) : M (v,false) = (f v,true) ∧ f v ∈ O v := by
    have e := (hm (v,false)).resolve_right (by simp)
    exact ⟨Prod.ext rfl e.1,e.2⟩
  have back (v : V) : M (f v,true) = (v,false) := by
    rw [← (hf v).1,inv (v,false)]
  have hb (v : V) : b v ∈ O v ∨ v ∈ O (b v) := by
    rcases hm (v,true) with e|e
    · exact Or.inl e.2
    · exact Or.inr ((rev _ _).mpr e.2)
  have other (v : V) : G.Adj v (b v) := by
    rcases hb v with e|e
    · exact adj _ _ e
    · exact (adj _ _ e).symm
  have left : LeftInverse b f := fun v => congrArg Prod.fst (back v)
  have pair (v : V) (hv : f (b v) ≠ v) :
      b (b v) = v ∧ f (b (b v)) ≠ b v ∧ h (b v) ≠ h v := by
    have t : M (v,true) = (b v,true) := by
      refine Prod.ext rfl ?_
      by_contra ne
      have e : M (v,true) = (b v,false) := Prod.ext rfl (Bool.eq_false_iff.mpr ne)
      apply hv
      unfold f
      rw [← e,inv (v,true)]
    have u : M (b v,true) = (v,true) := by rw [← t,inv (v,true)]
    refine ⟨congrArg Prod.fst u,?_,?_⟩
    · intro eq
      have eq' := back (b (b v))
      rw [eq,u] at eq'
      have bad : true = false := congrArg Prod.snd eq'
      cases bad
    · rcases hb v with e|e
      · have ht := rise _ _ e
        exact ne_of_gt ht
      · have ht := rise _ _ e
        exact ne_of_lt ht
  obtain ⟨g,L,hg⟩ := join_paths_strict G h f b (fun v => adj _ _ (hf v).2)
    other (fun v => rise _ _ (hf v).2) left pair
  exact lines_of_increase G g L hg

/-! ## The edges in a single factor -/

lemma port_factor (O I : V → Finset V) (rev : ∀ x y, y ∈ O x ↔ x ∈ I y)
    (h : V → ℝ) (rise : ∀ v w, w ∈ O v → h v < h w)
    (M : V × Bool → V × Bool) (inv : Involutive M)
    (hm : ∀ p, ((M p).2 = true ∧ (M p).1 ∈ O p.1) ∨
        (p.2 = true ∧ (M p).1 ∈ I p.1)) :
    ∃ F : SimpleGraph V,
      (∀ v w, F.Adj v w → w ∈ O v ∨ v ∈ O w) ∧
      (∀ v w, w ∈ O v → (F.Adj v w ↔ (M (w,true)).1 = v)) ∧
      (∀ v, ∃ a b, ∀ w, F.Adj v w ↔ w = a ∨ w = b) ∧
      ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, F.Adj (e (c, i)) (e (c, i + 1)) := by
  let R (v w : V) := ∃ b, (M (v,b)).1 = w
  have sy (v w : V) (hw : R v w) : R w v := by
    obtain ⟨b,rfl⟩ := hw
    refine ⟨(M (v,b)).2,?_⟩
    exact congrArg Prod.fst (inv (v,b))
  have sub (v w : V) (hw : R v w) : w ∈ O v ∨ v ∈ O w := by
    obtain ⟨b,rfl⟩ := hw
    rcases hm (v,b) with e|e
    · exact Or.inl e.2
    · exact Or.inr ((rev _ _).mpr e.2)
  let F : SimpleGraph V :=
    { Adj := R
      symm := ⟨sy⟩
      loopless := ⟨fun v a => (lt_irrefl _) (rise v v ((sub v v a).elim id id))⟩ }
  refine ⟨F,sub,?_,?_,?_⟩
  · intro v w hw
    refine ⟨?_,fun e => sy _ _ ⟨true,e⟩⟩
    intro a
    obtain ⟨b,e⟩ := sy v w a
    rcases hm (w,b) with t|t
    · have hin : v ∈ O w := e ▸ t.2
      exact False.elim ((rise v w hw).asymm (rise w v hin))
    · have ht : b = true := t.1
      rwa [← ht]
  · intro v
    refine ⟨(M (v,false)).1,(M (v,true)).1,fun w => ?_⟩
    constructor
    · rintro ⟨(_|_),rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  · let out (v : V) := (O v).filter (fun w => F.Adj v w)
    let inn (w : V) := (I w).filter (fun v => F.Adj v w)
    have r (v w : V) : w ∈ out v ↔ v ∈ inn w := by
      simp only [out,inn,mem_filter,rev]
    apply lines_of_ports_strict F out inn r (fun _ _ hz => (mem_filter.mp hz).2)
      h (fun _ _ hz => rise _ _ (mem_filter.mp hz).1) M inv
    rintro ⟨v,b⟩
    have a : F.Adj v (M (v,b)).1 := ⟨b,rfl⟩
    rcases hm (v,b) with e|e
    · exact Or.inl ⟨e.1,mem_filter.mpr ⟨e.2,a⟩⟩
    · exact Or.inr ⟨e.1,mem_filter.mpr ⟨e.2,a.symm⟩⟩

lemma exact_factor_edges (F : SimpleGraph V)
    (deg : ∀ v, ∃ a b, ∀ w, F.Adj v w ↔ w = a ∨ w = b)
    {C : Type u} (e : C × ℤ ≃ V)
    (edges : ∀ c i, F.Adj (e (c, i)) (e (c, i + 1))) :
    ∀ c i w, F.Adj (e (c,i)) w ↔ w = e (c,i-1) ∨ w = e (c,i+1) := by
  intro c i w
  obtain ⟨a,b,ab⟩ := deg (e (c,i))
  have l : F.Adj (e (c,i)) (e (c,i-1)) := by simpa using (edges c (i-1)).symm
  have r := edges c i
  have ne : e (c,i-1) ≠ e (c,i+1) := by
    intro eq
    have h := congrArg Prod.snd (e.injective eq)
    dsimp at h
    omega
  have l' := (ab _).mp l
  have r' := (ab _).mp r
  rw [ab]
  grind

/-! ## Decomposition given a height -/

theorem uphill_factorization (G : SimpleGraph V) (O I : V → Finset V)
    (rev : ∀ v w, w ∈ O v ↔ v ∈ I w)
    (edges : ∀ x y, G.Adj x y ↔ y ∈ O x ∨ x ∈ O y)
    (P : V → Prop) (color : ∀ v w, G.Adj v w → (P w ↔ ¬P v))
    (h : V → ℝ) (rise : ∀ x y, y ∈ O x → h x < h y)
    (m r : ℕ) (cap : ∀ x, r ≤ #(O x) * m)
    (size : ∀ x, #(O x) * m + #(I x) * m = 2*r) :
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y then m else 0 := by
  have flip (x y : V) (a : y ∈ O x) := color x y ((edges _ _).mpr (Or.inl a))
  obtain ⟨M,inv,hm,num⟩ := port_factorization O I rev m r cap size P flip
  choose F sub iff deg lines using fun i => port_factor O I rev h rise (M i) (inv i) (hm i)
  have cnt (x y : V) (a : y ∈ O x) : #{i | (F i).Adj x y} = m := by
    have ne : x ∉ O y := fun b => (rise x y a).asymm (rise y x b)
    have eq : {i ∈ (univ : Finset (Fin r)) | (F i).Adj x y} =
        {i ∈ (univ : Finset (Fin r)) | (M i (y,true)).1 = x} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff i x y a]
    rw [eq]
    simpa only [sum_boole,Nat.cast_id] using num x y a ne
  refine ⟨F,?_,?_⟩
  · intro i
    obtain ⟨C,e,t⟩ := lines i
    exact ⟨C,e,exact_factor_edges (F i) (deg i) e t⟩
  · intro x y
    split
    · next a =>
      rcases (edges x y).mp a with u|v
      · exact cnt x y u
      · have eq : {i ∈ (univ : Finset (Fin r)) | (F i).Adj x y} = {i ∈ (univ : Finset (Fin r)) | (F i).Adj y x} := by
          ext i
          simp only [mem_filter,mem_univ,true_and]
          exact (F i).adj_comm x y
        rw [eq]
        exact cnt y x v
    · next a =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => a ((edges _ _).mpr (sub i _ _ (mem_filter.mp hi).2))

theorem regular_height_factorization (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (P : V → Prop) (color : ∀ x y, G.Adj x y → (P y ↔ ¬P x))
    (h : V → ℝ) (proper : ∀ x y, G.Adj x y → h x ≠ h y)
    (m r : ℕ) (size : ∀ x, (G.neighborSet x).ncard * m = 2*r)
    (up : ∀ x, r ≤ {y | G.Adj x y ∧ h x < h y}.ncard * m) :
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y then m else 0 := by
  let N (x : V) := (loc x).toFinset
  let O (x : V) := (N x).filter fun y => h x < h y
  let I (x : V) := (N x).filter fun y => ¬ h x < h y
  have out (x y : V) : y ∈ O x ↔ G.Adj x y ∧ h x < h y := by
    simp only [O,N,mem_filter,Set.Finite.mem_toFinset,mem_neighborSet]
  have rev (v w : V) : w ∈ O v ↔ v ∈ I w := by
    simp only [out,I,N,mem_filter,Set.Finite.mem_toFinset,mem_neighborSet,not_lt]
    constructor
    · exact fun ⟨a,b⟩ => ⟨a.symm,b.le⟩
    · exact fun ⟨a,b⟩ => ⟨a.symm,b.lt_of_ne (proper _ _ a.symm)⟩
  have edges (x y : V) : G.Adj x y ↔ y ∈ O x ∨ x ∈ O y := by
    rw [out,out]
    constructor
    · intro a
      exact (lt_or_gt_of_ne (proper _ _ a)).imp (fun b => ⟨a,b⟩) (fun b => ⟨a.symm,b⟩)
    · exact fun a => a.elim And.left (fun b => b.1.symm)
  apply uphill_factorization G O I rev edges P color h
    (fun x y e => ((out x y).mp e).2) m r
  · intro x
    have eq : (O x : Set V) = {y | G.Adj x y ∧ h x < h y} := by
      ext y
      exact out x y
    simpa only [← eq,Set.ncard_coe_finset] using up x
  · intro x
    have count : #(O x) + #(I x) = #(N x) := card_filter_add_card_filter_not _
    rw [← add_mul,count,← Set.ncard_eq_toFinset_card _ (loc x)]
    exact size x

/-! ## Ordering finite subgraphs by successive deletions -/

lemma order_finite_pieces (N : V → Finset V) (m r : ℕ)
    (thin : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(S ∩ N v) * m ≤ r)
    (S : Finset V) :
    ∃ f : V → ℕ, (∀ v ∈ S, f v < #S) ∧ Set.InjOn f S ∧
      ∀ v ∈ S, #{w ∈ S ∩ N v | f w < f v} * m ≤ r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hdeg⟩ := thin S hn
      let T := S.erase x
      obtain ⟨f,bnd,inj,deg⟩ := ih T (erase_ssubset hx)
      let g (v : V) := if v = x then #T else f v
      have ext (v : V) (hv : v ∈ S) (ne : v ≠ x) : v ∈ T ∧ g v = f v :=
        ⟨mem_erase.mpr ⟨ne,hv⟩,if_neg ne⟩
      have top : #T < #S := card_lt_card (erase_ssubset hx)
      have peak : g x = #T := if_pos rfl
      refine ⟨g,?_,?_,?_⟩
      · intro v hv
        by_cases h : v = x
        · rwa [h,peak]
        · rw [(ext v hv h).2]
          exact (bnd v (ext v hv h).1).trans top
      · intro v hv w hw e
        by_cases a : v = x <;> by_cases b : w = x
        · exact a.trans b.symm
        · rw [a,peak,(ext w hw b).2] at e
          exact False.elim ((bnd w (ext w hw b).1).ne e.symm)
        · rw [b,peak,(ext v hv a).2] at e
          exact False.elim ((bnd v (ext v hv a).1).ne e)
        · rw [(ext v hv a).2,(ext w hw b).2] at e
          exact inj (ext v hv a).1 (ext w hw b).1 e
      · intro v hv
        by_cases h : v = x
        · subst v
          exact (Nat.mul_le_mul_right m (card_filter_le _ _)).trans hdeg
        · obtain ⟨hv',eg⟩ := ext v hv h
          refine le_trans (Nat.mul_le_mul_right m (card_le_card ?_)) (deg v hv')
          intro w hw
          obtain ⟨hw,lt⟩ := mem_filter.mp hw
          obtain ⟨hw,adj⟩ := mem_inter.mp hw
          have ne : w ≠ x := by
            intro e
            rw [e,peak,eg] at lt
            exact lt.asymm (bnd v hv')
          obtain ⟨hw',ew⟩ := ext w hw ne
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hw',adj⟩, by rwa [ew,eg] at lt⟩
    · have := not_nonempty_iff_eq_empty.mp hn
      subst S
      exact ⟨fun _ => 0, by simp⟩

/-! ## Passing to a global order -/

open Filter

lemma compact_order [Countable V] (f : Finset V → V → ℕ)
    (inj : ∀ S, Set.InjOn (f S) S) :
    ∃ h : V → ℝ, Injective h ∧ ∀ T : Finset V, ∃ S : Finset V, T ⊆ S ∧
      ∀ v ∈ T, ∀ w ∈ T, h v < h w ↔ f S v < f S w := by
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have contain (t : Finset V) : ∀ᶠ s in (U : Filter (Finset V)), t ⊆ s :=
    (eventually_finset_atTop_subset t).filter_mono (Ultrafilter.of_le _)
  have mem (x : V) : ∀ᶠ s in (U : Filter (Finset V)), x ∈ s :=
    (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
  let R (x y : V) := ∀ᶠ s in (U : Filter (Finset V)), f s x ≤ f s y
  have trans (x y z : V) (a : R x y) (b : R y z) : R x z :=
    (a.and b).mono fun _ h => h.1.trans h.2
  have anti (x y : V) (a : R x y) (b : R y x) : x = y := by
    obtain ⟨s,⟨u,v⟩,hx,hy⟩ := ((a.and b).and ((mem x).and (mem y))).exists
    exact inj s hx hy (le_antisymm u v)
  have total (x y : V) : R x y ∨ R y x :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun s => le_total (f s x) (f s y))
  let L : LinearOrder V := {
    le := R
    le_refl := fun _ => Eventually.of_forall fun _ => le_rfl
    le_trans := trans
    le_antisymm := anti
    le_total := total
    toDecidableLE := Classical.decRel R }
  obtain ⟨h⟩ : Nonempty (V ↪o ℝ) := Order.embedding_from_countable_to_dense V ℝ
  have agrees (x y : V) : ∀ᶠ s in (U : Filter (Finset V)), h x < h y ↔ f s x < f s y := by
    by_cases a : h x < h y
    · have b : ¬ R y x := not_le.mpr (h.lt_iff_lt.mp a)
      have e : ∀ᶠ S in (U : Filter (Finset V)), ¬ f S y ≤ f S x :=
        Ultrafilter.eventually_not.mpr b
      exact e.mono (fun _ hn => iff_of_true a (lt_of_not_ge hn))
    · have b : R y x := le_of_not_gt (mt h.lt_iff_lt.mpr a)
      exact b.mono (fun _ hz => iff_of_false a (not_lt.mpr hz))
  refine ⟨h,h.injective,fun T => ?_⟩
  have good : ∀ᶠ s in (U : Filter (Finset V)), ∀ v ∈ T, ∀ w ∈ T, h v < h w ↔ f s v < f s w :=
    (T.eventually_all).mpr fun v _ => (T.eventually_all).mpr fun w _ => agrees v w
  exact ((contain T).and good).exists

/-! ## The finite degree criterion -/

lemma few_lower [Countable V] (N : V → Finset V) (m r : ℕ)
    (thin : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(S ∩ N v) * m ≤ r) :
    ∃ h : V → ℝ, Injective h ∧ ∀ x, #{w ∈ N x | h w < h x} * m ≤ r := by
  choose f _ inj small using order_finite_pieces N m r thin
  obtain ⟨h,hi,app⟩ := compact_order f inj
  refine ⟨h,hi,fun x => ?_⟩
  obtain ⟨S,sub,agree⟩ := app (insert x (N x))
  have mem := mem_insert_self x (N x)
  refine le_trans (Nat.mul_le_mul_right m (card_le_card ?_)) (small S x (sub mem))
  intro w hw
  obtain ⟨hw,lt⟩ := mem_filter.mp hw
  have e : w ∈ insert x (N x) := mem_insert.mpr (Or.inr hw)
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨sub e,hw⟩,(agree w e x mem).mp lt⟩

/-- Every finite part has a vertex with at most half its neighbors inside.
For even degree take m = 1. In general take m = 2 and r equal to the degree. -/
theorem sparse_factorization [Countable V] (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (P : V → Prop) (color : ∀ v w, G.Adj v w → (P w ↔ ¬P v))
    (m r : ℕ) (size : ∀ x, (G.neighborSet x).ncard * m = 2*r)
    (thin : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #{y ∈ S | G.Adj x y} * m ≤ r) :
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y then m else 0 := by
  let N (v : V) := (loc v).toFinset
  have low (S : Finset V) (hS : S.Nonempty) : ∃ v ∈ S, #(S ∩ N v) * m ≤ r := by
    obtain ⟨v,hv,t⟩ := thin S hS
    have eq : S ∩ N v = {w ∈ S | G.Adj v w} := by
      ext w
      simp only [N,mem_inter,mem_filter,Set.Finite.mem_toFinset,mem_neighborSet]
    exact ⟨v,hv,eq.symm ▸ t⟩
  obtain ⟨h,hi,bnd⟩ := few_lower N m r low
  have proper (x y : V) (e : G.Adj x y) : h x ≠ h y := hi.ne e.ne
  apply regular_height_factorization G loc P color h proper m r size
  intro x
  have split : #{y ∈ N x | h y < h x} + #{y ∈ N x | h x < h y} = #(N x) := by
    have eq : {y ∈ N x | h x < h y} = {y ∈ N x | ¬ h y < h x} := by
      ext y
      simp only [mem_filter]
      apply and_congr_right
      intro a
      have b : G.Adj x y := (loc x).mem_toFinset.mp a
      exact ⟨fun e => e.asymm, fun e => (le_of_not_gt e).lt_of_ne (proper _ _ b)⟩
    rw [eq]
    exact card_filter_add_card_filter_not _
  have eq : {y | G.Adj x y ∧ h x < h y} =
      (↑{y ∈ N x | h x < h y} : Set V) := by
    ext y
    simp only [N,mem_coe,mem_filter,Set.Finite.mem_toFinset,mem_neighborSet,Set.mem_ofPred_eq]
  rw [eq,Set.ncard_coe_finset]
  have sz : #(N x) * m = 2*r := by
    rw [← Set.ncard_eq_toFinset_card _ (loc x)]
    exact size x
  rw [← split,add_mul] at sz
  have := bnd x
  omega

/-! ## Odd degree and a prescribed matching -/

lemma match_regular (G : SimpleGraph V) (loc : ∀ x, (G.neighborSet x).Finite)
    (P : V → Prop) (color : ∀ v w, G.Adj v w → (P w ↔ ¬P v))
    (d : ℕ) (pos : 0 < d) (size : ∀ x, (G.neighborSet x).ncard = d) :
    ∃ M : V → V, Involutive M ∧ ∀ x, G.Adj x (M x) := by
  let N (x : V) := (loc x).toFinset
  let w (x y : V) := if G.Adj x y then (1 : ℕ) else 0
  have sy (x y : V) : w x y = w y x := by simp only [w,G.adj_comm x y]
  have supp (x y : V) (h : 0 < w x y) : G.Adj x y := by
    by_contra n
    simp [w,n] at h
  have tot (x : V) : ∑ y ∈ N x, w x y = d := by
    calc
      _ = ∑ _y ∈ N x, (1 : ℕ) :=
        sum_congr rfl (fun y a => if_pos (show G.Adj x y from (loc x).mem_toFinset.mp a))
      _ = #(N x) := by simp
      _ = d := (Set.ncard_eq_toFinset_card _ (loc x)).symm.trans (size x)
  obtain ⟨M,inv,hm⟩ := regular_matching N w d pos sy
    (fun x y a => (loc x).mem_toFinset.mpr (supp _ _ a)) tot P
    (fun x y a => color _ _ (supp x y a))
  exact ⟨M,inv,fun x => supp x _ (hm x)⟩

theorem after_any_matching [Countable V] (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (P : V → Prop) (color : ∀ v w, G.Adj v w → (P w ↔ ¬P v))
    (r : ℕ) (size : ∀ x, (G.neighborSet x).ncard = 2*r+1)
    (thin : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #{y ∈ S | G.Adj x y} ≤ r)
    (M : V → V) (inv : Involutive M) (adj : ∀ x, G.Adj x (M x)) :
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y ∧ y ≠ M x then 1 else 0 := by
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ y ≠ M x
      symm := ⟨fun x y a => ⟨a.1.symm,fun e => a.2 (by rw [e,inv y])⟩⟩
      loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have le : H ≤ G := fun _ _ e => e.1
  have degree (x : V) : (H.neighborSet x).ncard * 1 = 2*r := by
    have eq : H.neighborSet x = G.neighborSet x \ {M x} := by
      ext y
      exact Iff.rfl
    rw [eq, Set.ncard_sdiff_singleton_of_mem (show M x ∈ G.neighborSet x from adj x),
      size, Nat.add_sub_cancel, mul_one]
  have char (x y : V) : H.Adj x y ↔ G.Adj x y ∧ y ≠ M x := Iff.rfl
  clear_value H
  have low (S : Finset V) (ne : S.Nonempty) : ∃ x ∈ S, #{y ∈ S | H.Adj x y} * 1 ≤ r := by
    obtain ⟨x,hx,b⟩ := thin S ne
    refine ⟨x,hx,?_⟩
    rw [mul_one]
    refine le_trans (card_le_card ?_) b
    intro y hy
    obtain ⟨ys,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ys,le e⟩
  obtain ⟨F,lines,cnt⟩ := sparse_factorization H
    (fun x => (loc x).subset (neighborSet_mono le x)) P (fun v w e => color _ _ (le e)) 1 r degree low
  refine ⟨F,lines,fun x y => ?_⟩
  simpa only [char] using cnt x y

theorem odd_degree_factorization [Countable V] (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (P : V → Prop) (color : ∀ v w, G.Adj v w → (P w ↔ ¬P v))
    (r : ℕ) (size : ∀ x, (G.neighborSet x).ncard = 2*r+1)
    (thin : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #{y ∈ S | G.Adj x y} ≤ r) :
    ∃ M : V → V, Involutive M ∧ (∀ x, G.Adj x (M x)) ∧
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y ∧ y ≠ M x then 1 else 0 := by
  obtain ⟨M,inv,adj⟩ := match_regular G loc P color (2*r+1) (by omega) size
  exact ⟨M,inv,adj,after_any_matching G loc P color r size thin M inv adj⟩

/-! ## The main decomposition theorem -/

theorem decompose_regular [Countable V] (G : SimpleGraph V)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (P : V → Prop) (color : ∀ v w, G.Adj v w → (P w ↔ ¬P v))
    (n : ℕ) (size : ∀ x, (G.neighborSet x).ncard = n)
    (thin : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #{y ∈ S | G.Adj x y} ≤ n / 2) :
    (∀ r : ℕ, n = 2*r → ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y then 1 else 0) ∧
    (∀ r : ℕ, n = 2*r+1 → ∃ M : V → V, Involutive M ∧ (∀ x, G.Adj x (M x)) ∧
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if G.Adj x y ∧ y ≠ M x then 1 else 0) := by
  constructor
  · intro r e
    refine sparse_factorization G loc P color 1 r (by intro x; rw [size, mul_one, e]) ?_
    intro S s
    obtain ⟨x,hx,t⟩ := thin S s
    exact ⟨x,hx,by omega⟩
  · intro r e
    refine odd_degree_factorization G loc P color r (fun x => (size x).trans e) ?_
    intro S s
    obtain ⟨x,hx,t⟩ := thin S s
    exact ⟨x,hx,by omega⟩

/-! ## Automorphism orbits and the modular ratio -/

lemma orbit_size (G : SimpleGraph V) (x y : V) :
    Nat.card (orbit (stabilizer (G ≃g G) x) y) =
    (stabilizer (G ≃g G) y).relIndex (stabilizer (G ≃g G) x) := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer (stabilizer (G ≃g G) x) y)]
  rfl

lemma orbit_finite (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite) (x y : V) :
    (orbit (stabilizer (G ≃g G) x) y).Finite := by
  obtain ⟨p⟩ := conn.preconnected y x
  induction p with
  | nil =>
    apply (Set.finite_singleton _).subset
    rintro z ⟨g,rfl⟩
    exact g.property
  | @cons a b c h p ih =>
    refine (ih.biUnion fun v _ => loc v).subset ?_
    rintro z ⟨g,rfl⟩
    apply Set.mem_biUnion (show g • b ∈ orbit (stabilizer (G ≃g G) c) b from ⟨g,rfl⟩)
    exact g.val.map_adj_iff.mpr h.symm

lemma orbit_positive (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite) (x y : V) :
    (stabilizer (G ≃g G) y).relIndex (stabilizer (G ≃g G) x) ≠ 0 := by
  rw [← orbit_size G x y]
  let := (orbit_finite G conn loc x y).to_subtype
  let : Nonempty ↥(orbit (stabilizer (G ≃g G) x) y) := ⟨⟨y,mem_orbit_self y⟩⟩
  exact Nat.card_pos.ne'

lemma index_compare {W : Type u} [Group W] (A B H : Subgroup W)
    (ha : H ≤ A) (hb : H ≤ B) (_p : H.relIndex A ≠ 0) (r : H.relIndex B ≠ 0) :
    ((B.relIndex A : ℕ) : ℝ) / A.relIndex B = (H.relIndex A : ℝ) / H.relIndex B := by
  have f : H.relIndex (A ⊓ B) * B.relIndex A = H.relIndex A := by
    rw [← Subgroup.inf_relIndex_left A B]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (le_inf ha hb) inf_le_left
  have g : H.relIndex (A ⊓ B) * A.relIndex B = H.relIndex B := by
    rw [← Subgroup.inf_relIndex_right A B]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (le_inf ha hb) inf_le_right
  have nz : A.relIndex B ≠ 0 := right_ne_zero_of_mul (g.symm ▸ r)
  apply (div_eq_div_iff (by exact_mod_cast nz) (by exact_mod_cast r)).mpr
  rw [← f,← g]
  push_cast
  ring

lemma ratio_trans {W : Type u} [Group W] (A B C : Subgroup W)
    (p : ∀ x ∈ ({A,B,C} : Set (Subgroup W)), ∀ y ∈ ({A,B,C} : Set (Subgroup W)),
      x.relIndex y ≠ 0) :
    (C.relIndex A : ℝ) / A.relIndex C =
    ((B.relIndex A : ℝ) / A.relIndex B) * ((C.relIndex B : ℝ) / B.relIndex C) := by
  let H := A ⊓ B ⊓ C
  have n (X : Subgroup W) (h : X ∈ ({A,B,C} : Set (Subgroup W))) : H.relIndex X ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero
      (Subgroup.relIndex_inf_ne_zero (p A (by simp) _ h) (p B (by simp) _ h))
      (p C (by simp) _ h)
  have a : H ≤ A := inf_le_left.trans inf_le_left
  have b : H ≤ B := inf_le_left.trans inf_le_right
  have c : H ≤ C := inf_le_right
  have pa := n A (by simp)
  have pb := n B (by simp)
  have pc := n C (by simp)
  rw [index_compare A C H a c pa pc,index_compare A B H a b pa pb,index_compare B C H b c pb pc]
  field_simp

lemma orbit_image (G : SimpleGraph V) (x y : V) (e : G ≃g G) :
    e '' (orbit (stabilizer (G ≃g G) x) y) =
    {w | ∃ f : G ≃g G, f x = e x ∧ f y = w} := by
  ext w
  constructor
  · rintro ⟨z,⟨g,rfl⟩,rfl⟩
    exact ⟨g.val.trans e,congrArg e (show g.val x = x from g.property),rfl⟩
  · rintro ⟨f,h,rfl⟩
    have k : f.trans e.symm ∈ stabilizer (G ≃g G) x := by
      change e.symm (f x) = x
      rw [h]
      exact e.symm_apply_apply _
    exact ⟨e.symm (f y),⟨⟨_,k⟩,rfl⟩,e.apply_symm_apply _⟩

lemma orbit_preserved (G : SimpleGraph V) (x y : V) (e : G ≃g G) :
    Nat.card (orbit (stabilizer (G ≃g G) (e x)) (e y)) =
    Nat.card (orbit (stabilizer (G ≃g G) x) y) := by
  have he : orbit (stabilizer (G ≃g G) (e x)) (e y) =
      e '' (orbit (stabilizer (G ≃g G) x) y) := by
    rw [orbit_image G x y e]
    ext w
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨e.trans g.val,g.property,rfl⟩
    · rintro ⟨f,h,rfl⟩
      have k : e.symm.trans f ∈ stabilizer (G ≃g G) (e x) := by
        change f (e.symm (e x)) = e x
        rwa [e.symm_apply_apply]
      refine ⟨⟨_,k⟩,?_⟩
      change f (e.symm (e y)) = f y
      rw [e.symm_apply_apply]
  rw [he]
  exact Set.ncard_image_of_injective _ e.injective

lemma orbital_rows (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w) (x y : V) :
    ∃ O : V → Finset V, (∀ v w, w ∈ O v ↔ ∃ f : G ≃g G, f x = v ∧ f y = w) ∧
      ∀ v, #(O v) = Nat.card (orbit (stabilizer (G ≃g G) x) y) := by
  choose e he using vt x
  have fin (v : V) := (orbit_finite G conn loc x y).image (e v)
  refine ⟨fun v => (fin v).toFinset,?_,?_⟩
  · intro v w
    rw [Set.Finite.mem_toFinset, orbit_image,he]
    rfl
  · intro v
    exact (Set.ncard_eq_toFinset_card _ (fin v)).symm.trans <| by
      exact Set.ncard_image_of_injective _ (e v).injective

lemma orbital_height (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite) (x y : V)
    (lt : Nat.card (orbit (stabilizer (G ≃g G) y) x) <
          Nat.card (orbit (stabilizer (G ≃g G) x) y)) :
    ∃ h : V → ℤ, ∀ e : G ≃g G, h (e y) = h (e x) + 1 := by
  let S := stabilizer (G ≃g G) (α := V)
  let m (v w : V) : ℝ := ((S w).relIndex (S v) : ℝ)
  have pos (v w : V) : 0 < m v w := by
    dsimp only [m, S]
    exact_mod_cast Nat.pos_of_ne_zero (orbit_positive G conn loc v w)
  let b := m x y / m y x
  have big : 1 < b := by
    apply (one_lt_div (pos y x)).mpr
    rw [orbit_size, orbit_size] at lt
    dsimp only [m, S]
    exact_mod_cast lt
  have mul (v w : V) : m x w / m w x = m x v / m v x * (m v w / m w v) := by
    apply ratio_trans (S x) (S v) (S w)
    intro A ha B hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> exact orbit_positive G conn loc _ _
  have inv (e : G ≃g G) (v w : V) : m (e v) (e w) = m v w := by
    have h := orbit_preserved G v w e
    rw [orbit_size,orbit_size] at h
    dsimp only [m, S]
    exact_mod_cast h
  refine ⟨fun v => ⌊Real.logb b (m x v / m v x)⌋,?_⟩
  intro e
  dsimp only
  rw [mul (e x) (e y),inv,inv,Real.logb_mul (div_pos (pos _ _) (pos _ _)).ne'
    (div_pos (pos _ _) (pos _ _)).ne', Real.logb_self_eq_one big, Int.floor_add_one]

/-! ## Countability and the application to asymmetric edge orbits -/

lemma countable_graph (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ v, (G.neighborSet v).Finite) : Countable V := by
  let o := conn.nonempty.some
  let S : ℕ → Set V := Nat.rec {o} (fun _ s => ⋃ v ∈ s, G.neighborSet v)
  have finite (n : ℕ) : (S n).Finite := by
    induction n with
    | zero => exact Set.finite_singleton _
    | succ n ih => exact ih.biUnion (fun v _ => loc v)
  let U := ⋃ n, S n
  have step {v w : V} (adj : G.Adj v w) (hw : w ∈ U) : v ∈ U := by
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hw
    exact Set.mem_iUnion.mpr ⟨n+1,Set.mem_biUnion hn adj.symm⟩
  have reach (v w : V) (p : G.Walk v w) (hw : w ∈ U) : v ∈ U := by
    induction p with
    | nil => exact hw
    | cons a _ ih => exact step a (ih hw)
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (fun n => (finite n).countable)).mono
  intro v _
  obtain ⟨p⟩ := conn.preconnected v o
  exact reach _ _ p (Set.mem_iUnion.mpr ⟨0,Set.mem_singleton _⟩)

theorem orbit_decomposition (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w) (x y : V) (a : G.Adj x y)
    (lt : Nat.card (orbit (stabilizer (G ≃g G) y) x) <
          Nat.card (orbit (stabilizer (G ≃g G) x) y)) :
    let n := Nat.card (orbit (stabilizer (G ≃g G) x) y) +
             Nat.card (orbit (stabilizer (G ≃g G) y) x)
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v w, H.Adj v w ↔ ∃ f : G ≃g G, (f x = v ∧ f y = w) ∨ (f x = w ∧ f y = v)) ∧
      (∀ v, (H.neighborSet v).ncard = n) ∧
    (∀ r : ℕ, n = 2*r → ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if H.Adj x y then 1 else 0) ∧
    (∀ r : ℕ, n = 2*r+1 → ∃ M : V → V, Involutive M ∧ (∀ x, H.Adj x (M x)) ∧
    ∃ F : Fin r → SimpleGraph V,
      (∀ i, ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c j w,
        (F i).Adj (e (c,j)) w ↔ w = e (c,j-1) ∨ w = e (c,j+1)) ∧
      ∀ x y, #{i | (F i).Adj x y} = if H.Adj x y ∧ y ≠ M x then 1 else 0) := by
  let := countable_graph G conn loc
  intro n
  obtain ⟨O,out,go⟩ := orbital_rows G conn loc vt x y
  obtain ⟨I,inn,gi⟩ := orbital_rows G conn loc vt y x
  obtain ⟨h,r⟩ := orbital_height G conn loc x y lt
  have rev (v w : V) : w ∈ O v ↔ v ∈ I w := by
    rw [out,inn]
    exact exists_congr fun _ => and_comm
  have adj (v w : V) (hw : w ∈ O v) : G.Adj v w := by
    obtain ⟨f,rfl,rfl⟩ := (out _ _).mp hw
    exact f.map_adj_iff.mpr a
  have rise (v w : V) (hw : w ∈ O v) : h w = h v + 1 := by
    obtain ⟨f,rfl,rfl⟩ := (out _ _).mp hw
    exact r f
  have sub (v w : V) (hw : w ∈ O v ∨ v ∈ O w) : G.Adj v w :=
    hw.elim (adj v w) (fun e => (adj _ _ e).symm)
  let H : SimpleGraph V :=
    { Adj := fun v w => w ∈ O v ∨ v ∈ O w
      symm := ⟨fun _ _ e => e.symm⟩
      loopless := ⟨fun v e => (sub v v e).ne rfl⟩ }
  have char (v w : V) : H.Adj v w ↔ w ∈ O v ∨ v ∈ O w := Iff.rfl
  have inc : H ≤ G := fun v w => sub v w
  clear_value H
  have sz (v : V) : (H.neighborSet v).ncard = n := by
    have eq : H.neighborSet v = (↑(O v ∪ I v) : Set V) := by
      ext w
      rw [mem_neighborSet,char,mem_coe,mem_union,rev w v]
    have dis : Disjoint (O v) (I v) := by
      refine disjoint_left.mpr fun w u t => ?_
      have := rise v w u
      have := rise w v ((rev _ _).mpr t)
      omega
    rw [eq,Set.ncard_coe_finset,card_union_of_disjoint dis,go,gi]
  have flip (v w : V) (e : H.Adj v w) : Even (h w) ↔ ¬Even (h v) := by
    rcases (char _ _).mp e with u|u
    · rw [rise _ _ u,Int.even_add_one]
    · rw [rise _ _ u,Int.even_add_one,not_not]
  refine ⟨H,inc,?_,sz,?_⟩
  · intro v w
    rw [char,out,out,exists_or]
  · apply decompose_regular H (fun v => (loc v).subset (neighborSet_mono inc v))
      (fun v => Even (h v)) flip n sz
    intro S ne
    obtain ⟨v,hv,max⟩ := S.exists_max_image h ne
    refine ⟨v,hv,le_trans (card_le_card (t := I v) ?_) ?_⟩
    · intro w hw
      obtain ⟨hw,u⟩ := mem_filter.mp hw
      rcases (char _ _).mp u with k|k
      · have := rise _ _ k
        have := max w hw
        omega
      · exact (rev _ _).mp k
    · rw [gi]
      unfold n
      omega

/-! ## Expansion and obstructions -/

lemma integer_clock (f : V → V) (inj : Injective f) (free : ∀ x, x ∉ periodicPts f) :
    ∃ h : V → ℤ, ∀ x, h (f x) = h x + 1 := by
  let R (x y : V) := ∃ n m : ℕ, f^[n] x = f^[m] y
  have trans {x y z : V} (hx : R x y) (hy : R y z) : R x z := by
    obtain ⟨a,b,eq⟩ := hx
    obtain ⟨c,d,e⟩ := hy
    refine ⟨c+a,b+d,?_⟩
    rw [iterate_add_apply,eq,← iterate_add_apply,add_comm c b,iterate_add_apply,e,
      iterate_add_apply]
  let Q : Setoid V := {
    r := R
    iseqv := ⟨fun x => ⟨0,0,rfl⟩,fun ⟨i,j,e⟩ => ⟨j,i,e.symm⟩,trans⟩ }
  let base (x : V) := (Quotient.mk Q x).out
  have rel (x : V) : R (base x) x := Quotient.exact (Quotient.out_eq (Quotient.mk Q x))
  choose n m hn using rel
  have uniq (x : V) (i j : ℕ) (a : f^[i] x = f^[j] x) : i = j := by
    rcases lt_trichotomy i j with l|e|l
    · exact False.elim (free x ⟨j-i,by omega,iterate_cancel inj a.symm⟩)
    · exact e
    · exact False.elim (free x ⟨i-j,by omega,iterate_cancel inj a⟩)
  refine ⟨fun x => (n x : ℤ) - m x,fun x => ?_⟩
  have eb : base (f x) = base x :=
    congrArg Quotient.out (Quotient.sound (show R (f x) x from ⟨0,1,rfl⟩))
  have u := hn (f x)
  rw [eb, ← iterate_succ_apply] at u
  have same : f^[n x + (m (f x) + 1)] x = f^[n (f x) + m x] x := by
    rw [iterate_add_apply,← u,← iterate_add_apply,add_comm (n x) (n (f x)),iterate_add_apply,
      hn,iterate_add_apply]
  have := uniq x _ _ same
  dsimp only
  omega

lemma avoid_cycles (p f : V → V) (left : LeftInverse p f)
    (r : V → ℤ) (inc : ∀ x, f x ∈ periodicPts p → r x < r (f x)) :
    ∀ x, x ∉ periodicPts f := by
  intro x hx
  obtain ⟨n,hn,t⟩ := mem_periodicPts.mp hx
  have grow (i : ℕ) : r (f^[i] x) < r (f^[i+1] x) := by
    rw [iterate_succ_apply']
    apply inc
    refine ⟨n,hn,?_⟩
    let y := f (f^[i] x)
    have k : f^[n] y = y := (t.apply_iterate i).apply
    exact (congrArg (p^[n]) k).symm.trans ((left.iterate n) y)
  have mon : StrictMono (fun i => r (f^[i] x)) := strictMono_nat_of_lt_succ grow
  have e := mon hn
  change r x < r (f^[n] x) at e
  rw [t.eq] at e
  exact (lt_irrefl _ e)

lemma two_forward [Countable V] (G : SimpleGraph V)
    (e : V × Bool → V) (inj : Injective e)
    (adj : ∀ v b, G.Adj v (e (v,b))) :
    ∃ f g : V → V, Injective f ∧ Injective g ∧
      (∀ x y, f x ≠ g y) ∧ (∀ v, G.Adj v (f v)) ∧ (∀ v, G.Adj v (g v)) ∧
      (∀ x, x ∉ periodicPts f) ∧ (∀ x, x ∉ periodicPts g) := by
  let p (y : V) := if h : y ∈ Set.range e then h.choose.1 else y
  have par (v : V) (b : Bool) : p (e (v,b)) = v := by
    have a : e (v,b) ∈ Set.range e := ⟨(v,b),rfl⟩
    dsimp only [p]
    rw [dif_pos a,inj a.choose_spec]
  have one (v : V) (a : e (v,false) ∈ periodicPts p) (b : e (v,true) ∈ periodicPts p) :
      False := by
    have eq := (bijOn_periodicPts p).injOn a b ((par v false).trans (par v true).symm)
    have bad := inj eq
    cases bad
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat V
  let t (x : V) := (n x : ℤ)
  have ne (v : V) (b : Bool) : t v ≠ t (e (v,b)) := by
    intro eq
    exact (adj v b).ne (hn (Int.ofNat_injective eq))
  have chooseSide (v : V) : ∃ b : Bool,
      (e (v,b) ∈ periodicPts p → t v < t (e (v,b))) ∧
      (e (v,!b) ∈ periodicPts p → t (e (v,!b)) < t v) := by
    by_cases h : e (v,false) ∈ periodicPts p
    · have k := one v h
      rcases lt_or_gt_of_ne (ne v false) with u|u
      · exact ⟨false,fun _ => u,fun c => False.elim (k c)⟩
      · exact ⟨true,fun c => False.elim (k c),fun _ => u⟩
    · rcases lt_or_gt_of_ne (ne v true) with u|u
      · exact ⟨true,fun _ => u,fun c => False.elim (h c)⟩
      · exact ⟨false,fun c => False.elim (h c),fun _ => u⟩
  choose b inc dec using chooseSide
  let f (v : V) := e (v,b v)
  let g (v : V) := e (v,!(b v))
  have p₁ : LeftInverse p f := fun v => par v _
  have p₂ : LeftInverse p g := fun v => par v _
  refine ⟨f,g,p₁.injective,p₂.injective,?_,fun v => adj v _,fun v => adj v _,
    avoid_cycles p f p₁ t inc,avoid_cycles p g p₂ (fun v => -t v) ?_⟩
  · intro x y eq
    have same : x = y := congrArg Prod.fst (inj eq)
    subst y
    have bad : b x = !(b x) := congrArg Prod.snd (inj eq)
    cases h : b x <;> simp [h] at bad
  · intro x hx
    exact neg_lt_neg (dec x hx)

lemma pairing_from_injection (R : V → V → Prop)
    (sym : ∀ x y, R x y → R y x)
    (g : V → V) (inj : Injective g) (edge : ∀ x, R x (g x))
    (P : V → Prop) (flip : ∀ x, P (g x) ↔ ¬ P x) :
    ∃ M : V → V, Involutive M ∧ ∀ x, R x (M x) ∧ (P (M x) ↔ ¬P x) := by
  let T (x y : V) := R x y ∧ (P y ↔ ¬P x)
  have rev (x y : V) (a : T x y) : T y x :=
    ⟨sym _ _ a.1,by rw [a.2,not_not]⟩
  have gt (x : V) : T x (g x) := ⟨edge x,flip x⟩
  obtain ⟨k,bk,tk⟩ := Function.Embedding.schroeder_bernstein_of_rel inj inj T gt
    (fun x => rev _ _ (gt x))
  let e := Equiv.ofBijective k bk
  have et (x : V) : T x (e x) := tk x
  have st (x : V) : T x (e.symm x) := by
    apply rev
    simpa using et (e.symm x)
  refine ⟨fun x => if P x then e x else e.symm x,?_,?_⟩
  · intro x
    by_cases h : P x
    · have n := (et x).2.not.mpr (not_not.mpr h)
      simp [h,n]
    · have n := (st x).2.mpr h
      simp [h,n]
  · intro x
    dsimp only
    split
    · exact et x
    · exact st x

lemma doubled_lines [Countable V] (G : SimpleGraph V)
    (e : V × Bool → V) (inj : Injective e)
    (adj : ∀ v b, G.Adj v (e (v,b))) :
    ∃ (C : Type u) (r : C × ℤ ≃ V), ∀ c i, G.Adj (r (c, i)) (r (c, i + 1)) := by
  obtain ⟨f,g,fi,gi,dis,af,ag,fr,gr⟩ := two_forward G e inj adj
  obtain ⟨h,rise⟩ := integer_clock f fi fr
  obtain ⟨k,step⟩ := integer_clock g gi gr
  let P (x : V) := Even (k x)
  let S := {x : V // x ∉ Set.range f}
  let s (x : S) : S := ⟨g x,by
    rintro ⟨v,hv⟩
    exact dis v x hv⟩
  have si : Injective s := fun _ _ eq => Subtype.ext (gi (congrArg Subtype.val eq))
  have turn (x : S) : P (s x) ↔ ¬P x := by
    change Even (k (g x)) ↔ ¬Even (k x)
    rw [step,Int.even_add_one]
  obtain ⟨M,inv,hm⟩ := pairing_from_injection (fun x y : S => G.Adj x y)
    (fun _ _ a => a.symm) s si (fun x => ag x) (fun x => P x) turn
  let b (x : V) := if hx : x ∈ Set.range f then hx.choose else (M ⟨x,hx⟩).val
  have left : LeftInverse b f := by
    intro v
    have mem : f v ∈ Set.range f := ⟨v,rfl⟩
    dsimp only [b]
    rw [dif_pos mem,fi mem.choose_spec]
  have src (x : S) : b x = (M x).val := by
    unfold b
    rw [dif_neg x.property]
  have edge (x : V) : G.Adj x (b x) := by
    by_cases hx : x ∈ Set.range f
    · obtain ⟨v,rfl⟩ := hx
      rw [left v]
      exact (af v).symm
    · exact (src ⟨x,hx⟩).symm ▸ (hm ⟨x,hx⟩).1
  let L (x : V) : ℤ := 2*h x + if P x then 1 else 0
  have lt (x : V) : (L x : ℝ) < L (f x) := by
    rw [Int.cast_lt]
    unfold L
    rw [rise]
    split_ifs <;> omega
  have pairs (v : V) (n : f (b v) ≠ v) :
      b (b v) = v ∧ f (b (b v)) ≠ b v ∧ (L (b v) : ℝ) ≠ L v := by
    have neg : v ∉ Set.range f := by
      rintro ⟨z,rfl⟩
      exact n (congrArg f (left z))
    let z : S := ⟨v,neg⟩
    have eq : b v = (M z).val := src z
    have j : b (b v) = v := by rw [eq,src,inv z]
    refine ⟨j,?_,?_⟩
    · intro bad
      exact (M z).property ⟨b (b v),bad.trans eq⟩
    · have p : P (b v) ↔ ¬P v := by rw [eq]; exact (hm z).2
      rw [Ne,Int.cast_inj]
      unfold L
      simp only [p]
      split_ifs <;> omega
  obtain ⟨t,u,r⟩ := join_paths_strict G (fun x => (L x : ℝ)) f b af edge lt left pairs
  exact lines_of_increase G t u r

theorem expansion_lines [Countable V] (G : SimpleGraph V)
    (loc : ∀ v, (G.neighborSet v).Finite)
    (expansion : (∀ S : Finset V, 2 * #S ≤ {w | ∃ v ∈ S, G.Adj v w}.ncard)) :
    ∃ (C : Type u) (r : C × ℤ ≃ V), ∀ c i, G.Adj (r (c, i)) (r (c, i + 1)) := by
  let A (p : V × Bool) := (loc p.1).toFinset
  have hall (S : Finset (V × Bool)) : #S ≤ #(S.biUnion A) := by
    let T := S.image Prod.fst
    have sub : S ⊆ T ×ˢ (univ : Finset Bool) :=
      fun p hp => mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,mem_univ _⟩
    have eq : {w | ∃ v ∈ T, G.Adj v w} = (↑(S.biUnion A) : Set V) := by
      ext w
      constructor
      · rintro ⟨v,hv,a⟩
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        exact mem_biUnion.mpr ⟨p,hp,(loc p.1).mem_toFinset.mpr a⟩
      · intro hw
        obtain ⟨p,hp,a⟩ := mem_biUnion.mp hw
        exact ⟨p.1,mem_image_of_mem Prod.fst hp,(loc p.1).mem_toFinset.mp a⟩
    calc
      #S ≤ #(T ×ˢ (univ : Finset Bool)) := card_le_card sub
      _ = 2 * #T := by simp [mul_comm]
      _ ≤ _ := by simpa only [eq, Set.ncard_coe_finset] using expansion T
  obtain ⟨e,inj,h⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
  exact doubled_lines G e inj (fun v b => (loc v).mem_toFinset.mp (h (v,b)))

lemma dense_obstruction [Countable V] (G : SimpleGraph V)
    (loc : ∀ v, (G.neighborSet v).Finite) :
    (∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) ∨
    (∀ (K : SimpleGraph V), K ≤ G → ∀ d : ℕ, 0 < d →
      (∀ v, (K.neighborSet v).ncard = d) →
      (∃ P : V → Prop, ∀ v w, K.Adj v w → (P w ↔ ¬P v)) →
      ∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, d / 2 < #{y ∈ S | K.Adj x y}) := by
  refine or_iff_not_imp_right.mpr ?_
  intro h
  push Not at h
  obtain ⟨K,le,d,pos,size,bip,thin⟩ := h
  obtain ⟨P,color⟩ := bip
  have low (S : Finset V) (ne : S.Nonempty) : ∃ x ∈ S, #{y ∈ S | K.Adj x y} * 2 ≤ d := by
    obtain ⟨x,hx,t⟩ := thin S ne
    exact ⟨x,hx,by omega⟩
  obtain ⟨F,lines,cnt⟩ := sparse_factorization K (fun v => (loc v).subset (neighborSet_mono le v))
    P color 2 d (fun x => by rw [size,mul_comm]) low
  let i : Fin d := ⟨0,pos⟩
  obtain ⟨C,e,he⟩ := lines i
  refine ⟨C,e,fun c n => ?_⟩
  let x := e (c,n)
  let y := e (c,n+1)
  have edge : (F i).Adj x y := (he c n y).mpr (Or.inr rfl)
  have p : 0 < #{j | (F j).Adj x y} :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,edge⟩⟩
  rw [cnt x y] at p
  apply le
  by_contra a
  rw [if_neg a] at p
  exact lt_irrefl _ p

/-! ## Constant counts of uphill and downhill edges -/

lemma uniform_lines (G : SimpleGraph V) (O I : V → Finset V)
    (rev : ∀ v w, w ∈ O v ↔ v ∈ I w)
    (adj : ∀ v w, w ∈ O v → G.Adj v w)
    (h : V → ℤ) (rise : ∀ v w, w ∈ O v → h w = h v + 1)
    (D d : ℕ) (hd : d ≤ D) (hp : 0 < D)
    (go : ∀ v, #(O v) = D) (gi : ∀ v, #(I v) = d) :
    ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  have cap (x : V) : D+d ≤ #(O x)*2 := by rw [go]; omega
  have size (x : V) : #(O x)*2 + #(I x)*2 = 2*(D+d) := by rw [go,gi]; omega
  have flip (v w : V) (hw : w ∈ O v) : Even (h w) ↔ ¬Even (h v) := by
    rw [rise v w hw, Int.even_add_one]
  obtain ⟨M,inv,hm,_⟩ := port_factorization O I rev 2 (D+d) cap size
    (fun v => Even (h v)) flip
  let i : Fin (D+d) := ⟨0,by omega⟩
  apply lines_of_ports_strict G O I rev adj (fun x => (h x : ℝ)) _ (M i) (inv i) (hm i)
  intro v w hw
  exact Int.cast_lt.mpr (by rw [rise v w hw]; omega)

/-! ## Nonunimodular case -/

lemma asymmetric_lines (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w) (x y : V) (a : G.Adj x y)
    (lt : Nat.card (orbit (stabilizer (G ≃g G) y) x) <
          Nat.card (orbit (stabilizer (G ≃g G) x) y)) :
    ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  obtain ⟨O,out,go⟩ := orbital_rows G conn loc vt x y
  obtain ⟨I,inn,gi⟩ := orbital_rows G conn loc vt y x
  obtain ⟨h,r⟩ := orbital_height G conn loc x y lt
  have rev (v w : V) : w ∈ O v ↔ v ∈ I w := by
    rw [out,inn]
    exact exists_congr fun _ => and_comm
  have adj (v w : V) (hw : w ∈ O v) : G.Adj v w := by
    obtain ⟨f,rfl,rfl⟩ := (out _ _).mp hw
    exact f.map_adj_iff.mpr a
  have rise (v w : V) (hw : w ∈ O v) : h w = h v + 1 := by
    obtain ⟨f,rfl,rfl⟩ := (out _ _).mp hw
    exact r f
  exact uniform_lines G O I rev adj h rise _ _ lt.le (lt_of_le_of_lt (Nat.zero_le _) lt)
    go gi

lemma lines_or_balanced (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ x, (G.neighborSet x).Finite)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w) :
    (∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) ∨
    ∀ x y, G.Adj x y → Nat.card (orbit (stabilizer (G ≃g G) x) y) =
                         Nat.card (orbit (stabilizer (G ≃g G) y) x) := by
  by_cases h : ∀ x y, G.Adj x y → Nat.card (orbit (stabilizer (G ≃g G) x) y) =
                         Nat.card (orbit (stabilizer (G ≃g G) y) x)
  · exact Or.inr h
  push Not at h
  obtain ⟨x,y,a,n⟩ := h
  rcases lt_or_gt_of_ne n with t|t
  · exact Or.inl (asymmetric_lines G conn loc vt y x a.symm t)
  · exact Or.inl (asymmetric_lines G conn loc vt x y a t)

/-! ## Transferring a factor between components -/

lemma iso_components (G : SimpleGraph V) (A B : G.ConnectedComponent)
    (f : G ≃g G) (x : A) (y : B) (he : f x = y) :
    ∃ e : A.toSimpleGraph ≃g B.toSimpleGraph, e x = y := by
  have mem (v : V) : f v ∈ B.supp ↔ v ∈ A.supp := by
    constructor
    · intro h
      have reach := B.reachable_of_mem_supp h y.property
      rw [← he] at reach
      exact (ConnectedComponent.sound (f.reachable_iff.mp reach)).trans x.property
    · intro h
      have reach := f.reachable_iff.mpr (A.reachable_of_mem_supp h x.property)
      rw [he] at reach
      exact (ConnectedComponent.sound reach).trans y.property
  have bij : Set.BijOn f A.supp B.supp := by
    refine ⟨fun v hv => (mem v).mpr hv, f.injective.injOn,?_⟩
    intro w hw
    obtain ⟨v,rfl⟩ := f.surjective w
    exact ⟨v,(mem v).mp hw,rfl⟩
  exact ⟨f.induce bij,Subtype.ext he⟩

lemma component_lines (G : SimpleGraph V)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w)
    (A : G.ConnectedComponent) (C : Type u) (e : C × ℤ ≃ A)
    (edges : ∀ c i, A.toSimpleGraph.Adj (e (c,i)) (e (c,i+1))) :
    ∃ (D : Type u) (r : D × ℤ ≃ V), ∀ c i, G.Adj (r (c, i)) (r (c, i + 1)) := by
  have copies (B : G.ConnectedComponent) :
      Nonempty (A.toSimpleGraph ≃g B.toSimpleGraph) := by
    obtain ⟨x,hx⟩ := A.nonempty_supp
    obtain ⟨y,hy⟩ := B.nonempty_supp
    obtain ⟨f,hf⟩ := vt x y
    exact ⟨(iso_components G A B f ⟨x,hx⟩ ⟨y,hy⟩ hf).choose⟩
  let k (B : G.ConnectedComponent) := (copies B).some
  let r : (G.ConnectedComponent × C) × ℤ ≃ V :=
    (Equiv.prodAssoc _ _ _).trans <| (Equiv.prodCongr (Equiv.refl _) e).trans <|
      (Equiv.sigmaEquivProdOfEquiv (β₁ := fun B : G.ConnectedComponent => ↥B.supp)
        (fun B => (k B).toEquiv.symm)).symm.trans (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  refine ⟨_,r,?_⟩
  rintro ⟨B,c⟩ i
  exact (k B).map_adj_iff.mpr (edges c i)

/-! ## Induction on degree -/

lemma minimal_reduction
    (minimal : ∀ (W : Type u) [Infinite W] (H : SimpleGraph W), H.Connected →
      (∀ v, (H.neighborSet v).Finite) →
      (∀ v w, ∃ f : H ≃g H, f v = w) →
      (∀ x y, H.Adj x y → Nat.card (orbit (stabilizer (H ≃g H) x) y) =
                            Nat.card (orbit (stabilizer (H ≃g H) y) x)) →
      (∀ K < H, (∀ v w, ∃ f : K ≃g K, f v = w) →
         ∀ A : K.ConnectedComponent, A.supp.Finite) →
      ∃ (C : Type u) (e : C × ℤ ≃ W), ∀ c i, H.Adj (e (c, i)) (e (c, i + 1)))
    (n : ℕ) (W : Type u) [Infinite W] (G : SimpleGraph W) (conn : G.Connected)
    (loc : ∀ v, (G.neighborSet v).Finite)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w)
    (base : W) (bound : (G.neighborSet base).ncard ≤ n) :
    ∃ (C : Type u) (e : C × ℤ ≃ W), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    rcases lines_or_balanced G conn loc vt with done|bal
    · exact done
    by_cases small : ∀ K < G, (∀ v w, ∃ f : K ≃g K, f v = w) →
         ∀ A : K.ConnectedComponent, A.supp.Finite
    · exact minimal W G conn loc vt bal small
    push Not at small
    obtain ⟨K,lt,kt,A,ha⟩ := small
    have miss : ∃ x y, G.Adj x y ∧ ¬K.Adj x y := by
      by_contra! hn
      exact lt.not_ge (fun _ _ a => hn _ _ a)
    obtain ⟨x,y,gxy,kxy⟩ := miss
    let B := K.connectedComponentMk x
    let z : B := ⟨x,rfl⟩
    let inf : Infinite B := by
      obtain ⟨u,hu⟩ := A.nonempty_supp
      obtain ⟨f,hf⟩ := kt u x
      obtain ⟨e,_⟩ := iso_components K A B f ⟨u,hu⟩ z hf
      let := ha.to_subtype
      exact Infinite.of_injective _ e.injective
    have trans (v w : B) : ∃ f : B.toSimpleGraph ≃g B.toSimpleGraph, f v = w := by
      obtain ⟨f,hf⟩ := kt v w
      exact iso_components K B B f v w hf
    have fin (v : B) : (B.toSimpleGraph.neighborSet v).Finite :=
      ((loc v).subset (neighborSet_mono lt.le v)).preimage Subtype.val_injective.injOn
    have low : (B.toSimpleGraph.neighborSet z).ncard < n := by
      have s : K.neighborSet x ⊂ G.neighborSet x :=
        ⟨neighborSet_mono lt.le x, fun h => kxy (h gxy)⟩
      obtain ⟨f,hf⟩ := vt x base
      have eq : (G.neighborSet x).ncard = (G.neighborSet base).ncard := by
        rw [← hf]
        exact Set.ncard_congr' (f.mapNeighborSet x)
      calc
        _ = (Subtype.val '' B.toSimpleGraph.neighborSet z).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (K.neighborSet x).ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨w,hw,rfl⟩; exact hw) ((loc x).subset s.1)
        _ < (G.neighborSet x).ncard := Set.ncard_lt_ncard s (loc x)
        _ ≤ n := eq.trans_le bound
    obtain ⟨C,e,edges⟩ := ih _ low B B.toSimpleGraph B.connected_toSimpleGraph fin trans z le_rfl
    obtain ⟨D,r,hr⟩ := component_lines K kt B C e edges
    exact ⟨D,r,fun c i => lt.le (hr c i)⟩

/-! ## Local height increments -/

lemma level_lines (G : SimpleGraph V) (loc : ∀ x, (G.neighborSet x).Finite)
    (h : V → ℝ) (a : ℝ) (ha : a ≠ 0) (D d : ℕ) (hd : d ≤ D) (hp : 0 < D)
    (out : ∀ v, {w | G.Adj v w ∧ h w - h v = a}.ncard = D)
    (inn : ∀ v, {w | G.Adj v w ∧ h w - h v = -a}.ncard = d) :
    ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  have fin (v : V) (t : ℝ) : {w | G.Adj v w ∧ h w - h v = t}.Finite :=
    (loc v).subset fun _ hw => hw.1
  let O (v : V) := (fin v a).toFinset
  let I (v : V) := (fin v (-a)).toFinset
  have go (v : V) : #(O v) = D :=
    (Set.ncard_eq_toFinset_card _ (fin v a)).symm.trans (out v)
  have gi (v : V) : #(I v) = d :=
    (Set.ncard_eq_toFinset_card _ (fin v (-a))).symm.trans (inn v)
  have rev (v w : V) : w ∈ O v ↔ v ∈ I w := by
    simp only [O,I,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    rw [adj_comm (G := G) (v := v), ← neg_sub (h w) (h v), neg_inj]
  have adj (v w : V) (hw : w ∈ O v) : G.Adj v w := ((fin v a).mem_toFinset.mp hw).1
  let H (x : V) := ⌊h x / a⌋
  have rise (v w : V) (hw : w ∈ O v) : H w = H v + 1 := by
    have eq : h w - h v = a := ((fin v a).mem_toFinset.mp hw).2
    have eq' : h w = h v + a := by linarith
    dsimp only [H]
    rw [eq',add_div,div_self ha,Int.floor_add_one]
  exact uniform_lines G O I rev adj H rise D d hd hp go gi

lemma local_increments (G : SimpleGraph V) (loc : ∀ x, (G.neighborSet x).Finite) :
    (∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) ∨
    (∀ h : V → ℝ, (∀ v w : V, ∀ t : ℝ,
      {z | G.Adj v z ∧ h z - h v = t}.ncard = {z | G.Adj w z ∧ h z - h w = t}.ncard) →
      ∀ x y, G.Adj x y → h x = h y) := by
  refine or_iff_not_imp_right.mpr ?_
  intro hn
  push Not at hn
  obtain ⟨h,reg,x,y,adj,ne⟩ := hn
  let a := h y - h x
  have ha : a ≠ 0 := sub_ne_zero.mpr ne.symm
  let D := {z | G.Adj x z ∧ h z - h x = a}.ncard
  let d := {z | G.Adj y z ∧ h z - h y = -a}.ncard
  have fin : {z | G.Adj x z ∧ h z - h x = a}.Finite :=
    (loc x).subset fun _ hz => hz.1
  have hp : 0 < D := (Set.ncard_pos fin).mpr ⟨y,adj,rfl⟩
  rcases le_total d D with hd | hd
  · exact level_lines G loc h a ha D d hd hp (fun v => reg v x a) (fun v => reg v y (-a))
  · exact level_lines G loc h (-a) (neg_ne_zero.mpr ha) d D hd (hp.trans_le hd)
      (fun v => reg v y (-a)) (fun v => by rw [neg_neg]; exact reg v x a)

/-! ## Two invariant families of finite components -/

lemma split_into_finite_parts (G : SimpleGraph V)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w)
    (small : (∀ K < G, (∀ v w, ∃ f : K ≃g K, f v = w) →
      ∀ A : K.ConnectedComponent, A.supp.Finite)) :
    (∀ x y, G.Adj x y → ∀ v w, G.Adj v w →
      ∃ f : G ≃g G, (f x = v ∧ f y = w) ∨ (f x = w ∧ f y = v)) ∨
    ∃ (K : SimpleGraph V) (x y : V), G.Adj x y ∧ K < G ∧
      (∀ v w, K.Adj v w ↔ ∃ f : G ≃g G, (f x = v ∧ f y = w) ∨ (f x = w ∧ f y = v)) ∧
      (∀ A : K.ConnectedComponent, A.supp.Finite) ∧
      (∀ B : (G \ K).ConnectedComponent, B.supp.Finite) := by
  refine or_iff_not_imp_left.mpr ?_
  intro hn
  push Not at hn
  obtain ⟨x,y,hxy,s,t,hst,n⟩ := hn
  let R (v w : V) := ∃ f : G ≃g G, (f x = v ∧ f y = w) ∨ (f x = w ∧ f y = v)
  have sub (v w : V) (h : R v w) : G.Adj v w := by
    rcases h with ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact f.map_adj_iff.mpr hxy
    · exact f.map_adj_iff.mpr hxy.symm
  let K : SimpleGraph V :=
    { Adj := R
      symm := ⟨fun v w ⟨f,h⟩ => ⟨f,h.symm⟩⟩
      loopless := ⟨fun v h => (sub v v h).ne rfl⟩ }
  have incl : K < G := by
    refine ⟨fun v w => sub v w,fun h => ?_⟩
    obtain ⟨f,a⟩ := @h s t hst
    have nf := n f
    grind
  have diff : G \ K < G := by
    have e : K.Adj x y := ⟨RelIso.refl _,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨sdiff_le,fun h => (@h x y hxy).2 e⟩
  have forward (f : G ≃g G) (v w : V) (h : K.Adj v w) : K.Adj (f v) (f w) := by
    rcases h with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨e.trans f,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨e.trans f,Or.inr ⟨rfl,rfl⟩⟩
  have inv (f : G ≃g G) (v w : V) : K.Adj (f v) (f w) ↔ K.Adj v w := by
    refine ⟨fun h => ?_,forward f v w⟩
    simpa only [RelIso.symm_apply_apply] using forward f.symm _ _ h
  refine ⟨K,x,y,hxy,incl,fun _ _ => Iff.rfl,small K incl ?_,small _ diff ?_⟩
  · intro v w
    obtain ⟨f,hf⟩ := vt v w
    exact ⟨⟨f.toEquiv,fun {a b} => inv f a b⟩,hf⟩
  · intro v w
    obtain ⟨f,hf⟩ := vt v w
    refine ⟨⟨f.toEquiv,?_⟩,hf⟩
    intro a b
    change (G \ K).Adj (f a) (f b) ↔ (G \ K).Adj a b
    rw [sdiff_adj,sdiff_adj,f.map_adj_iff,inv]

/-! ## Implications, countable relabeling and the two remaining cases -/

-- The next three lemmas follow note #88168.
lemma rays_of_double_rays {V C : Type u} {G : SimpleGraph V} (e : C × ℤ ≃ V)
    (edges : ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) :
    ∃ (D : Type u) (r : D × ℕ ≃ V), ∀ d i, G.Adj (r (d, i)) (r (d, i + 1)) := by
  let halves : (C ⊕ C) × ℕ ≃ C × ℤ :=
    (Equiv.sumProdDistrib C C ℕ).trans ((Equiv.prodSumDistrib C ℕ ℕ).symm.trans
      (Equiv.prodCongr (Equiv.refl C) Equiv.intEquivNatSumNat.symm))
  refine ⟨C ⊕ C, halves.trans e, ?_⟩
  rintro (c | c) i
  · change G.Adj (e (c, (i : ℤ))) (e (c, ((i + 1 : ℕ) : ℤ)))
    simpa using edges c (i : ℤ)
  · change G.Adj (e (c, Int.negSucc i)) (e (c, Int.negSucc (i + 1)))
    have backward : Int.negSucc (i + 1) + 1 = Int.negSucc i := by omega
    simpa only [backward] using (edges c (Int.negSucc (i + 1))).symm

lemma acyclic_of_unique_lower_neighbor {V : Type u} (G : SimpleGraph V) (z : V → ℤ)
    (uniqueLower : ∀ {v a b}, G.Adj v a → G.Adj v b → z a ≤ z v → z b ≤ z v → a = b) :
    G.IsAcyclic := by
  classical
  intro v p hp
  let heights := p.support.toFinset.image z
  have nonempty : heights.Nonempty := ⟨z v, Finset.mem_image.mpr ⟨v, by simp, rfl⟩⟩
  obtain ⟨top, htop, hmax⟩ := Finset.mem_image.mp (heights.max'_mem nonempty)
  have hmem : top ∈ p.support := List.mem_toFinset.mp htop
  let q := p.rotate top hmem
  have hq : q.IsCycle := hp.rotate hmem
  have below (i : ℕ) : z (q.getVert i) ≤ z top := by
    have h := q.getVert_mem_support i
    change q.getVert i ∈ (p.rotate top hmem).support at h
    rw [p.mem_support_rotate_iff] at h
    rw [hmax]
    exact heights.le_max' _ (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, rfl⟩)
  exact hq.snd_ne_penultimate (uniqueLower (q.adj_snd hq.not_nil) (q.adj_penultimate hq.not_nil).symm
    (below 1) (below (q.length - 1)))

lemma leafless_tree_of_double_rays {V C : Type u} {G : SimpleGraph V} (connected : G.Connected)
    (e : C × ℤ ≃ V) (edges : ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, ¬ (∃! w, T.Adj v w) := by
  let H : SimpleGraph V :=
    { Adj := fun v w => (e.symm v).1 = (e.symm w).1 ∧
        ((e.symm v).2 + 1 = (e.symm w).2 ∨ (e.symm w).2 + 1 = (e.symm v).2)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => by rcases h.2 with h | h <;> omega⟩ }
  have covered (v : V) : ∃ (c : C) (i : ℤ), e (c, i) = v := by
    obtain ⟨⟨c, i⟩, h⟩ := e.surjective v
    exact ⟨c, i, h⟩
  have hle : H ≤ G := by
    intro v w
    obtain ⟨c, i, rfl⟩ := covered v
    obtain ⟨d, j, rfl⟩ := covered w
    intro h
    have h' : c = d ∧ (i + 1 = j ∨ j + 1 = i) := by simpa [H] using h
    obtain ⟨rfl, rfl | rfl⟩ := h'
    · exact edges c i
    · exact (edges c j).symm
  have acyclic : H.IsAcyclic := by
    apply acyclic_of_unique_lower_neighbor H (fun v => (e.symm v).2)
    intro v a b ha hb ha' hb'
    apply e.symm.injective
    refine Prod.ext (ha.1.symm.trans hb.1) ?_
    have ea := ha.2
    have eb := hb.2
    change (e.symm a).2 ≤ (e.symm v).2 at ha'
    change (e.symm b).2 ≤ (e.symm v).2 at hb'
    omega
  obtain ⟨T, hHT, hTG, tree⟩ := connected.exists_isTree_le_of_le_of_isAcyclic hle acyclic
  refine ⟨T, hTG, tree, ?_⟩
  intro v ⟨w, _, unique⟩
  obtain ⟨c, i, rfl⟩ := covered v
  have next : H.Adj (e (c, i)) (e (c, i + 1)) := by simp [H]
  have prev : H.Adj (e (c, i)) (e (c, i - 1)) := by simp [H]
  have eq := (unique _ (hHT next)).trans (unique _ (hHT prev)).symm
  have impossible := congrArg Prod.snd (e.injective eq)
  omega

lemma number_vertices [Infinite V] (G : SimpleGraph V) (conn : G.Connected)
    (loc : ∀ v, (G.neighborSet v).Finite)
    (vt : ∀ v w, ∃ f : G ≃g G, f v = w)
    (nat_case : ∀ J : SimpleGraph ℕ, J.Connected → (∀ v, (J.neighborSet v).Finite) →
        (∀ v w, ∃ f : J ≃g J, f v = w) →
        ∃ (C : Type) (e : C × ℤ ≃ ℕ), ∀ c i, J.Adj (e (c, i)) (e (c, i + 1))) :
    ∃ (C : Type u) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
  let := countable_graph G conn loc
  obtain ⟨e⟩ : Nonempty (ℕ ≃ V) := inferInstance
  let J := G.comap e
  let f : J ≃g G := SimpleGraph.Iso.comap e G
  have loc' (v : ℕ) : (J.neighborSet v).Finite := (loc (e v)).preimage e.injective.injOn
  have vt' (v w : ℕ) : ∃ g : J ≃g J, g v = w := by
    obtain ⟨g,hg⟩ := vt (f v) (f w)
    refine ⟨(f.trans g).trans f.symm,?_⟩
    change f.symm (g (f v)) = w
    rw [hg,f.symm_apply_apply]
  obtain ⟨C,r,hr⟩ := nat_case J (f.connected_iff.mpr conn) loc' vt'
  let s : ULift.{u} C × ℤ ≃ V :=
    (Equiv.prodCongr Equiv.ulift (Equiv.refl ℤ)).trans (r.trans e)
  exact ⟨_,s,fun c i => hr c.down i⟩

/-- The minimal edge-transitive case. -/
def H1 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ f : G ≃g G, f v = w) →
    (∀ x y, G.Adj x y → Nat.card (orbit (stabilizer (G ≃g G) x) y) =
                         Nat.card (orbit (stabilizer (G ≃g G) y) x)) →
    (∀ K < G, (∀ v w, ∃ f : K ≃g K, f v = w) →
      ∀ A : K.ConnectedComponent, A.supp.Finite) →
    (∀ h : V → ℝ, (∀ v w : V, ∀ t : ℝ,
      {z | G.Adj v z ∧ h z - h v = t}.ncard = {z | G.Adj w z ∧ h z - h w = t}.ncard) →
      ∀ x y, G.Adj x y → h x = h y) →
    (∃ S : Finset V, {w | ∃ v ∈ S, G.Adj v w}.ncard < 2 * #S) →
    (∀ (K : SimpleGraph V), K ≤ G → ∀ d : ℕ, 3 ≤ d →
      (∀ v, (K.neighborSet v).ncard = d) →
      (∃ P : V → Prop, ∀ v w, K.Adj v w → (P w ↔ ¬P v)) →
      ∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, d / 2 < #{y ∈ S | K.Adj x y}) →
    (∀ x y, G.Adj x y → ∀ v w, G.Adj v w →
      ∃ f : G ≃g G, (f x = v ∧ f y = w) ∨ (f x = w ∧ f y = v)) →
    ∃ (C : Type) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))

/-- The case built from two invariant families of finite connected graphs.
The first is one undirected edge orbit. The second consists of the remaining edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (∀ v w, ∃ f : G ≃g G, f v = w) →
    (∀ x y, G.Adj x y → Nat.card (orbit (stabilizer (G ≃g G) x) y) =
                         Nat.card (orbit (stabilizer (G ≃g G) y) x)) →
    (∀ K < G, (∀ v w, ∃ f : K ≃g K, f v = w) →
      ∀ A : K.ConnectedComponent, A.supp.Finite) →
    (∀ h : V → ℝ, (∀ v w : V, ∀ t : ℝ,
      {z | G.Adj v z ∧ h z - h v = t}.ncard = {z | G.Adj w z ∧ h z - h w = t}.ncard) →
      ∀ x y, G.Adj x y → h x = h y) →
    (∃ S : Finset V, {w | ∃ v ∈ S, G.Adj v w}.ncard < 2 * #S) →
    (∀ (K : SimpleGraph V), K ≤ G → ∀ d : ℕ, 3 ≤ d →
      (∀ v, (K.neighborSet v).ncard = d) →
      (∃ P : V → Prop, ∀ v w, K.Adj v w → (P w ↔ ¬P v)) →
      ∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, d / 2 < #{y ∈ S | K.Adj x y}) →
    (∃ (K : SimpleGraph V) (x y : V), G.Adj x y ∧ K < G ∧
      (∀ v w, K.Adj v w ↔ ∃ f : G ≃g G, (f x = v ∧ f y = w) ∨ (f x = w ∧ f y = v)) ∧
      (∀ A : K.ConnectedComponent, A.supp.Finite) ∧
      (∀ B : (G \ K).ConnectedComponent, B.supp.Finite)) →
    ∃ (C : Type) (e : C × ℤ ≃ V), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_440608.main := by
  intro one two W inf G conn loc vt
  have lines : ∃ (C : Type _) (e : C × ℤ ≃ W), ∀ c i, G.Adj (e (c, i)) (e (c, i + 1)) := by
    refine number_vertices G conn loc vt ?_
    intro H hc hl ht
    refine minimal_reduction ?_ _ ℕ H hc hl ht 0 le_rfl
    intro X xi J jc jl jt bal small
    rcases local_increments J jl with done|rigid
    · exact done
    let := countable_graph J jc jl
    by_cases big : ∀ S : Finset X, 2 * #S ≤ {w | ∃ v ∈ S, J.Adj v w}.ncard
    · exact expansion_lines J jl big
    push Not at big
    rcases dense_obstruction J jl with done|thick
    · exact done
    have core : (∀ (K : SimpleGraph X), K ≤ J → ∀ d : ℕ, 3 ≤ d →
      (∀ v, (K.neighborSet v).ncard = d) →
      (∃ P : X → Prop, ∀ v w, K.Adj v w → (P w ↔ ¬P v)) →
      ∃ S : Finset X, S.Nonempty ∧ ∀ x ∈ S, d / 2 < #{y ∈ S | K.Adj x y}) := by
      intro K le d hd
      exact thick K le d (by omega)
    rcases split_into_finite_parts J jt small with e|s
    · exact one X J jc jl jt bal small rigid big core e
    · exact two X J jc jl jt bal small rigid big core s
  obtain ⟨C,e,edges⟩ := lines
  exact ⟨leafless_tree_of_double_rays conn e edges, rays_of_double_rays e edges, C,e,edges⟩

end OMA.R_mo_440608_R2
