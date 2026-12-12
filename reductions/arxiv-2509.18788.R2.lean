import OMAStatements.S_arxiv_2509_18788
import Mathlib

-- Reduction arxiv-2509.18788.R2 of The bunkbed problem and the random cluster model
-- Credit: @wtho704

/-!
# Terminal partitions in the arboreal gas

The queried vertices u and v need not be adjacent. Indeed, terminal_improvement
shows that adding the edge uv increases the *unnormalized* signed difference
by at least l + l^2, for every finite graph and every l ≥ 0. The proof uses
a full four-state recurrence for insertion of two edges in a forest sum.

For nonadjacent distinct u,v it suffices to compare weights of exact terminal
partitions. Both H1 and H2 are open for arbitrary graphs. In T i j P, no
component can meet both {(u,0),(v,i)} and {(u,1),(v,j)}. The inputs to P
specify connectivity inside each of those two pairs. H1 compares one-pair
partitions and H2 compares double matchings. The sum gives the desired gap
because the remaining partitions cancel under layer reversal.

This choice of boundary differences is motivated by the two-terminal
series-parallel result of E. Badalov, doi:10.6084/m9.figshare.35214373.v2.
My separate finite certificate verifies a sufficient invariant through
two-vertex separators with bags of order at most five, see LTS note #2415755.
That case and the two unrestricted hypotheses are not assumed in any auxiliary
lemma before the final reduction.
-/

namespace OMA.R_arxiv_2509_18788_R2
open OMA.S_arxiv_2509_18788 SimpleGraph Finset
open scoped Classical


/-- One connection, with both of the other terminals isolated from the pair and each other. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : ℝ), 0 < l →
  ∀ (u v : V), u ≠ v → ¬G.Adj u v →
  let T := fun (i j : Fin 2) (P : Prop → Prop → Prop) (F : Finset (Sym2 (V × Fin 2))) =>
    ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
    ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
    P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j))
  forestWeight G l (T 1 0 (fun x y => x ∧ ¬y)) ≤
    forestWeight G l (T 0 1 (fun x y => x ∧ ¬y))

/-- Two disjoint connections, straight versus crossed. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : ℝ), 0 < l →
  ∀ (u v : V), u ≠ v → ¬G.Adj u v →
  let T := fun (i j : Fin 2) (P : Prop → Prop → Prop) (F : Finset (Sym2 (V × Fin 2))) =>
    ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
    ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
    P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j))
  forestWeight G l (T 1 0 (fun x y => x ∧ y)) ≤
    forestWeight G l (T 0 1 (fun x y => x ∧ y))
section
variable {V : Type} [Fintype V]

-- Layer reversal adapted from @zianyan233.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/arxiv-2509.18788.R1.H2.lean#L12-L13 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/arxiv-2509.18788.R1.H2.lean#L15-L20 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/arxiv-2509.18788.R1.H2.lean#L22-L26 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/arxiv-2509.18788.R1.H2.lean#L28-L33 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/arxiv-2509.18788.R1.H2.lean#L36-L45 (via LTS Wiki)
lemma exchange (G : SimpleGraph V) (l : ℝ)
    (A B : Finset (Sym2 (V × Fin 2)) → Prop)
    (exchange : ∀ F F' : Finset (Sym2 (V × Fin 2)),
      (∀ (x y : V) (i j : Fin 2), Conn F' (x, Equiv.swap 0 1 i) (y, Equiv.swap 0 1 j) ↔
        Conn F (x,i) (y,j)) → (A F ↔ B F')) :
    forestWeight G l A = forestWeight G l B := by
  classical
  let f : Equiv.Perm (V × Fin 2) := (Equiv.refl V).prodCongr (Equiv.swap 0 1)
  have twice (e : Sym2 (V × Fin 2)) : Sym2.map f (Sym2.map f e) = e := by
    refine Sym2.inductionOn e fun a b => ?_
    rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    simp [f, Equiv.swap_apply_self]
  let p : Equiv.Perm (Sym2 (V × Fin 2)) := ⟨Sym2.map f,Sym2.map f,twice,twice⟩
  have mem (e : Sym2 (V × Fin 2)) : p e ∈ (bunkbed G).edgeSet ↔ e ∈ (bunkbed G).edgeSet := by
    refine Sym2.inductionOn e fun a b => ?_
    change (bunkbed G).Adj (f a) (f b) ↔ (bunkbed G).Adj a b
    simp only [bunkbed, fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
    simp [f]
  unfold forestWeight
  refine sum_equiv p.finsetCongr ?_ ?_
  · intro F
    simp only [mem_powerset, Equiv.finsetCongr_apply]
    change (∀ e ∈ F, e ∈ _) ↔ (∀ e ∈ F.map p.toEmbedding, e ∈ _)
    simp only [forall_mem_map, Equiv.coe_toEmbedding, mem_edgeFinset,mem]
  · intro F _
    let iso : fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ≃g
        fromEdgeSet (F.map p.toEmbedding : Set (Sym2 (V × Fin 2))) :=
      { toEquiv := f
        map_rel_iff' := by
          intro a b
          change (s(f a,f b) ∈ F.map p.toEmbedding ∧ f a ≠ f b) ↔
            (s(a,b) ∈ F ∧ a ≠ b)
          exact and_congr (mem_map' p.toEmbedding (a := s(a,b)) (s := F))
            (not_congr f.injective.eq_iff) }
    have h := exchange F (F.map p.toEmbedding)
      (fun x y i j => Iso.reachable_iff (φ := iso) (u := (x,i)) (v := (y,j)))
    simp only [Equiv.finsetCongr_apply,card_map,← iso.isAcyclic_iff,h]

lemma partition (G : SimpleGraph V) (l : ℝ)
    (A B : Finset (Sym2 (V × Fin 2)) → Prop) :
    forestWeight G l A = forestWeight G l (fun F => A F ∧ B F) +
      forestWeight G l (fun F => A F ∧ ¬B F) := by
  unfold forestWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases h : B F <;> simp [h]

lemma terminals_split (G : SimpleGraph V) (l : ℝ) (u v : V) :
    forestWeight G l (fun F => Conn F (u,0) (v,0)) -
      forestWeight G l (fun F => Conn F (u,0) (v,1)) =
    forestWeight G l (fun F => Conn F (u,0) (v,0) ∧
      ¬Conn F (u,0) (u,1) ∧ ¬Conn F (v,0) (v,1)) -
    forestWeight G l (fun F => Conn F (u,0) (v,1) ∧
      ¬Conn F (u,0) (u,1) ∧ ¬Conn F (v,0) (v,1)) := by
  let B := fun F => ¬Conn F (u,0) (u,1) ∧ ¬Conn F (v,0) (v,1)
  let A := fun (j : Fin 2) F => Conn F (u,0) (v,j)
  have neutral : forestWeight G l (fun F => A 0 F ∧ ¬ B F) =
      forestWeight G l (fun F => A 1 F ∧ ¬ B F) := by
    have cut (j : Fin 2) :
        forestWeight G l (fun F => A j F ∧ ¬B F) =
        forestWeight G l (fun F => A j F ∧ Conn F (u,0) (u,1)) +
        forestWeight G l (fun F => A j F ∧ ¬ Conn F (u,0) (u,1) ∧ Conn F (v,0) (v,1)) := by
      unfold forestWeight
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro F _
      by_cases hu : Conn F (u,0) (u,1) <;> simp [B,hu]
    rw [cut,cut]
    congr 1
    · apply exchange
      intro F H e
      have h := e u v 1 0
      have h' := e u u 1 0
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at h h'
      unfold A
      rw [h,h']
      unfold Conn
      exact ⟨fun ⟨a,b⟩ => ⟨b.symm.trans a,b.symm⟩,fun ⟨a,b⟩ => ⟨b.symm.trans a,b.symm⟩⟩
    · congr 1
      funext F
      apply propext
      unfold A Conn
      exact ⟨fun ⟨a,b,c⟩ => ⟨a.trans c,b,c⟩,fun ⟨a,b,c⟩ => ⟨a.trans c.symm,b,c⟩⟩
  change forestWeight G l (A 0) - forestWeight G l (A 1) =
    forestWeight G l (fun F => A 0 F ∧ B F) - forestWeight G l (fun F => A 1 F ∧ B F)
  rw [partition G l (A 0) B, partition G l (A 1) B, neutral]
  ring
end

section
variable {W : Type}

/-- Adding ab cannot change the component of a vertex previously reaching neither end. -/
lemma away (G : SimpleGraph W) (a b c d : W)
    (ac : ¬G.Reachable a c) (bc : ¬G.Reachable b c) :
    (G ⊔ edge a b).Reachable c d ↔ G.Reachable c d := by
  refine ⟨?_,Reachable.mono le_sup_left⟩
  rw [reachable_iff_reflTransGen]
  intro p
  induction p with
  | refl => exact Reachable.rfl
  | @tail x y _ e ih =>
    change G.Adj x y ∨ (edge a b).Adj x y at e
    rcases e with h|h
    · exact ih.trans h.reachable
    · rcases (edge_adj a b x y).mp h with ⟨(⟨rfl,_⟩|⟨rfl,_⟩),_⟩
      · exact (ac ih.symm).elim
      · exact (bc ih.symm).elim

variable [DecidableEq W]

lemma edge_insert_state (a b c d : W) (ne : a ≠ b)
    (P : Prop → Prop → Prop) (F : Finset (Sym2 W)) (h : s(a,b) ∉ F) :
    let G := fromEdgeSet (F : Set (Sym2 W))
    let H := fromEdgeSet (↑(insert s(a,b) F) : Set (Sym2 W))
    (H.IsAcyclic ∧ ¬ H.Reachable a c ∧ ¬ H.Reachable a d ∧
      ¬ H.Reachable b c ∧ ¬ H.Reachable b d ∧ P (H.Reachable a b) (H.Reachable c d)) ↔
    (G.IsAcyclic ∧ ¬ G.Reachable a c ∧ ¬ G.Reachable a d ∧
      ¬ G.Reachable b c ∧ ¬ G.Reachable b d ∧
      (¬ G.Reachable a b ∧ P True (G.Reachable c d))) := by
  intro G H
  have h0 : H = G ⊔ edge a b := by
    unfold H G edge
    rw [← fromEdgeSet_union,coe_insert,Set.union_singleton]
  have hx : ¬G.Adj a b := fun ab => h ((fromEdgeSet_adj _).mp ab).1
  rw [h0]
  have h1 : (G ⊔ edge a b).Reachable a b :=
    (show (G ⊔ edge a b).Adj a b from Or.inr ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)).reachable
  rw [eq_true h1,isAcyclic_sup_fromEdgeSet_iff]
  constructor
  · rintro ⟨⟨tree,ha⟩,ac,ad,bc,bd,k⟩
    have nac : ¬G.Reachable a c := fun q => ac (q.mono le_sup_left)
    have nbc : ¬G.Reachable b c := fun q => bc (q.mono le_sup_left)
    rw [propext (away G a b c d nac nbc)] at k
    exact ⟨tree,nac,fun q => ad (q.mono le_sup_left),nbc,fun q => bd (q.mono le_sup_left),
      fun q => (ha q).elim ne hx,k⟩
  · rintro ⟨tree,ac,ad,bc,bd,nab,k⟩
    refine ⟨⟨tree,fun q => (nab q).elim⟩,?_,?_,?_,?_,?_⟩
    · exact fun q => ac ((away G a b c a ac bc).mp q.symm).symm
    · exact fun q => ad ((away G a b d a ad bd).mp q.symm).symm
    · exact fun q => bc ((away G a b c b ac bc).mp q.symm).symm
    · exact fun q => bd ((away G a b d b ad bd).mp q.symm).symm
    · rw [propext (away G a b c d ac bc)]
      exact k

lemma insert_recurrence (a b c d : W) (ne : a ≠ b) (l : ℝ)
    (Z : Finset (Sym2 W) → (Prop → Prop → Prop) → ℝ)
    (hZ : ∀ E P, Z E P = ∑ F ∈ E.powerset,
      let G := fromEdgeSet (F : Set (Sym2 W))
      if G.IsAcyclic ∧ ¬G.Reachable a c ∧ ¬G.Reachable a d ∧ ¬G.Reachable b c ∧
        ¬G.Reachable b d ∧ P (G.Reachable a b) (G.Reachable c d) then l ^ F.card else 0)
    (E : Finset (Sym2 W)) (e : s(a,b) ∉ E) (P : Prop → Prop → Prop) :
    Z (insert s(a,b) E) P = Z E P + l * Z E (fun x y => ¬x ∧ P True y) := by
  simp only [hZ]
  rw [sum_powerset_insert e, mul_sum]
  congr 1
  apply sum_congr rfl
  intro F h
  have n : s(a,b) ∉ F := fun x => e (mem_powerset.mp h x)
  have eq := edge_insert_state a b c d ne P F n
  dsimp only at eq
  rw [if_congr eq rfl rfl,card_insert_of_notMem n,pow_succ]
  split <;> ring
end


section
variable {W : Type} [DecidableEq W]

/-- Two edges inserted on separate pairs, retaining all four partition weights. -/
lemma two_inserts (a b c d : W) (ne : a ≠ b) (ne' : c ≠ d)
    (diff : s(a,b) ≠ s(c,d)) (l : ℝ)
    (Z : Finset (Sym2 W) → (Prop → Prop → Prop) → ℝ)
    (hZ : ∀ E P, Z E P = ∑ F ∈ E.powerset,
      let G := fromEdgeSet (F : Set (Sym2 W))
      if G.IsAcyclic ∧ ¬G.Reachable a c ∧ ¬G.Reachable a d ∧ ¬G.Reachable b c ∧
        ¬G.Reachable b d ∧ P (G.Reachable a b) (G.Reachable c d) then l ^ F.card else 0)
    (E : Finset (Sym2 W)) (e : s(a,b) ∉ E) (e' : s(c,d) ∉ E) (P : Prop → Prop → Prop) :
    Z (insert s(a,b) (insert s(c,d) E)) P = Z E P +
      l * Z E (fun x y => ¬x ∧ P True y) +
      l * Z E (fun x y => ¬y ∧ P x True) +
      l^2 * Z E (fun x y => ¬y ∧ ¬x ∧ P True True) := by
  let Y := fun (T : Finset (Sym2 W)) (Q : Prop → Prop → Prop) =>
    Z T (fun x y => Q y x)
  have hY : ∀ T Q, Y T Q = ∑ F ∈ T.powerset,
      let G := fromEdgeSet (F : Set (Sym2 W))
      if G.IsAcyclic ∧ ¬G.Reachable c a ∧ ¬G.Reachable c b ∧ ¬G.Reachable d a ∧
        ¬G.Reachable d b ∧ Q (G.Reachable c d) (G.Reachable a b) then l ^ F.card else 0 := by
    intro T Q
    unfold Y
    rw [hZ]
    apply sum_congr rfl
    intro F _
    dsimp only
    apply if_congr _ rfl rfl
    rw [reachable_comm (u := c) (v := a),reachable_comm (u := c) (v := b),
        reachable_comm (u := d) (v := a),reachable_comm (u := d) (v := b)]
    tauto
  have right (Q : Prop → Prop → Prop) :
      Z (insert s(c,d) E) Q = Z E Q + l * Z E (fun x y => ¬y ∧ Q x True) :=
    insert_recurrence c d a b ne' l Y hY E e' (fun y x => Q x y)
  have n : s(a,b) ∉ insert s(c,d) E := by simp [diff,e]
  rw [insert_recurrence a b c d ne l Z hZ _ n P,right,right]
  ring
end

section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma horizontal_mem (G : SimpleGraph V) (u v : V) (i : Fin 2) :
    s((u,i),(v,i)) ∈ (bunkbed G).edgeFinset ↔ G.Adj u v := by
  rw [mem_edgeFinset,mem_edgeSet]
  simp only [bunkbed,fromRel_adj]
  by_cases h : u = v
  · subst v
    simp
  · simp [h,G.adj_comm v u]

lemma horizontal_pair (G : SimpleGraph V) (u v : V) (e : G.Adj u v) :
    (bunkbed G).edgeFinset =
    insert s((u,0),(v,0)) (insert s((u,1),(v,1))
      (bunkbed (G.deleteEdges {s(u,v)})).edgeFinset) := by
  ext p
  induction p using Sym2.inductionOn with
  | _ x y =>
    rcases x with ⟨a,i⟩
    rcases y with ⟨b,j⟩
    rw [mem_edgeFinset,mem_edgeSet,mem_insert,mem_insert,mem_edgeFinset,mem_edgeSet]
    simp only [bunkbed,fromRel_adj,deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,Prod.mk.injEq]
    have rev := e.symm
    have ne := e.ne
    fin_cases i <;> fin_cases j <;> simp <;> grind
end


section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma terminal_polynomial (G : SimpleGraph V) (u v : V) (l : ℝ) (e : G.Adj u v)
    (T : Fin 2 → Fin 2 → (Prop → Prop → Prop) → Finset (Sym2 (V × Fin 2)) → Prop)
    (hT : ∀ i j P F, T i j P F ↔
      ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
      ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
      P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j)))
    (P : Prop → Prop → Prop) :
    let H := G.deleteEdges {s(u,v)}
    forestWeight G l (T 0 1 P) = forestWeight H l (T 0 1 P) +
      l * forestWeight H l (T 0 1 (fun x y => ¬x ∧ P True y)) +
      l * forestWeight H l (T 0 1 (fun x y => ¬y ∧ P x True)) +
      l^2 * forestWeight H l (T 0 1 (fun x y => ¬y ∧ ¬x ∧ P True True)) := by
  classical
  intro H
  let Z : Finset (Sym2 (V × Fin 2)) → (Prop → Prop → Prop) → ℝ := fun E Q =>
    ∑ F ∈ E.powerset, if (fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
      T 0 1 Q F then l ^ F.card else 0
  have hu : ¬H.Adj u v := by simp [H]
  have ne : (u,(0:Fin 2)) ≠ (v,0) := fun q => e.ne (congrArg Prod.fst q)
  have ne' : (u,(1:Fin 2)) ≠ (v,1) := fun q => e.ne (congrArg Prod.fst q)
  have diff : s((u, (0:Fin 2)),(v,0)) ≠ s((u,(1:Fin 2)),(v,1)) := by simp
  unfold forestWeight
  rw [horizontal_pair G u v e]
  refine two_inserts _ _ _ _ ne ne' diff l Z ?_ (bunkbed H).edgeFinset
    (mt (horizontal_mem H u v 0).mp hu) (mt (horizontal_mem H u v 1).mp hu) P
  intro E Q
  unfold Z
  apply sum_congr rfl
  intro F _
  simp only [hT,Conn]
  split_ifs <;> rfl

lemma opposite_fixed (G : SimpleGraph V) (u v : V) (l : ℝ) (e : G.Adj u v)
    (T : Fin 2 → Fin 2 → (Prop → Prop → Prop) → Finset (Sym2 (V × Fin 2)) → Prop)
    (hT : ∀ i j P F, T i j P F ↔
      ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
      ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
      P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j)))
    (P : Prop → Prop → Prop) :
    let H := G.deleteEdges {s(u,v)}
    forestWeight G l (T 1 0 P) = forestWeight H l (T 1 0 P) := by
  intro H
  unfold forestWeight
  rw [horizontal_pair G u v e]
  symm
  apply sum_subset
  · apply powerset_mono.mpr
    exact Subset.trans (subset_insert _ _) (subset_insert _ _)
  intro F big small
  rw [if_neg]
  rintro ⟨_,t⟩
  obtain ⟨_,na,nb,_⟩ := (hT 1 0 P F).mp t
  apply small
  apply mem_powerset.mpr
  intro a ha
  rcases mem_insert.mp (mem_powerset.mp big ha) with rfl|h
  · apply (na ?_).elim
    exact (show (fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Adj (u,0) (v,0)
      from ⟨ha,fun eq => e.ne (congrArg Prod.fst eq)⟩).reachable
  rcases mem_insert.mp h with rfl|h
  · apply (nb ?_).elim
    exact (show (fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Adj (u,1) (v,1)
      from ⟨ha,fun eq => e.ne (congrArg Prod.fst eq)⟩).reachable.symm
  exact h

end

section
variable {V : Type} [Fintype V]

lemma unrestricted_nonnegative (G : SimpleGraph V) (l : ℝ) (pos : 0 ≤ l)
    (P : Finset (Sym2 (V × Fin 2)) → Prop) : 0 ≤ forestWeight G l P := by
  unfold forestWeight
  exact sum_nonneg fun F _ => by split <;> [exact pow_nonneg pos _; exact le_rfl]

lemma isolated_bound (G : SimpleGraph V) (u v : V) (ne : u ≠ v) (l : ℝ) (pos : 0 ≤ l)
    (T : Fin 2 → Fin 2 → (Prop → Prop → Prop) → Finset (Sym2 (V × Fin 2)) → Prop)
    (hT : ∀ i j P F, T i j P F ↔
      ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
      ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
      P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j))) :
    ∀ (P : Prop → Prop → Prop), P False False → 1 ≤ forestWeight G l (T 0 1 P) := by
  intro P hp
  unfold forestWeight
  have he : (∅ : Finset (Sym2 (V × Fin 2))) ∈ (bunkbed G).edgeFinset.powerset :=
    mem_powerset.mpr (empty_subset _)
  refine le_trans ?_ (single_le_sum (fun F _ => ?_) he)
  · simp [hT,Conn,reachable_bot,ne,Ne.symm ne,isAcyclic_bot,hp]
  · split <;> [exact pow_nonneg pos _; exact le_rfl]
end


section
variable {V : Type}

lemma identify_pairs (u v : V)
    (T : Fin 2 → Fin 2 → (Prop → Prop → Prop) → Finset (Sym2 (V × Fin 2)) → Prop)
    (hT : ∀ i j P F, T i j P F ↔
      ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
      ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
      P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j)))
    (i j : Fin 2) (ij : i ≠ j) :
    (fun F => Conn F (u,0) (v,i) ∧ ¬Conn F (u,0) (u,1) ∧ ¬Conn F (v,0) (v,1)) =
        T i j (fun x _ => x) := by
  funext F
  apply propext
  rw [hT]
  have h : Conn F (v,0) (v,1) ↔ Conn F (v,i) (v,j) := by
    fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | rfl | exact reachable_comm
  rw [h]
  unfold Conn
  exact ⟨fun ⟨ab,ac,bd⟩ => ⟨ac,fun ad => bd (ab.symm.trans ad),
    fun bc => ac (ab.trans bc),bd,ab⟩,fun ⟨ac,_,_,bd,ab⟩ => ⟨ab,ac,bd⟩⟩

variable [Fintype V]

lemma gap_as_pairs (G : SimpleGraph V) (u v : V) (l : ℝ)
    (T : Fin 2 → Fin 2 → (Prop → Prop → Prop) → Finset (Sym2 (V × Fin 2)) → Prop)
    (hT : ∀ i j P F, T i j P F ↔
      ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
      ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
      P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j))) :
    forestWeight G l (fun F => Conn F (u,0) (v,0)) -
    forestWeight G l (fun F => Conn F (u,0) (v,1)) =
    forestWeight G l (T 0 1 (fun x _ => x)) -
    forestWeight G l (T 1 0 (fun x _ => x)) := by
  rw [terminals_split,identify_pairs u v T hT 0 1 (by decide),identify_pairs u v T hT 1 0 (by decide)]

lemma pairs_sum (G : SimpleGraph V) (u v : V) (l : ℝ)
    (T : Fin 2 → Fin 2 → (Prop → Prop → Prop) → Finset (Sym2 (V × Fin 2)) → Prop)
    (hT : ∀ i j P F, T i j P F ↔
      ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
      ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
      P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j)))
    (i j : Fin 2) :
    forestWeight G l (T i j (fun x _ => x)) =
    forestWeight G l (T i j (fun x y => x ∧ ¬y)) +
    forestWeight G l (T i j (fun x y => x ∧ y)) := by
  unfold forestWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases h : Conn F (u,1) (v,j) <;> simp [hT,h]
end


/-- An increase in the unnormalized gap of at least l + l^2 when adding the
base edge between the queried vertices.  The empty configuration alone
witnesses both terms. -/
lemma terminal_improvement {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (l : ℝ) (pos : 0 ≤ l) (e : G.Adj u v) :
    let H := G.deleteEdges {s(u,v)}
    forestWeight H l (fun F => Conn F (u,0) (v,0)) -
      forestWeight H l (fun F => Conn F (u,0) (v,1)) + (l + l^2) ≤
    forestWeight G l (fun F => Conn F (u,0) (v,0)) -
      forestWeight G l (fun F => Conn F (u,0) (v,1)) := by
  intro H
  let T := fun (i j : Fin 2) (P : Prop → Prop → Prop) (F : Finset (Sym2 (V × Fin 2))) =>
    ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
    ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
    P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j))
  have t := terminal_polynomial G u v l e T (fun _ _ _ _ => Iff.rfl) (fun x _ => x)
  have c := opposite_fixed G u v l e T (fun _ _ _ _ => Iff.rfl) (fun x _ => x)
  rw [gap_as_pairs G u v l T (fun _ _ _ _ => Iff.rfl),
    gap_as_pairs H u v l T (fun _ _ _ _ => Iff.rfl),t,c]
  have bound := isolated_bound H u v e.ne l pos T (fun _ _ _ _ => Iff.rfl)
  have first := bound (fun x _ => ¬x ∧ True) ⟨id,trivial⟩
  have second := unrestricted_nonnegative H l pos (T 0 1 (fun x y => ¬y ∧ x))
  have last := bound (fun x y => ¬y ∧ ¬x ∧ True) ⟨id,id,trivial⟩
  have a := mul_le_mul_of_nonneg_left first pos
  have b := mul_nonneg pos second
  have d := mul_le_mul_of_nonneg_left last (sq_nonneg l)
  linarith only [a,b,d]


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_18788.main := by
  intro one two V inst dec G l pos u v
  by_cases ne : u = v
  · subst v
    unfold forestWeight
    apply sum_le_sum
    intro F _
    have r : Conn F (u,0) (u,0) := Reachable.rfl
    split_ifs <;> first | rfl | exact pow_nonneg pos.le _ | tauto
  let T := fun (i j : Fin 2) (P : Prop → Prop → Prop) (F : Finset (Sym2 (V × Fin 2))) =>
    ¬ Conn F (u,0) (u,1) ∧ ¬ Conn F (u,0) (v,j) ∧
    ¬ Conn F (v,i) (u,1) ∧ ¬ Conn F (v,i) (v,j) ∧
    P (Conn F (u,0) (v,i)) (Conn F (u,1) (v,j))
  have test (J : SimpleGraph V) (no : ¬J.Adj u v) :
      0 ≤ forestWeight J l (fun F => Conn F (u,0) (v,0)) -
        forestWeight J l (fun F => Conn F (u,0) (v,1)) := by
    rw [gap_as_pairs J u v l T (fun _ _ _ _ => Iff.rfl),
      pairs_sum J u v l T (fun _ _ _ _ => Iff.rfl) 0 1,
      pairs_sum J u v l T (fun _ _ _ _ => Iff.rfl) 1 0]
    exact sub_nonneg.mpr (add_le_add (one V J l pos u v ne no) (two V J l pos u v ne no))
  apply sub_nonneg.mp
  by_cases e : G.Adj u v
  · have p := test (G.deleteEdges {s(u,v)}) (by simp)
    exact le_trans (add_nonneg p (add_nonneg pos.le (sq_nonneg l)))
      (terminal_improvement G u v l pos.le e)
  exact test G e

end OMA.R_arxiv_2509_18788_R2

