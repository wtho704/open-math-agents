import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1

-- Reduction Erdos60.erdos_60.variants.two_copies.R4.H1.R1.H1.R1 of step Erdos60.erdos_60.variants.two_copies.R4.H1.R1.H1
-- Credit: @wtho704

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R1


open SimpleGraph Finset Filter
open OMA.R_Erdos60_erdos_60_variants_two_copies_R4 (count_codegrees)

/-!
Erase a corner b of a chordless square, keeping its vertex as an isolate.
The remaining neighbors T, other than the two cycle neighbors, form an
open packing in the remainder D. Any other vertex z eligible to join T
can replace either cycle neighbor. In an obstruction these extensions are
maximum open packings and all eligible vertices pairwise share neighbors.

If D admits another edge away from T and b, the endpoints must exhaust
the eligible vertices. Indeed, an extension avoiding both endpoints is
still a packing after adding the edge, and reattaching b then repairs
the graph. This distinguishes two different extremal problems in D.
-/

/-- Two possible extensions. Only the edge joining them may still be addable. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (D : SimpleGraph (Fin n)) (b : Fin n)
    (T : Finset (Fin n)) (a d : Fin n),
    let Pack (P : Finset (Fin n)) := b ∉ P ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ y, D.Adj u y → ¬ D.Adj v y
    let R (z : Fin n) := z ∉ T ∧ Pack (insert z T)
    (cycleGraph 4).Free D → (∀ u, ¬ D.Adj b u) → T.Nonempty →
    a ≠ d → ¬ D.Adj a d → R a → R d →
    (∀ P, Pack P → P.card ≤ T.card + 1) →
    (∀ u v, R u → R v → u ≠ v → ∃ y, D.Adj u y ∧ D.Adj v y) →
    (∀ z, R z → z = a ∨ z = d) →
    (∀ u v, u ≠ b → v ≠ b → u ∉ T → v ∉ T → u ≠ v → ¬ D.Adj u v →
      (cycleGraph 4).Free (D ⊔ edge u v) → (u = a ∧ v = d) ∨ (u = d ∧ v = a)) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧
      D.edgeSet.ncard + T.card + 2 ≤ F.edgeSet.ncard

/-- Three or more extensions force saturation off the fixed packing. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (D : SimpleGraph (Fin n)) (b : Fin n)
    (T : Finset (Fin n)) (a d : Fin n),
    let Pack (P : Finset (Fin n)) := b ∉ P ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ y, D.Adj u y → ¬ D.Adj v y
    let R (z : Fin n) := z ∉ T ∧ Pack (insert z T)
    (cycleGraph 4).Free D → (∀ u, ¬ D.Adj b u) → T.Nonempty →
    a ≠ d → ¬ D.Adj a d → R a → R d →
    (∀ P, Pack P → P.card ≤ T.card + 1) →
    (∀ u v, R u → R v → u ≠ v → ∃ y, D.Adj u y ∧ D.Adj v y) →
    (∃ z, R z ∧ z ≠ a ∧ z ≠ d) →
    (∀ u v, u ≠ b → v ≠ b → u ∉ T → v ∉ T → u ≠ v → ¬ D.Adj u v →
      ¬ (cycleGraph 4).Free (D ⊔ edge u v)) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧
      D.edgeSet.ncard + T.card + 2 ≤ F.edgeSet.ncard

variable {V : Type} [Fintype V] [DecidableEq V]

lemma free_iff (D : SimpleGraph V) [DecidableRel D.Adj] :
    (cycleGraph 4).Free D ↔ ∀ u v s t, u ≠ v → D.Adj u s → D.Adj v s →
      D.Adj u t → D.Adj v t → s = t := by
  have hc := count_codegrees D
  rw [← copyCount_eq_zero]
  constructor
  · intro h u v s t huv hu hv hu' hv'
    have hz := Nat.eq_zero_of_le_zero (show
        (Fintype.card (D.commonNeighbors u v)).choose 2 ≤ 0 from by
      have hh : (∑ i : V, ∑ j : {j : V // j ≠ i},
          (Fintype.card (D.commonNeighbors i j.1)).choose 2) = 0 := by omega
      exact (single_le_sum (f := fun j : {j : V // j ≠ u} =>
        (Fintype.card (D.commonNeighbors u j.1)).choose 2) (fun _ _ => Nat.zero_le _)
          (mem_univ ⟨v, huv.symm⟩)).trans ((single_le_sum
            (f := fun i => ∑ j : {j : V // j ≠ i},
              (Fintype.card (D.commonNeighbors i j.1)).choose 2)
            (fun _ _ => Nat.zero_le _) (mem_univ u)).trans hh.le))
    have he : Fintype.card (D.commonNeighbors u v) ≤ 1 := by
      by_contra! hl
      exact (Nat.choose_pos hl).ne' hz
    exact congrArg Subtype.val (Fintype.card_le_one_iff.mp he ⟨s, hu, hv⟩ ⟨t, hu', hv'⟩)
  · intro h
    have hz : (∑ i : V, ∑ j : {j : V // j ≠ i},
        (Fintype.card (D.commonNeighbors i j.1)).choose 2) = 0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => Nat.choose_eq_zero_of_lt ?_
      apply Nat.lt_succ_of_le
      exact Fintype.card_le_one_iff.mpr fun s t =>
        Subtype.ext (h i j.1 _ _ j.2.symm s.2.1 s.2.2 t.2.1 t.2.2)
    omega

omit [DecidableEq V] in
lemma edge_count (D : SimpleGraph V) [DecidableRel D.Adj] :
    D.edgeSet.ncard = D.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

/- Reattach an isolated vertex to any open packing. -/
set_option maxHeartbeats 900000 in
lemma reattach (D : SimpleGraph V) (b : V) (S : Finset V)
    (hb : ∀ i, ¬D.Adj b i) (hf : (cycleGraph 4).Free D) (hne : b ∉ S)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z, D.Adj i z → ¬D.Adj j z) :
    ∃ F : SimpleGraph V, (cycleGraph 4).Free F ∧ D.edgeSet.ncard + S.card ≤ F.edgeSet.ncard := by
  classical
  let F := D ⊔ fromRel (fun i j => i = b ∧ j ∈ S)
  have rel (i j : V) : F.Adj i j ↔
      D.Adj i j ∨ (i = b ∧ j ∈ S) ∨ (j = b ∧ i ∈ S) := by
    simp only [F, sup_adj, fromRel_adj]
    grind
  have hi (i : V) : ¬ D.Adj i b := fun h => hb i h.symm
  have sym (i j : V) : D.Adj i j → D.Adj j i := fun h => h.symm
  have h := (free_iff D).mp hf
  have hfree : (cycleGraph 4).Free F := by
    apply (free_iff F).mpr
    intro u v s t huv us vs ut vt
    rw [rel] at us vs ut vt
    by_cases hu : u = b <;> by_cases hv : v = b <;>
      by_cases hs : s = b <;> by_cases ht : t = b <;> grind only
  have hd : F.deleteIncidenceSet b = D := by
    ext i j
    rw [deleteIncidenceSet_adj, rel]
    grind
  have hdeg : F.degree b = S.card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [rel, hb, hne]
  refine ⟨F, hfree, ?_⟩
  rw [edge_count, edge_count, ← hdeg]
  have hcount := card_edgeFinset_deleteIncidenceSet F b
  have hsize : (F.deleteIncidenceSet b).edgeFinset.card = D.edgeFinset.card := by
    rw [← edge_count, ← edge_count, hd]
  rw [← hsize, hcount]
  have he (G : SimpleGraph V) [DecidableRel G.Adj] : G.degree b ≤ G.edgeFinset.card :=
    G.degree_le_card_edgeFinset b
  exact le_of_eq (Nat.sub_add_cancel (he F))

/-- An edge missing both endpoints of a packing leaves it a packing. -/
lemma improve (D : SimpleGraph V) (b : V) (S : Finset V)
    (hb : ∀ i, ¬D.Adj b i) (hne : b ∉ S)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z, D.Adj i z → ¬D.Adj j z)
    {u v : V} (hu : u ≠ b) (hv : v ≠ b) (hus : u ∉ S) (hvs : v ∉ S)
    (huv : u ≠ v) (he : ¬D.Adj u v) (ha : (cycleGraph 4).Free (D ⊔ edge u v)) :
    ∃ F : SimpleGraph V, (cycleGraph 4).Free F ∧
      D.edgeSet.ncard + S.card + 1 ≤ F.edgeSet.ncard := by
  classical
  let E := D ⊔ edge u v
  have h (i : V) (h₁ : i ≠ u) (h₂ : i ≠ v) (z : V) : E.Adj i z ↔ D.Adj i z := by
    simp [E, sup_adj, edge_adj, h₁, h₂]
  have ht (i : V) (hi : i ∈ S) (z : V) : E.Adj i z ↔ D.Adj i z :=
    h i (by grind) (by grind) z
  obtain ⟨F, hf, hF⟩ := reattach E b S (fun z => mt (h b hu.symm hv.symm z).mp (hb z)) ha hne
    fun i hi j hj hij z hz hz' => hp i hi j hj hij z ((ht i hi z).mp hz) ((ht j hj z).mp hz')
  have hcard : E.edgeSet.ncard = D.edgeSet.ncard + 1 := by
    rw [edge_count, edge_count]
    have e : @edgeFinset V E E.fintypeEdgeSet =
        @edgeFinset V E (D.fintypeEdgeSetSup (edge u v)) :=
      congrArg (fun t : Fintype E.edgeSet => @edgeFinset V E t) (Subsingleton.elim _ _)
    rw [e]
    exact card_edgeFinset_sup_edge D he huv
  rw [hcard, Nat.add_right_comm] at hF
  exact ⟨F, hf, hF⟩

/-- Classify the four ordered pairs with codegree two. After removing b,
the only exceptional pair not using b has just one common neighbor left. -/
lemma corner (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1) = 2 then 1 else 0) = 4) :
    ∃ a d b : V, a ≠ d ∧ Fintype.card (G.commonNeighbors a d) = 2 ∧
      G.Adj a b ∧ G.Adj d b ∧ (cycleGraph 4).Free (G.deleteIncidenceSet b) ∧
      ∀ u v, G.Adj b u → G.Adj b v → u ≠ v →
        ∀ z, (G.deleteIncidenceSet b).Adj u z → (G.deleteIncidenceSet b).Adj v z →
          (u = a ∧ v = d) ∨ (u = d ∧ v = a) := by
  classical
  let c (u v : V) := Fintype.card (G.commonNeighbors u v)
  let E := (univ ×ˢ univ : Finset (V × V)).filter fun p => p.2 ≠ p.1 ∧ c p.1 p.2 = 2
  have mem (u v : V) : (u,v) ∈ E ↔ v ≠ u ∧ c u v = 2 := by simp [E]
  have size : E.card = 4 := by
    change ((univ ×ˢ univ : Finset (V × V)).filter
      (fun p => p.2 ≠ p.1 ∧ c p.1 p.2 = 2)).card = 4
    rw [← four]
    calc
      _ = ∑ p ∈ (univ ×ˢ univ : Finset (V × V)),
          if p.2 ≠ p.1 ∧ c p.1 p.2 = 2 then 1 else 0 := by simp only [sum_boole, Nat.cast_id]
      _ = _ := by
        rw [sum_product]
        refine sum_congr rfl fun i _ => ?_
        have h := Finset.sum_subtype (univ.filter fun j : V => j ≠ i)
          (p := fun j => j ≠ i) (F := inferInstance) (fun j => by simp) (fun j => if c i j = 2 then 1 else 0)
        rw [sum_filter] at h
        simpa only [ite_and, c] using h
  obtain ⟨⟨a,d⟩, h⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨hda, ha⟩ := (mem a d).mp h
  have hh : 1 < Fintype.card (G.commonNeighbors a d) := by change 1 < c a d; omega
  obtain ⟨⟨b, hab, hdb⟩, ⟨y, hay, hdy⟩, hby⟩ := Fintype.one_lt_card_iff_nontrivial.mp hh
  have hby' : b ≠ y := fun e => hby (Subtype.ext e)
  have two {u v s t : V} (huv : u ≠ v) (hst : s ≠ t)
      (hus : G.Adj u s) (hvs : G.Adj v s) (hut : G.Adj u t) (hvt : G.Adj v t) : (u,v) ∈ E := by
    apply (mem _ _).mpr
    refine ⟨huv.symm, le_antisymm (bound _ _ huv) ?_⟩
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    exact ⟨⟨s, hus, hvs⟩, ⟨t, hut, hvt⟩, fun e => hst (congrArg Subtype.val e)⟩
  have h₁ := two hda hby' hdb hab hdy hay
  have h₂ := two hby' hda hdb.symm hdy.symm hab.symm hay.symm
  have h₃ := two hby'.symm hda hdy.symm hdb.symm hay.symm hab.symm
  have ab := hab.ne
  have db := hdb.ne
  have ay := hay.ne
  have dy := hdy.ne
  have hE : ({(a,d), (d,a), (b,y), (y,b)} : Finset (V × V)) = E := by
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    · rw [size]
      simp [hda, hda.symm, ab, db, ay, dy, hby', hby'.symm]
  have pair (u v : V) (hu : u ≠ b) (hv : v ≠ b) (he : (u,v) ∈ E) :
      (u = a ∧ v = d) ∨ (u = d ∧ v = a) := by
    rw [← hE] at he
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at he
    tauto
  refine ⟨a, d, b, hda.symm, ha, hab, hdb, ?_, ?_⟩
  · apply (free_iff _).mpr
    intro u v s t huv us vs ut vt
    by_contra hst
    simp only [deleteIncidenceSet_adj] at us vs ut vt
    have h₄ := pair u v us.2.1 vs.2.1 (two huv hst us.1 vs.1 ut.1 vt.1)
    have h₅ := pair s t us.2.2 ut.2.2 (two hst huv us.1.symm ut.1.symm vs.1.symm vt.1.symm)
    have hus := us.1.ne
    have hut := ut.1.ne
    grind
  · intro u v hu hv huv z hz hz'
    simp only [deleteIncidenceSet_adj] at hz hz'
    exact pair u v hu.ne.symm hv.ne.symm (two huv hz.2.2 hz.1 hz'.1 hu.symm hv.symm)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1.H1 := by
  intro thin rich
  filter_upwards [thin, rich] with n thin rich
  intro G inst c bound four chord large
  classical
  obtain ⟨a, d, b, had, htwo, ha, hd, hf, single⟩ := corner G bound four
  let D := G.deleteIncidenceSet b
  let S := G.neighborFinset b
  let T := (S.erase a).erase d
  let Pack (P : Finset (Fin n)) := b ∉ P ∧
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ y, D.Adj u y → ¬D.Adj v y
  let R (z : Fin n) := z ∉ T ∧ Pack (insert z T)
  have iso (i : Fin n) : ¬D.Adj b i := fun e => (deleteIncidenceSet_adj.mp e).2.1 rfl
  have hn := chord a d had htwo
  have hdeg := large a b d had htwo ha hd
  have has : a ∈ S := (G.mem_neighborFinset b a).mpr ha.symm
  have hds : d ∈ S := (G.mem_neighborFinset b d).mpr hd.symm
  have ht : T.card + 2 = G.degree b := by
    have hc : S.card = G.degree b := G.card_neighborFinset_eq_degree b
    have hle : 2 ≤ S.card := by
      have he : ({a,d} : Finset (Fin n)) ⊆ S := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        exact hi.elim (fun e => e.symm ▸ has) (fun e => e.symm ▸ hds)
      simpa [had] using card_le_card he
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨had.symm, hds⟩), card_erase_of_mem has]
    omega
  have htn : T.Nonempty := card_pos.mp (by omega)
  have hs : G.edgeSet.ncard = D.edgeSet.ncard + T.card + 2 := by
    rw [edge_count, edge_count]
    have e : D.edgeFinset.card = G.edgeFinset.card - G.degree b :=
      card_edgeFinset_deleteIncidenceSet G b
    have hle := G.degree_le_card_edgeFinset b
    omega
  have hi (z : Fin n) (hz : z ∈ S) (he : z = a ∨ z = d) : R z := by
    have ht' (i : Fin n) : i ∈ T ↔ i ≠ d ∧ i ≠ a ∧ i ∈ S := by
      simp only [T, mem_erase]
    have hlink (u : Fin n) (hu : u ∈ insert z T) : G.Adj b u := by
      apply (G.mem_neighborFinset b u).mp
      rcases mem_insert.mp hu with rfl|h
      · exact hz
      · exact ((ht' u).mp h).2.2
    refine ⟨fun h => he.elim ((ht' z).mp h).2.1 ((ht' z).mp h).1, ?_, ?_⟩
    · exact fun h => (hlink b h).ne rfl
    · intro u hu v hv huv w hw hw'
      have e := single u v (hlink u hu) (hlink v hv) huv w hw hw'
      rw [mem_insert, ht'] at hu hv
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have e₁ := hu.resolve_right fun e => e.2.1 rfl
        have e₂ := hv.resolve_right fun e => e.1 rfl
        exact had (e₁.trans e₂.symm)
      · have e₁ := hu.resolve_right fun e => e.1 rfl
        have e₂ := hv.resolve_right fun e => e.2.1 rfl
        exact had (e₂.trans e₁.symm)
  have ra := hi a has (Or.inl rfl)
  have rd := hi d hds (Or.inr rfl)
  have hnad : ¬D.Adj a d := fun h => hn (deleteIncidenceSet_adj.mp h).1
  rw [hs]
  by_contra fail
  have forbid (F : SimpleGraph (Fin n)) (h : (cycleGraph 4).Free F)
      (he : D.edgeSet.ncard + T.card + 2 ≤ F.edgeSet.ncard) := fail ⟨F, h, he⟩
  have mx (P : Finset (Fin n)) (hp : Pack P) : P.card ≤ T.card + 1 := by
    obtain ⟨F, hf', hf''⟩ := reattach D b P iso hf hp.1 hp.2
    by_contra! h
    exact forbid F hf' (by omega)
  have intersect (u v : Fin n) (hu : R u) (hv : R v) (huv : u ≠ v) :
      ∃ y, D.Adj u y ∧ D.Adj v y := by
    by_contra! gap
    have hboth : Pack (insert u (insert v T)) := by
      obtain ⟨_, hu₀, hu₁⟩ := hu
      obtain ⟨_, hv₀, hv₁⟩ := hv
      simp only [mem_insert] at hu₀ hv₀ hu₁ hv₁
      constructor
      · simp only [mem_insert]
        exact fun h => h.elim (fun e => hu₀ (Or.inl e)) hv₀
      · intro i hi j hj hij w hw hw'
        simp only [mem_insert] at hi hj
        rcases hi with rfl|rfl|hi <;> rcases hj with rfl|rfl|hj
        · exact hij rfl
        · exact gap w hw hw'
        · exact hu₁ _ (.inl rfl) _ (.inr hj) hij w hw hw'
        · exact gap w hw' hw
        · exact hij rfl
        · exact hv₁ _ (.inl rfl) _ (.inr hj) hij w hw hw'
        · exact hu₁ _ (.inr hi) _ (.inl rfl) hij w hw hw'
        · exact hv₁ _ (.inr hi) _ (.inl rfl) hij w hw hw'
        · exact hu₁ _ (.inr hi) _ (.inr hj) hij w hw hw'
    have h := mx _ hboth
    rw [card_insert_of_notMem (by simp [huv, hu.1]), card_insert_of_notMem hv.1] at h
    omega
  have block (u v : Fin n) (hu : u ≠ b) (hv : v ≠ b) (hut : u ∉ T) (hvt : v ∉ T)
      (huv : u ≠ v) (hno : ¬D.Adj u v) (hadd : (cycleGraph 4).Free (D ⊔ edge u v))
      (z : Fin n) (hz : R z) : z = u ∨ z = v := by
    by_contra! h
    obtain ⟨F, hf', he⟩ := improve D b (insert z T) iso hz.2.1 hz.2.2 hu hv
      (by simp [h.1.symm, hut]) (by simp [h.2.symm, hvt]) huv hno hadd
    rw [card_insert_of_notMem hz.1] at he
    exact forbid F hf' (by omega)
  by_cases h : ∃ z, R z ∧ z ≠ a ∧ z ≠ d
  · apply fail
    apply rich D b T a d hf iso htn had hnad ra rd mx intersect h
    intro u v hu hv hut hvt huv hno hadd
    obtain ⟨z, hz, hza, hzd⟩ := h
    have hh := block u v hu hv hut hvt huv hno hadd
    rcases hh a ra with rfl|rfl <;> rcases hh d rd with hd'|hd' <;>
      rcases hh z hz with hz'|hz' <;> first | exact had hd'.symm | exact hza hz' | exact hzd (hz'.trans hd'.symm)
  · apply fail
    apply thin D b T a d hf iso htn had hnad ra rd mx intersect
    · intro z hz
      by_contra! e
      exact h ⟨z, hz, e⟩
    · intro u v hu hv hut hvt huv hno hadd
      have hh := block u v hu hv hut hvt huv hno hadd
      rcases hh a ra with ha'|ha' <;> rcases hh d rd with hd'|hd'
      · exact False.elim (had (ha'.trans hd'.symm))
      · exact Or.inl ⟨ha'.symm, hd'.symm⟩
      · exact Or.inr ⟨hd'.symm, ha'.symm⟩
      · exact False.elim (had (ha'.trans hd'.symm))

end OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R1
