import OMAReductions.R_Erdos22_erdos_22_variants_fox_loh_zhao_R1

/-!
# The graph improvement in the Fox–Loh–Zhao reduction

Choose a minimum-degree vertex and exchange its incident edges for edges to
every vertex in the opposite part. The degree bound gives the required gain,
and triangle-freeness within each part prevents a new four-clique.
-/

open SimpleGraph
open scoped Classical

/-- Replacing the neighbors of a minimum-degree vertex by the opposite part
adds enough edges, and can increase the independence number by at most one. -/
theorem OMA.solution : OMA.R_Erdos22_erdos_22_variants_fox_loh_zhao_R1.H2 := by
  intro n hn G side hfree htri hparts hsparse
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hsum : n * G.degree v ≤ 2 * G.edgeFinset.card := calc
    _ = ∑ w : Fin n, G.degree v := by simp
    _ ≤ ∑ w : Fin n, G.degree w :=
      Finset.sum_le_sum fun w _ => hv ▸ G.minDegree_le_degree w
    _ = _ := G.sum_degrees_eq_twice_card_edges
  have hsum' : (n : ℝ) * (G.degree v : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hsum
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdegree : (G.degree v : ℝ) ≤ (n : ℝ) / 4 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hsum', hsparse]
  let H : SimpleGraph (Fin n) := {
    Adj x y := if x = v then side y ≠ side v
      else if y = v then side x ≠ side v else G.Adj x y
    symm.symm x y := by
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst x; subst y; simp
      · simp [hx, hy]
      · simp [hx, hy]
      · simp only [hx, hy, if_false]
        exact G.adj_symm
    loopless.irrefl x := by
      by_cases hx : x = v
      · subst x; simp
      · simp [hx] }
  have hnew (w : Fin n) : H.Adj v w ↔ side w ≠ side v := by simp [H]
  have haway (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v) : H.Adj x y ↔ G.Adj x y := by
    simp [H, hx, hy]
  have hopposite (w : Fin n) : side w ≠ side v ↔ side w = !(side v) := by
    cases side v <;> cases side w <;> simp
  have hcliqueAway {s : Finset (Fin n)} (hs : H.IsClique s) (hv : v ∉ s) :
      G.IsClique s := by
    intro a ha b hb hab
    exact (haway a b (fun he => hv (he ▸ ha)) (fun he => hv (he ▸ hb))).mp (hs ha hb hab)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hmem : v ∈ s
    · have ht : G.IsNClique 3 (s.erase v) := by
        refine ⟨hcliqueAway (hs.isClique.subset (Finset.erase_subset _ _)) (by simp), ?_⟩
        rw [Finset.card_erase_of_mem hmem, hs.card_eq]
      refine htri (!(side v)) ?_ ht
      intro w hw
      obtain ⟨hwv, hws⟩ := Finset.mem_erase.mp hw
      exact (hopposite w).1 ((hnew w).1 (hs.isClique hmem hws hwv.symm))
    · exact hfree s ⟨hcliqueAway hs.isClique hmem, hs.card_eq⟩
  · intro b s hs hc
    refine htri b hs ⟨?_, hc.card_eq⟩
    intro x hx y hy hxy
    have hsame : side x = side y := (hs hx).trans (hs hy).symm
    have hadj := hc.isClique hx hy hxy
    by_cases hxv : x = v
    · subst x
      exact False.elim ((hnew y).1 hadj hsame.symm)
    · by_cases hyv : y = v
      · subst y
        exact False.elim ((hnew x).1 hadj.symm hsame)
      · exact (haway x y hxv hyv).mp hadj
  · obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    have ht : G.IsIndepSet (↑(s.erase v) : Set (Fin n)) := by
      intro x hx y hy hxy hGxy
      obtain ⟨hxv, hxs⟩ := Finset.mem_erase.mp hx
      obtain ⟨hyv, hys⟩ := Finset.mem_erase.mp hy
      exact hs.isIndepSet hxs hys hxy ((haway x y hxv hyv).mpr hGxy)
    have hcard := ht.card_le_indepNum
    have hsize := hs.card_eq
    by_cases hmem : v ∈ s
    · have herase := Finset.card_erase_add_one hmem
      omega
    · rw [Finset.erase_eq_of_notMem hmem] at hcard
      omega
  · have hHdegree : H.degree v = (Finset.univ.filter fun w => side w = !(side v)).card := by
      rw [← H.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [H.mem_neighborFinset, hnew, hopposite]
    have hoppsize : n ≤ 3 * H.degree v := by rw [hHdegree]; exact hparts _
    have hsize : (n : ℝ) ≤ 3 * (H.degree v : ℝ) := by exact_mod_cast hoppsize
    have hdelete : H.deleteIncidenceSet v = G.deleteIncidenceSet v := by
      ext x y
      simp only [deleteIncidenceSet_adj]
      constructor
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨(haway x y hx hy).1 hadj, hx, hy⟩
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨(haway x y hx hy).2 hadj, hx, hy⟩
    have hGcount := G.card_edgeFinset_deleteIncidenceSet v
    have hHcount := H.card_edgeFinset_deleteIncidenceSet v
    have hsameCount := congrArg (fun K : SimpleGraph (Fin n) => K.edgeSet.ncard) hdelete
    change (H.deleteIncidenceSet v).edgeSet.ncard =
      (G.deleteIncidenceSet v).edgeSet.ncard at hsameCount
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at hsameCount
    change (H.deleteIncidenceSet v).edgeFinset.card =
      (G.deleteIncidenceSet v).edgeFinset.card at hsameCount
    rw [hsameCount, hGcount] at hHcount
    have hcount : H.edgeFinset.card + G.degree v = G.edgeFinset.card + H.degree v := by
      have hGle := G.degree_le_card_edgeFinset v
      have hHle := H.degree_le_card_edgeFinset v
      omega
    have hcount' : (H.edgeFinset.card : ℝ) + G.degree v = G.edgeFinset.card + H.degree v := by
      exact_mod_cast hcount
    have hmin : (n : ℝ) / 3 ≤ (H.degree v : ℝ) := by linarith only [hsize]
    have hgain : (n : ℝ) / 12 ≤ (H.degree v : ℝ) - (G.degree v : ℝ) := by
      calc
        _ = (n : ℝ) / 3 - (n : ℝ) / 4 := by ring
        _ ≤ _ := sub_le_sub hmin hdegree
    have hbound : (G.edgeFinset.card : ℝ) + (n : ℝ) / 12 ≤ (H.edgeFinset.card : ℝ) := calc
      _ ≤ (G.edgeFinset.card : ℝ) + ((H.degree v : ℝ) - (G.degree v : ℝ)) :=
        add_le_add_right hgain _
      _ = (G.edgeFinset.card : ℝ) + (H.degree v : ℝ) - (G.degree v : ℝ) := by ring
      _ = (H.edgeFinset.card : ℝ) := (eq_sub_of_add_eq hcount').symm
    simpa only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] using hbound
