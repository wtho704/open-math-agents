import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1
import Mathlib

open Finset

-- A chosen point rules out at most its image and one preimage.
private theorem sparse (X : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (X : Set ℕ)) :
    ∃ Y ⊆ X, X.card ≤ 3 * Y.card ∧ ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → f p ≠ q := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, by simp⟩
    let g := Function.invFunOn f (X : Set ℕ)
    let D : Finset ℕ := {a, f a, g a}
    let R := X \ D
    have hr : R ⊆ X := sdiff_subset
    have hnot : a ∉ R := by simp [R, D]
    have hlt : R ⊂ X := ⟨hr, fun h => hnot (h ha)⟩
    obtain ⟨Y, hy, hsize, hsep⟩ := ih R hlt (hf.mono hr)
    have hYX := hy.trans hr
    have hfree (x : ℕ) (hx : x ∈ Y) : f a ≠ x ∧ f x ≠ a := by
      have hm : x ∉ D := (mem_sdiff.mp (hy hx)).2
      constructor
      · intro he
        exact hm (by simp [D, he])
      · intro he
        have hg : g (f x) = x := hf.leftInvOn_invFunOn (hYX hx)
        rw [he] at hg
        exact hm (by simp [D, hg])
    refine ⟨insert a Y, insert_subset ha hYX, ?_, ?_⟩
    · have hd : D.card ≤ 3 := by
        exact (card_insert_le _ _).trans (by have := card_insert_le (f a) ({g a} : Finset ℕ); simp at this; omega)
      have hb : X.card ≤ R.card + D.card := by
        unfold R
        rw [card_sdiff_add_card]
        exact card_le_card subset_union_left
      rw [card_insert_of_notMem (fun haY => hnot (hy haY))]
      omega
    · intro p hp q hq hn
      rcases mem_insert.mp hp with rfl | hpY <;> rcases mem_insert.mp hq with rfl | hqY
      · exact (hn rfl).elim
      · exact (hfree q hqY).1
      · exact (hfree p hpY).2
      · exact hsep p hpY q hqY hn

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1.H1 := by
  intro X f hf
  obtain ⟨Y, hy, hc, hsep⟩ := sparse X f hf
  refine ⟨Y, hy, hc, ?_⟩
  intro p hp q hq hne
  have h1 := hsep p hp q hq hne
  have h2 := hsep q hq p hp hne.symm
  have h3 : f p ≠ f q := fun he => hne (hf (hy hp) (hy hq) he)
  simp [Finset.disjoint_left, hne, h1, Ne.symm h2, h3]
