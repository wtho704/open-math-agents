import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1.H2 := by
  intro C
  let f : ℕ → ℕ := fun n => 1 + n
  refine ⟨(C.map f).prod, ?_⟩
  intro X hX hcount
  let Y := X.diff X.dedup
  have hperm : (X.dedup ++ Y).Perm X := by
    apply List.subperm_append_diff_self_of_count_le
    intro r hr
    have hm := List.mem_dedup.mp hr
    rw [List.count_dedup, if_pos hm]
    exact List.count_pos_iff.mpr hm
  have hsmall : (Y ++ C.diff Y).Perm C := by
    apply List.subperm_append_diff_self_of_count_le
    intro r hr
    have hm := (hperm.mem_iff).mp (List.mem_append.mpr (Or.inr hr))
    unfold Y
    rw [List.count_diff, List.count_dedup, if_pos hm]
    have := hcount r
    omega
  have hpos (T : List ℕ) : 0 < (T.map f).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.add_pos_left Nat.one_pos _
  have hle (T : List ℕ) : T.prod ≤ (T.map f).prod := by
    induction T with
    | nil => simp
    | cons a T ih =>
      simp only [List.prod_cons, List.map_cons]
      exact Nat.mul_le_mul (by unfold f; omega) ih
  have hb : (Y.map f).prod ≤ (C.map f).prod := by
    rw [← (hsmall.map f).prod_eq, List.map_append, List.prod_append]
    exact Nat.le_mul_of_pos_right _ (hpos _)
  have hg (g : ℕ → ℕ) :
      (X.map g).prod = (Y.map g).prod * ∏ p ∈ X.toFinset, g p := by
    have he : X.dedup.toFinset = X.toFinset := by ext; simp
    rw [← (hperm.map g).prod_eq, List.map_append, List.prod_append,
      ← List.prod_toFinset g (List.nodup_dedup X), he, mul_comm]
  refine ⟨Y.prod, (Y.map f).prod, ?_, (hle Y).trans hb, hpos _, hb, ?_, hg f⟩
  · exact List.prod_pos fun a ha => hX a (hperm.mem_iff.mp (List.mem_append.mpr (Or.inr ha)))
  · simpa using hg id
