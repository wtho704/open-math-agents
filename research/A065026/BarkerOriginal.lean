import BarkerGreedy

namespace Barker065026
open Finset OMA.S_oeis_a065026 OMA.R_oeis_a065026_R1

theorem actual_append (k : ℕ) : terms (k+1)=terms k++[a (k+1)] := by
  cases k with
  | zero => rfl
  | succ k => simp [a,terms]

theorem actual_past (k : ℕ) (h : ∀ i ≤ k,a i=b i) : (terms k).toFinset=past (k+1) := by
  induction k with
  | zero => decide +revert
  | succ k ih =>
    rw [actual_append k,List.toFinset_append,ih (fun i hi => h i (by omega)),past_succ (k+1) (by omega),h (k+1) le_rfl]
    simp

theorem small_to_full {F : Finset ℕ} {z : ℕ} (hp : 0<z) (h : Reach3 F z) : Reachable F z :=
  h.elim (reachable_of_sum hp) short_reach

theorem full_missing (F : Finset ℕ) : ∃ m : ℕ, 0 < m ∧ ¬Reachable F m := by
  classical
  let C := F.powerset.image (fun s => s.sum id) ∪ F.powerset.image (fun s => s.prod id)
  refine ⟨C.sup id+1,by omega,?_⟩
  rintro ⟨t,ht,_,hs|hp⟩
  · have mem : C.sup id+1∈C := mem_union_left _ (mem_image.mpr ⟨t,mem_powerset.mpr ht,hs⟩)
    exact (Nat.not_succ_le_self _) (le_sup (f:=id) mem)
  · have mem : C.sup id+1∈C := mem_union_right _ (mem_image.mpr ⟨t,mem_powerset.mpr ht,hp⟩)
    exact (Nat.not_succ_le_self _) (le_sup (f:=id) mem)

theorem actual_missing (k : ℕ) : 0<a (k+2) ∧ ¬Reachable (terms (k+1)).toFinset (a (k+2)) := by
  let E := {t : ℕ | 0<t ∧ ¬Reachable (terms (k+1)).toFinset t}
  have h : E.Nonempty := full_missing _
  have mem := Nat.sInf_mem h
  have eq : a (k+2)=sInf E := by simp [a,terms,E]
  exact eq ▸ mem

theorem agree_if_no_product (N : ℕ)
    (checks : ∀ n,17 ≤ n → n ≤ N → ∀ t ⊆ past n,(∏ v∈t,v)≠b n) :
    ∀ n ≤ N,a n=b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 16
    · rw [initial_data.2.1 n small]; interval_cases n <;> rfl
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [Nat.add_comm 2 k] at *
      have pf := actual_past (k+1) (fun i hi => ih i (by omega) (by omega))
      obtain ⟨pos,no,covered⟩ := greedy_three (k+2) (by omega)
      apply (next_from_mex (n:=k+1) (b:=b (k+2)) (by omega) pos ?_ ?_).2
      · rw [pf]; apply no_reach (fun s => no (Or.inl s)) (checks _ (by omega) hn)
      · rw [pf]; exact fun t ht lt => small_to_full ht (covered t ht lt)

theorem first_discrepancy (n : ℕ) (prior : ∀ i<n,a i=b i) (diff : a n≠b n) :
    17 ≤ n ∧ b n<a n ∧ ∃ t ⊆ past n,t.Nonempty ∧ (∏ v∈t,v)=b n := by
  have big : 17 ≤ n := by
    by_contra! small; apply diff
    rw [initial_data.2.1 n (by omega)]; interval_cases n <;> rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm 2 k] at *
  have pf := actual_past (k+1) (fun i hi => prior i (by omega))
  obtain ⟨pos,no,covered⟩ := greedy_three (k+2) (by omega)
  obtain ⟨apos,miss⟩ := actual_missing k
  rw [pf] at miss
  have gt : b (k+2)<a (k+2) := by
    by_contra! le
    exact miss (small_to_full apos (covered _ apos (lt_of_le_of_ne le diff)))
  have represented : Reachable (past (k+2)) (b (k+2)) := by
    by_contra missing
    apply diff
    exact (next_from_mex (n:=k+1) (by omega) pos (pf ▸ missing)
      (by rw [pf]; exact fun t hp lt => small_to_full hp (covered t hp lt))).2
  obtain ⟨t,ht,ne,hs|hp⟩ := represented
  · exact (no (Or.inl (mem_subsetSum_iff.mpr ⟨t,ht,hs⟩))).elim
  · exact ⟨big,gt,t,ht,ne,hp⟩

end Barker065026
