import OMAReductions.R_oeis_a259542_R1
import Mathlib

open OMA.S_oeis_a259542

private lemma newTerm (n : ℕ) :
    (pre (n + 1)).getLastD 0 ∉ pre n ∧
    ∃ k : ℕ, (pre n).getLastD 0 + (pre (n + 1)).getLastD 0 = k * (k+1) := by
  let B := (pre n).toFinset.sup id
  let x := (pre n).getLastD 0
  let S := {m : ℕ | 0 < m ∧ m ∉ pre n ∧ ∃ k : ℕ, x + m = k * (k+1)}
  have hne : S.Nonempty := by
    let k := B + x + 1
    have h : B + x + 1 ≤ k * (k+1) := Nat.le_mul_of_pos_right k (Nat.succ_pos k)
    refine ⟨k * (k+1) - x, by omega, ?_, k, by omega⟩
    intro hmem
    have hb : k * (k+1) - x ≤ B :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem)
    omega
  have hm : sInf S ∈ S := Nat.sInf_mem hne
  simp only [pre, List.getLastD_concat]
  exact hm.2

private lemma previous (n m : ℕ) (h : n ≤ m) : (pre n).getLastD 0 ∈ pre m := by
  induction m, h using Nat.le_induction with
  | base =>
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => simp only [pre, List.getLastD_concat, List.mem_append, List.mem_singleton,
                           or_true]
  | succ m _ ih =>
    rw [pre]
    exact List.mem_append_left _ ih

private lemma noRepeat (n m : ℕ) (h : n < m) :
    (pre n).getLastD 0 ≠ (pre m).getLastD 0 := by
  cases m with
  | zero => omega
  | succ m =>
    intro he
    exact (newTerm m).1 (he ▸ previous n m (by omega))

theorem OMA.solution : OMA.R_oeis_a259542_R1.H2 := by
  intro n hn m hm he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  rcases lt_trichotomy (n-1) (m-1) with h|h|h
  · exact (noRepeat _ _ h he).elim
  · omega
  · exact (noRepeat _ _ h he.symm).elim
