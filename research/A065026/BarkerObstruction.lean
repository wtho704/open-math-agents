import BarkerFive
import BarkerUnrestricted
import BarkerClassCounts

namespace Barker065026

theorem third_residues (n : ℕ) (hn : 5 ≤ n) :
    (b n:ZMod 3) = if n%2=0 then 1 else -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<23
    · exact (by decide +kernel : ∀ j : Fin 23,5 ≤ j.val →
        (b j.val:ZMod 3) = if j.val%2=0 then 1 else -1) ⟨n,small⟩ hn
    let t:=n-6
    have ne : n=t+6 := by dsimp [t]; omega
    have h:=imod_law (R:=ZMod 3) t (by omega)
    rw [ih (t+4) (by omega) (by omega),ih (t+2) (by omega) (by omega),ih t (by omega) (by omega)] at h
    rw [ne,h]
    by_cases p : t%2=0
    · simp only [p,show (t+6)%2=0 by omega,show (t+4)%2=0 by omega,show (t+2)%2=0 by omega,if_true]; decide
    · simp only [if_neg p,if_neg (show ¬(t+6)%2=0 by omega),if_neg (show ¬(t+4)%2=0 by omega),if_neg (show ¬(t+2)%2=0 by omega)]; decide

/-- Necessary conditions for the first failure of Barker's unrestricted prediction. -/
theorem first_failure_obstruction {n : ℕ} (prior : ∀ i<n,OMA.S_oeis_a065026.a i=b i)
    (diff : OMA.S_oeis_a065026.a n≠b n) :
    1024<n ∧ b n<OMA.S_oeis_a065026.a n ∧
      ∃ l : List ℕ,l.Nodup ∧ 6 ≤ l.length ∧ (∀ i∈l,2 ≤ i ∧ i<n) ∧
        (l.map b).prod=b n ∧ n ≤ 2^(9*l.length+7) ∧
        (∃ i∈l,¬strongIndex i) ∧ (strongIndex n → ∃ i∈l,strongIndex i) ∧ 4∉l := by
  have large : 1024<n := by by_contra! small; exact diff (unrestricted_prefix n small)
  obtain ⟨gt,l,distinct,len,old,hit,bound⟩:=first_failure_needs_six prior diff
  obtain ⟨weak,mixed⟩:=any_arity_partition (by omega) (fun i hi => (old i hi).1) (by omega) hit
  refine ⟨large,gt,l,distinct,len,old,hit,bound,weak,mixed,?_⟩
  intro four
  have divides : b 4 ∣ (l.map b).prod := List.dvd_prod (List.mem_map.mpr ⟨4,four,rfl⟩)
  rw [hit,show b 4=9 by decide] at divides
  have dv : 3 ∣ b n := (by decide : 3∣9).trans divides
  have zero : (b n:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
  have residues:=third_residues n (by omega)
  rw [zero] at residues
  split at residues <;> norm_num at residues

end Barker065026
