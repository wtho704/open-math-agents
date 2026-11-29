import research.ArithmeticFolkmanResolution

/-! # Linking resolution clauses to set inclusion and midpoint tests -/
namespace ArithmeticFolkman.Resolution

theorem hits {w} {m s : BitVec w} (hit : m &&& s ≠ 0) : Holds ⟨s,0⟩ m := by
  by_contra none
  apply hit
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases hs : s.getLsbD i <;> cases hm : m.getLsbD i <;>
    first | solve | simp [BitVec.getLsbD_and,hs,hm]
          | exact (none ⟨⟨i,hi⟩,Or.inl ⟨hs,hm⟩⟩).elim

theorem missing {w} {m s : BitVec w} (absent : contained s m ≠ true) : Holds ⟨0,s⟩ m := by
  by_contra none
  apply absent
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases hs : s.getLsbD i <;> cases hm : m.getLsbD i <;>
    first | solve | simp [BitVec.getLsbD_and,hs,hm]
          | exact (none ⟨⟨i,hi⟩,Or.inr ⟨hs,hm⟩⟩).elim

theorem outside {w} {m s : BitVec w} (absent : contained m s ≠ true) : Holds ⟨~~~s,0⟩ m := by
  by_contra none
  apply absent
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases hs : s.getLsbD i <;> cases hm : m.getLsbD i <;>
    first | solve | simp [BitVec.getLsbD_and,hs,hm]
          | exact (none ⟨⟨i,hi⟩,Or.inl ⟨by change (~~~s).getLsbD i=true; simp only [BitVec.getLsbD_not,hi,decide_true,hs,Bool.not_false,Bool.true_and],hm⟩⟩).elim

theorem different {w} {m s : BitVec w} (ne : m≠s) : Holds ⟨~~~s,s⟩ m := by
  by_contra none
  apply ne
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases hs : s.getLsbD i <;> cases hm : m.getLsbD i <;>
    first | rfl
          | exact (none ⟨⟨i,hi⟩,Or.inl ⟨by change (~~~s).getLsbD i=true; simp only [BitVec.getLsbD_not,hi,decide_true,hs,Bool.not_false,Bool.true_and],hm⟩⟩).elim
          | exact (none ⟨⟨i,hi⟩,Or.inr ⟨hs,hm⟩⟩).elim

end ArithmeticFolkman.Resolution
