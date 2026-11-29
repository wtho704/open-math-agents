import research.ArithmeticFolkmanBudget

/-! The first obstruction and sharp coefficient for one color. -/
namespace FolkPrice
open Finset ArithmeticFolkman Erdos142

theorem paint_one (X : Finset ℕ) : paint 1 X ↔ (X:Set ℕ).IsAPOfLengthFree 3 := by
  constructor
  · rintro ⟨B,inside,h⟩
    apply free_subset (Y:=B 0) _ (h 0)
    simpa using inside
  · intro h
    exact ⟨fun _ => X,by simp,fun _ => h⟩

theorem bad_one (L : ℕ) : bad 1 L ↔ 3≤L := by
  constructor
  · rintro ⟨X,inside,_,no⟩
    by_contra! small
    apply no ((paint_one X).mpr ?_)
    have sub : X⊆decode (3 : BitVec 2) := by
      apply inside.trans
      apply (show Icc 1 L⊆Icc 1 2 by intro j hj; exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩).trans
      decide +kernel
    exact free_subset sub ((clean_iff _ (by decide : 1<3)).mp (by decide +kernel))
  · intro hi
    refine ⟨decode (7:BitVec 3),(decode_subset _).trans ?_,(clean_iff _ (by decide : 1<4)).mp (by decide +kernel),?_⟩
    · intro j hj
      exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hi⟩
    · intro p
      have h := (clean_iff _ (by decide : 1<3)).mpr ((paint_one _).mp p)
      exact (by decide +kernel : clean 3 (7:BitVec 3)≠true) h

/-- A 4-free eight-element set containing the progression 1,2,3. -/
def witness12 : BitVec 12 := 3639

theorem twelve_witness : (decode witness12).card=8 ∧ (decode witness12:Set ℕ).IsAPOfLengthFree 4 ∧ ¬paint 1 (decode witness12) := by
  refine ⟨by decide +kernel,(clean_iff _ (by decide : 1<4)).mp (by decide +kernel),?_⟩
  intro p
  exact (by decide +kernel : clean 3 witness12≠true) ((clean_iff _ (by decide : 1<3)).mpr ((paint_one _).mp p))

theorem twelve_masks (x : BitVec 12) (free : clean 4 x=true) : x.cpop.toNat≤8 := by
  have all : ∀ m : BitVec 12, clean 4 m=true → m.cpop.toNat≤8 := by decide +kernel
  exact all x free

theorem exact12 : r 4 12=8 := by
  apply Nat.le_antisymm
  · apply csSup_le'
    rintro _ ⟨X,inside,free,rfl⟩
    have repr := decode_encode inside
    have est := twelve_masks (encode 12 X) ((clean_iff _ (by decide : 1<4)).mpr (by simpa [repr] using free))
    rwa [←card_decode,repr] at est
  · rw [←twelve_witness.1]
    exact OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard (decode_subset witness12) twelve_witness.2.1

theorem sharp_one_color (K : ℕ) : charge 1 K ↔ 3≤K := by
  constructor
  · intro h
    obtain ⟨sz,free,no⟩ := twelve_witness
    have cost := h 3 ((bad_one 3).mpr (by decide)) (fun j h => fun y => by have := (bad_one j).mp y; omega)
      (decode witness12) (decode_subset _) free (by change r 4 12≤_; rw [exact12,sz]; decide)
      (by rw [sz]; decide) no
    rw [sz] at cost
    norm_num at cost
    omega
  · intro hk L bad first Z inside free _ _ _
    have low := (bad_one L).mp bad
    have eq : L=3 := by by_contra ne; exact first 3 (by omega) ((bad_one 3).mpr (by decide))
    subst L
    have cap := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard inside free
    change Z.card≤r 4 12 at cap
    rw [exact12] at cap
    norm_num
    omega
end FolkPrice
#print axioms FolkPrice.sharp_one_color
#print axioms FolkPrice.exact12
