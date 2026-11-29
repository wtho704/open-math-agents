import FolkWidth38End
import FolkWidth38Inputs
import FolkWindow

/-! The exact four-progression-free maximum in the 38-term interval. -/
namespace FolkGeometry
open ArithmeticFolkman Erdos142

theorem width38 (b : ℕ → Bool) (free : FourFree b 38) : tally b 0 38<22 := by
  by_contra! large
  apply FolkResolution.Width38.refute _ (FolkResolution.Width38.makeModel free ?_)
  intro t ht
  simp only [FolkResolution.Width38.req,List.mem_singleton] at ht
  subst t
  exact decide_eq_true large

def witness38 : BitVec 38 := 255294210999

theorem exact38 : r 4 38 = 21 := by
  apply Nat.le_antisymm
  · apply csSup_le'
    rintro _ ⟨X,inside,free,rfl⟩
    have h := width38 _ (free_from_set free)
    rw [tally_card inside] at h
    omega
  · have ok := (clean_iff witness38 (by decide : 1<4)).mp (by decide +kernel)
    have count : (decode witness38).card=21 := by decide +kernel
    rw [←count]
    exact OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard (decode_subset witness38) ok
end FolkGeometry
#print axioms FolkGeometry.exact38
