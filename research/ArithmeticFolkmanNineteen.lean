import research.ArithmeticFolkmanClauses
import research.ArithmeticFolkmanFirstRefutation
import research.ArithmeticFolkmanColor

/-!
# The first two-color arithmetic Folkman interval

In the terminology of Balogh, Liu and Sharifzadeh (arXiv:1605.03172,
Appendix A), g(3;2)=19. Exactly two subsets at this first length work,
and they are reflections. The certificate is a list of two-color palettes.
Lean checks every palette for monochromatic progressions and verifies that
every other four-progression-free mask is covered by one of these palettes.
-/

namespace ArithmeticFolkman

open Finset

def firstPattern : BitVec 19 := 476087
def reflectedPattern : BitVec 19 := 486935

theorem first_elements : decode firstPattern = {1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19} := by decide +kernel

theorem reflected_elements : decode reflectedPattern = {1, 2, 3, 5, 10, 11, 12, 14, 15, 17, 18, 19} := by decide +kernel

private def palettes : List (BitVec 19 × BitVec 19) :=
  [(151906,368781),
   (338085,37978),
   (362178,143621),
   (141521,333322),
   (107217,399622),
   (332962,166725),
   (442800,13835),
   (397876,85003),
   (90946,268449),
   (142597,311498),
   (426149,68378),
   (74562,442548),
   (92214,427712),
   (265409,184374),
   (184410,331136),
   (221285,267802),
   (221364,6923),
   (72218,442721),
   (368820,6923),
   (405531,85156),
   (221364,298249),
   (202765,304722),
   (405555,99724),
   (221364,265483),
   (92187,427712),
   (426644,85003),
   (46102,213800),
   (84521,426388),
   (426388,26123),
   (443076,71731),
   (337931,181892),
   (92214,427393),
   (286771,170316),
   (35653,406578),
   (368820,21259),
   (92214,296329),
   (165253,340506),
   (221292,268675),
   (213352,42518),
   (92340,397579),
   (68378,417893),
   (285228,197827),
   (136756,272577),
   (110646,396481),
   (268673,221274),
   (181765,327986),
   (92205,427600),
   (208923,313956),
   (283402,206981),
   (329122,170009),
   (85003,426800),
   (442470,78489),
   (137997,328802),
   (285228,164947),
   (136740,92187),
   (107217,413962),
   (26125,360880),
   (180932,275483),
   (284834,164677),
   (134533,368730),
   (333448,156003),
   (181892,340019),
   (92340,427075),
   (144466,362541),
   (338085,184648),
   (328906,166676),
   (331018,180837),
   (409906,100033),
   (167173,340632),
   (90691,426388),
   (27675,426848),
   (328474,156677),
   (417841,103626),
   (303764,85003),
   (141701,333352),
   (331138,184365),
   (72241,417996),
   (360646,152361),
   (170316,83459),
   (184410,3461),
   (92205,427712),
   (156691,269068),
   (329098,51813),
   (340022,181057),
   (417891,101644),
   (442467,76180),
   (170245,83594),
   (100035,413748),
   (41669,329000),
   (442548,6923),
   (84491,426388)]

private theorem valid_palettes : palettes.all (fun p => clean 3 p.1 && clean 3 p.2) = true := by decide +kernel

private def fours : List (BitVec 19) := [15, 30, 60, 120, 240, 480, 960, 1920, 3840, 7680, 15360, 30720, 61440, 122880, 245760, 491520, 85, 170, 340, 680, 1360, 2720, 5440, 10880, 21760, 43520, 87040, 174080, 348160, 585, 1170, 2340, 4680, 9360, 18720, 37440, 74880, 149760, 299520, 4369, 8738, 17476, 34952, 69904, 139808, 279616, 33825, 67650, 135300, 270600, 266305]

private def initialClauses : List (Resolution.Clause 19) :=
  fours.map (fun s => ⟨0,s⟩) ++
    [⟨~~~firstPattern,firstPattern⟩,⟨~~~reflectedPattern,reflectedPattern⟩] ++
    palettes.map (fun p => ⟨~~~(p.1 ||| p.2),0⟩)

private theorem clause_inputs : List.ofFn (fun i : Fin 144 => FirstRefutation.database i) = initialClauses := by decide +kernel

private theorem invalid_fours : fours.all (fun s => !clean 4 s)=true := by decide +kernel

private theorem interval_certificate (m : BitVec 19) (free : clean 4 m = true) :
    m = firstPattern ∨ m = reflectedPattern ∨
      palettes.any (fun p => contained m (p.1 ||| p.2)) = true := by
  by_contra! missing
  apply FirstRefutation.refute m
  intro j hj
  have hh : FirstRefutation.database j ∈ initialClauses := by
    rw [←clause_inputs]; exact List.mem_ofFn.mpr ⟨⟨j,hj⟩,rfl⟩
  simp only [initialClauses,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hh
  rcases hh with ((⟨s,hs,eq⟩|eq|eq)|⟨p,hp,eq⟩)
  · rw [←eq]
    apply Resolution.missing
    intro sub
    have ok := (clean_iff s (by decide : 1<4)).mpr
      (free_subset (contained_iff.mp sub) ((clean_iff m (by decide)).mp free))
    have notok := List.all_eq_true.mp invalid_fours s hs
    simp [ok] at notok
  · rw [eq]; exact Resolution.different missing.1
  · rw [eq]; exact Resolution.different missing.2.1
  · rw [←eq]
    apply Resolution.outside
    intro live
    have yes : palettes.any (fun p => contained m (p.1 ||| p.2))=true := List.any_eq_true.mpr ⟨p,hp,live⟩
    simp_all

private theorem two_patterns_unpaintable (m : BitVec 19)
    (hm : m=firstPattern ∨ m=reflectedPattern) : ¬paint 2 (decode m) := by
  rcases hm with rfl|rfl <;> apply unpaintable_of_test <;> decide +kernel

/-- Complete classification, including all nonminimal supersets in the interval. -/
theorem classify_nineteen (X : Finset ℕ) (inside : X ⊆ Icc 1 19) :
    (X : Set ℕ).IsAPOfLengthFree 4 ∧ ¬paint 2 X ↔
      X = decode firstPattern ∨ X = decode reflectedPattern := by
  constructor
  · rintro ⟨free,fail⟩
    let m := encode 19 X
    have repr : decode m=X := decode_encode inside
    have cf := (clean_iff m (by decide : 1<4)).mpr (by simpa [repr] using free)
    rcases interval_certificate m cf with h|h|covered
    · exact Or.inl (repr.symm.trans (congrArg decode h))
    · exact Or.inr (repr.symm.trans (congrArg decode h))
    · obtain ⟨p,hp,hc⟩ := List.any_eq_true.mp covered
      have hval : clean 3 p.1 = true ∧ clean 3 p.2 = true := by
        simpa only [Bool.and_eq_true] using List.all_eq_true.mp valid_palettes p hp
      exact (fail (repr ▸ (paint_two_iff m).mpr ⟨p.1,p.2,hval.1,hval.2,hc⟩)).elim
  · rintro (rfl|rfl)
    · exact ⟨(clean_iff _ (by decide)).mp (by decide +kernel),two_patterns_unpaintable _ (Or.inl rfl)⟩
    · exact ⟨(clean_iff _ (by decide)).mp (by decide +kernel),two_patterns_unpaintable _ (Or.inr rfl)⟩

/-- The finite interval predicate used in the reviewed Erdős 142 step first
holds exactly at length nineteen for two colors. -/
theorem bad_two_iff (N : ℕ) : bad 2 N ↔ 19 ≤ N := by
  constructor
  · rintro ⟨X,inside,free,fail⟩
    by_contra! small
    have wider : X ⊆ Icc 1 19 := inside.trans (Icc_subset_Icc_right (by omega))
    have found := (classify_nineteen X wider).mp ⟨free,fail⟩
    have atEnd : 19 ∈ X := by
      rcases found with rfl|rfl <;> decide +kernel
    exact (Nat.not_le_of_gt small) (mem_Icc.mp (inside atEnd)).2
  · intro large
    have cert := (classify_nineteen _ (decode_subset firstPattern)).mpr (Or.inl rfl)
    exact ⟨_,(decode_subset firstPattern).trans (Icc_subset_Icc_right large),cert⟩

theorem first_obstruction_two :
    bad 2 19 ∧ ∀ j<19, ¬bad 2 j :=
  ⟨(bad_two_iff 19).mpr le_rfl,fun j hs h => (Nat.not_le_of_gt hs) ((bad_two_iff j).mp h)⟩

end ArithmeticFolkman
