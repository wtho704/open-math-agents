import research.ArithmeticFolkmanNinePart0
import research.ArithmeticFolkmanNinePart1
import research.ArithmeticFolkmanNinePart2
import research.ArithmeticFolkmanNinePart3
import research.ArithmeticFolkmanNinePart4
import research.ArithmeticFolkmanNinePart5
import research.ArithmeticFolkmanNinePart6
import research.ArithmeticFolkmanNinePart7

/-! # Resolution of the full midpoint incidence formula -/
namespace ArithmeticFolkman.NineRefutation
open Resolution

theorem refute (m : BitVec 84) (initial : Prefix database m 2168) : False := by
  have v0 := part0 m initial
  have v1 := part1 m v0
  have v2 := part2 m v1
  have v3 := part3 m v2
  have v4 := part4 m v3
  have v5 := part5 m v4
  have v6 := part6 m v5
  have v7 := part7 m v6
  obtain ⟨i,hi|hi⟩ := v7 11516 (by decide) <;> have h := hi.1 <;> change (0 : BitVec 84).getLsbD i.val=true at h <;> simp [BitVec.getLsbD] at h
end ArithmeticFolkman.NineRefutation
