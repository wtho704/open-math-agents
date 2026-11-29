import research.ArithmeticFolkmanLinearData
import research.ArithmeticFolkmanIncidence

/-! # The ordered midpoint classification -/

namespace ArithmeticFolkman.Geometry
open ArithmeticFolkman.NineIncidence Finset

set_option maxRecDepth 8192 in
theorem link_masks : parts.map (List.map Certificate.mask) = forbidden := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem color_data : testColors.all (fun p => p.2 == monoMask p.1)=true := by decide +kernel

/-- All nine-element non-two-colorable ordered sets have one of exactly
24 primitive gap signatures. The converse and the four-free subfamily appear
in the classification file. -/
theorem global_gap_necessity {x : Fin 9 → ℕ} (inc : StrictMono x)
    (fail : ¬ paint 2 (univ.image x)) : classified (gapsOf x) := by
  let m := truth (gapsOf x)
  have hc : testColors.all (fun p => (m &&& p.2) != 0) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have eq := beq_iff_eq.mp (List.all_eq_true.mp color_data p hp)
    simpa [eq,m] using color_hit inc fail p.1
  have force := NineIncidence.force m hc
  rw [←link_masks] at force
  obtain ⟨masks,hm,hm'⟩ := List.any_eq_true.mp force
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
  obtain ⟨s,hs,used⟩ := List.any_eq_true.mp hm'
  obtain ⟨c,inside,rfl⟩ := List.mem_map.mp hs
  exact check_sound c (List.all_eq_true.mp (List.all_eq_true.mp all_verified B hB) c inside)
    _ (gaps_pos x inc) used

end ArithmeticFolkman.Geometry
