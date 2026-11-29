import BarkerCoverage

namespace Barker065026
open OMA.R_oeis_a065026_R1 OMA.S_oeis_a065026 Finset

def past (n : ℕ) : Finset ℕ := (Ico 1 n).image b

def IsMex (F : Finset ℕ) (z : ℕ) : Prop :=
  0<z ∧ ¬ Reach3 F z ∧ ∀ t,0<t → t<z → Reach3 F t

theorem finite_mex_three {F E : Finset ℕ} {s z : ℕ} (hp : 0<z)
    (old : ∀ t,t∈F.subsetSum ↔ t ≤ s ∧ t∉E) (gap : s<z ∨ z∈E)
    (pr : ∀ t∈(F.filter (fun p => p∣z)).powerset,(∏ p∈t,p)≠z)
    (covered : ∀ m∈E.filter (·<z) ∪ Ioo s z,
      ∃ t∈(F.filter (fun p => p∣m)).powerset,t.Nonempty ∧ t.card≤3 ∧ (∏ p∈t,p)=m) : IsMex F z := by
  refine ⟨hp,?_,?_⟩
  · rintro (hs|⟨t,ht,_,_,eq⟩)
    · obtain ⟨le,ne⟩ := (old _).mp hs
      rcases gap with h|h
      · omega
      · exact ne h
    · exact product_filter pr t ht eq
  · intro t pos small
    by_cases hs : t∈F.subsetSum
    · exact Or.inl hs
    · right; apply short_certificate
      apply covered
      rw [old] at hs
      by_cases le : t ≤ s
      · exact mem_union_left _ (mem_filter.mpr ⟨by tauto,small⟩)
      · exact mem_union_right _ (mem_Ioo.mpr ⟨by omega,small⟩)

theorem early_three (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 16) : IsMex (past n) (b n) := by
  have s0 (x : ℕ) : x ∈ (∅ : Finset ℕ).subsetSum ↔ x ≤ 0 ∧ x ∉ (∅ : Finset ℕ) := by
    simp [Finset.subsetSum]
  have fresh1 : 1 ∉ (∅ : Finset ℕ) := by decide
  have union1 : insert 1 (∅ : Finset ℕ) = ([1] : List ℕ).toFinset := by decide
  have gap1 : (∅ : Finset ℕ).filter (·<1) ∪ (((∅ : Finset ℕ).filter (fun z => 0<1+z ∨ 1+z ∈ (∅ : Finset ℕ))).image (1+·)) ∪ Ioo 0 1 = (∅ : Finset ℕ) := by decide
  have s1 (x : ℕ) : x ∈ ([1] : List ℕ).toFinset.subsetSum ↔ x ≤ 1 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh1 s0 (by decide) x
    rwa [union1,gap1] at r
  have fresh2 : 2 ∉ ([1] : List ℕ).toFinset := by decide
  have union2 : insert 2 ([1] : List ℕ).toFinset = ([1, 2] : List ℕ).toFinset := by decide
  have gap2 : (∅ : Finset ℕ).filter (·<2) ∪ (((∅ : Finset ℕ).filter (fun z => 1<2+z ∨ 2+z ∈ (∅ : Finset ℕ))).image (2+·)) ∪ Ioo 1 2 = (∅ : Finset ℕ) := by decide
  have s2 (x : ℕ) : x ∈ ([1, 2] : List ℕ).toFinset.subsetSum ↔ x ≤ 3 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh2 s1 (by decide) x
    rwa [union2,gap2] at r
  have mex2 := finite_mex_three (F:=([1] : List ℕ).toFinset) (z:=2) (by decide) s1 (by decide) (by decide) (by decide)
  have stage2 : IsMex (past 2) (b 2) := by
    have seteq : past 2=([1] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex2
  have fresh3 : 4 ∉ ([1, 2] : List ℕ).toFinset := by decide
  have union3 : insert 4 ([1, 2] : List ℕ).toFinset = ([1, 2, 4] : List ℕ).toFinset := by decide
  have gap3 : (∅ : Finset ℕ).filter (·<4) ∪ (((∅ : Finset ℕ).filter (fun z => 3<4+z ∨ 4+z ∈ (∅ : Finset ℕ))).image (4+·)) ∪ Ioo 3 4 = (∅ : Finset ℕ) := by decide
  have s3 (x : ℕ) : x ∈ ([1, 2, 4] : List ℕ).toFinset.subsetSum ↔ x ≤ 7 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh3 s2 (by decide) x
    rwa [union3,gap3] at r
  have mex3 := finite_mex_three (F:=([1, 2] : List ℕ).toFinset) (z:=4) (by decide) s2 (by decide) (by decide) (by decide)
  have stage3 : IsMex (past 3) (b 3) := by
    have seteq : past 3=([1, 2] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex3
  have fresh4 : 9 ∉ ([1, 2, 4] : List ℕ).toFinset := by decide
  have union4 : insert 9 ([1, 2, 4] : List ℕ).toFinset = ([1, 2, 4, 9] : List ℕ).toFinset := by decide
  have gap4 : (∅ : Finset ℕ).filter (·<9) ∪ (((∅ : Finset ℕ).filter (fun z => 7<9+z ∨ 9+z ∈ (∅ : Finset ℕ))).image (9+·)) ∪ Ioo 7 9 = ({8} : Finset ℕ) := by decide
  have s4 (x : ℕ) : x ∈ ([1, 2, 4, 9] : List ℕ).toFinset.subsetSum ↔ x ≤ 16 ∧ x ∉ ({8} : Finset ℕ) := by
    have r := sum_holes_insert fresh4 s3 (by decide) x
    rwa [union4,gap4] at r
  have mex4 := finite_mex_three (F:=([1, 2, 4] : List ℕ).toFinset) (z:=9) (by decide) s3 (by decide) (by decide) (by decide)
  have stage4 : IsMex (past 4) (b 4) := by
    have seteq : past 4=([1, 2, 4] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex4
  have fresh5 : 17 ∉ ([1, 2, 4, 9] : List ℕ).toFinset := by decide
  have union5 : insert 17 ([1, 2, 4, 9] : List ℕ).toFinset = ([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
  have gap5 : ({8} : Finset ℕ).filter (·<17) ∪ ((({8} : Finset ℕ).filter (fun z => 16<17+z ∨ 17+z ∈ ({8} : Finset ℕ))).image (17+·)) ∪ Ioo 16 17 = ({8, 25} : Finset ℕ) := by decide
  have s5 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17] : List ℕ).toFinset.subsetSum ↔ x ≤ 33 ∧ x ∉ ({8, 25} : Finset ℕ) := by
    have r := sum_holes_insert fresh5 s4 (by decide) x
    rwa [union5,gap5] at r
  have mex5 := finite_mex_three (F:=([1, 2, 4, 9] : List ℕ).toFinset) (z:=17) (by decide) s4 (by decide) (by decide) (by decide)
  have stage5 : IsMex (past 5) (b 5) := by
    have seteq : past 5=([1, 2, 4, 9] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex5
  have fresh6 : 25 ∉ ([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
  have union6 : insert 25 ([1, 2, 4, 9, 17] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
  have gap6 : ({8, 25} : Finset ℕ).filter (·<25) ∪ ((({8, 25} : Finset ℕ).filter (fun z => 33<25+z ∨ 25+z ∈ ({8, 25} : Finset ℕ))).image (25+·)) ∪ Ioo 33 25 = ({8, 50} : Finset ℕ) := by decide
  have s6 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset.subsetSum ↔ x ≤ 58 ∧ x ∉ ({8, 50} : Finset ℕ) := by
    have r := sum_holes_insert fresh6 s5 (by decide) x
    rwa [union6,gap6] at r
  have mex6 := finite_mex_three (F:=([1, 2, 4, 9, 17] : List ℕ).toFinset) (z:=25) (by decide) s5 (by decide) (by decide) (by decide)
  have stage6 : IsMex (past 6) (b 6) := by
    have seteq : past 6=([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex6
  have fresh7 : 59 ∉ ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
  have union7 : insert 59 ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
  have gap7 : ({8, 50} : Finset ℕ).filter (·<59) ∪ ((({8, 50} : Finset ℕ).filter (fun z => 58<59+z ∨ 59+z ∈ ({8, 50} : Finset ℕ))).image (59+·)) ∪ Ioo 58 59 = ({8, 50, 67, 109} : Finset ℕ) := by decide
  have s7 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset.subsetSum ↔ x ≤ 117 ∧ x ∉ ({8, 50, 67, 109} : Finset ℕ) := by
    have r := sum_holes_insert fresh7 s6 (by decide) x
    rwa [union7,gap7] at r
  have mex7 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25] : List ℕ).toFinset) (z:=59) (by decide) s6 (by decide) (by decide) (by decide)
  have stage7 : IsMex (past 7) (b 7) := by
    have seteq : past 7=([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex7
  have fresh8 : 67 ∉ ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
  have union8 : insert 67 ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
  have gap8 : ({8, 50, 67, 109} : Finset ℕ).filter (·<67) ∪ ((({8, 50, 67, 109} : Finset ℕ).filter (fun z => 117<67+z ∨ 67+z ∈ ({8, 50, 67, 109} : Finset ℕ))).image (67+·)) ∪ Ioo 117 67 = ({8, 50, 134, 176} : Finset ℕ) := by decide
  have s8 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset.subsetSum ↔ x ≤ 184 ∧ x ∉ ({8, 50, 134, 176} : Finset ℕ) := by
    have r := sum_holes_insert fresh8 s7 (by decide) x
    rwa [union8,gap8] at r
  have mex8 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset) (z:=67) (by decide) s7 (by decide) (by decide) (by decide)
  have stage8 : IsMex (past 8) (b 8) := by
    have seteq : past 8=([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex8
  have fresh9 : 176 ∉ ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
  have union9 : insert 176 ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
  have gap9 : ({8, 50, 134, 176} : Finset ℕ).filter (·<176) ∪ ((({8, 50, 134, 176} : Finset ℕ).filter (fun z => 184<176+z ∨ 176+z ∈ ({8, 50, 134, 176} : Finset ℕ))).image (176+·)) ∪ Ioo 184 176 = ({8, 50, 134, 226, 310, 352} : Finset ℕ) := by decide
  have s9 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset.subsetSum ↔ x ≤ 360 ∧ x ∉ ({8, 50, 134, 226, 310, 352} : Finset ℕ) := by
    have r := sum_holes_insert fresh9 s8 (by decide) x
    rwa [union9,gap9] at r
  have mex9 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset) (z:=176) (by decide) s8 (by decide) (by decide) (by decide)
  have stage9 : IsMex (past 9) (b 9) := by
    have seteq : past 9=([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex9
  have fresh10 : 226 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
  have union10 : insert 226 ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset := by decide
  have gap10 : ({8, 50, 134, 226, 310, 352} : Finset ℕ).filter (·<226) ∪ ((({8, 50, 134, 226, 310, 352} : Finset ℕ).filter (fun z => 360<226+z ∨ 226+z ∈ ({8, 50, 134, 226, 310, 352} : Finset ℕ))).image (226+·)) ∪ Ioo 360 226 = ({8, 50, 134, 452, 536, 578} : Finset ℕ) := by decide
  have s10 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset.subsetSum ↔ x ≤ 586 ∧ x ∉ ({8, 50, 134, 452, 536, 578} : Finset ℕ) := by
    have r := sum_holes_insert fresh10 s9 (by decide) x
    rwa [union10,gap10] at r
  have mex10 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset) (z:=226) (by decide) s9 (by decide) (by decide) (by decide)
  have stage10 : IsMex (past 10) (b 10) := by
    have seteq : past 10=([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex10
  have fresh11 : 578 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset := by decide
  have union11 : insert 578 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset := by decide
  have gap11 : ({8, 50, 134, 452, 536, 578} : Finset ℕ).filter (·<578) ∪ ((({8, 50, 134, 452, 536, 578} : Finset ℕ).filter (fun z => 586<578+z ∨ 578+z ∈ ({8, 50, 134, 452, 536, 578} : Finset ℕ))).image (578+·)) ∪ Ioo 586 578 = ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ) := by decide
  have s11 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset.subsetSum ↔ x ≤ 1164 ∧ x ∉ ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ) := by
    have r := sum_holes_insert fresh11 s10 (by decide) x
    rwa [union11,gap11] at r
  have mex11 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset) (z:=578) (by decide) s10 (by decide) (by decide) (by decide)
  have stage11 : IsMex (past 11) (b 11) := by
    have seteq : past 11=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex11
  have fresh12 : 628 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset := by decide
  have union12 : insert 628 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset := by decide
  have gap12 : ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ).filter (·<628) ∪ ((({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ).filter (fun z => 1164<628+z ∨ 628+z ∈ ({8, 50, 134, 452, 536, 628, 712, 1030, 1114, 1156} : Finset ℕ))).image (628+·)) ∪ Ioo 1164 628 = ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ) := by decide
  have s12 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset.subsetSum ↔ x ≤ 1792 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ) := by
    have r := sum_holes_insert fresh12 s11 (by decide) x
    rwa [union12,gap12] at r
  have mex12 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset) (z:=628) (by decide) s11 (by decide) (by decide) (by decide)
  have stage12 : IsMex (past 12) (b 12) := by
    have seteq : past 12=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex12
  have fresh13 : 1340 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset := by decide
  have union13 : insert 1340 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset := by decide
  have gap13 : ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ).filter (·<1340) ∪ ((({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ).filter (fun z => 1792<1340+z ∨ 1340+z ∈ ({8, 50, 134, 452, 536, 1256, 1340, 1658, 1742, 1784} : Finset ℕ))).image (1340+·)) ∪ Ioo 1792 1340 = ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ) := by decide
  have s13 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset.subsetSum ↔ x ≤ 3132 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ) := by
    have r := sum_holes_insert fresh13 s12 (by decide) x
    rwa [union13,gap13] at r
  have mex13 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset) (z:=1340) (by decide) s12 (by decide) (by decide) (by decide)
  have stage13 : IsMex (past 13) (b 13) := by
    have seteq : past 13=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex13
  have fresh14 : 1876 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset := by decide
  have union14 : insert 1876 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset := by decide
  have gap14 : ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ).filter (·<1876) ∪ ((({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ).filter (fun z => 3132<1876+z ∨ 1876+z ∈ ({8, 50, 134, 452, 536, 1256, 1876, 2596, 2680, 2998, 3082, 3124} : Finset ℕ))).image (1876+·)) ∪ Ioo 3132 1876 = ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ) := by decide
  have s14 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset.subsetSum ↔ x ≤ 5008 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ) := by
    have r := sum_holes_insert fresh14 s13 (by decide) x
    rwa [union14,gap14] at r
  have mex14 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset) (z:=1876) (by decide) s13 (by decide) (by decide) (by decide)
  have stage14 : IsMex (past 14) (b 14) := by
    have seteq : past 14=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex14
  have fresh15 : 4472 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset := by decide
  have union15 : insert 4472 ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset := by decide
  have gap15 : ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ).filter (·<4472) ∪ ((({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ).filter (fun z => 5008<4472+z ∨ 4472+z ∈ ({8, 50, 134, 452, 536, 1256, 3752, 4472, 4556, 4874, 4958, 5000} : Finset ℕ))).image (4472+·)) ∪ Ioo 5008 4472 = ({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ) := by decide
  have s15 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset.subsetSum ↔ x ≤ 9480 ∧ x ∉ ({8, 50, 134, 452, 536, 1256, 3752, 5728, 8224, 8944, 9028, 9346, 9430, 9472} : Finset ℕ) := by
    have r := sum_holes_insert fresh15 s14 (by decide) x
    rwa [union15,gap15] at r
  have mex15 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset) (z:=4472) (by decide) s14 (by decide) (by decide) (by decide)
  have stage15 : IsMex (past 15) (b 15) := by
    have seteq : past 15=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex15
  have mex16 := finite_mex_three (F:=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset) (z:=5728) (by decide) s15 (by decide) (by decide) (by decide)
  have stage16 : IsMex (past 16) (b 16) := by
    have seteq : past 16=([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472] : List ℕ).toFinset := by decide
    rw [seteq]; exact mex16
  interval_cases n <;> assumption

end Barker065026
