import PairModel

namespace BarkerPairs
open OMA.R_oeis_a065026_R1 OMA.S_oeis_a065026 Finset

def Short (F : Finset ℕ) (z : ℕ) : Prop :=
  ∃ t ⊆ F,t.Nonempty ∧ t.card ≤ 2 ∧ (∏ p ∈ t,p)=z

def Reach2 (F : Finset ℕ) (z : ℕ) : Prop := z ∈ F.subsetSum ∨ Short F z

theorem short_monotone {F G : Finset ℕ} (inc : F ⊆ G) {z : ℕ} (h : Short F z) : Short G z := by
  obtain ⟨t,ht,ne,card,pr⟩ := h
  exact ⟨t,ht.trans inc,ne,card,pr⟩

theorem short_reach {F : Finset ℕ} {z : ℕ} (h : Short F z) : Reachable F z := by
  obtain ⟨t,ht,ne,_,pr⟩ := h
  exact ⟨t,ht,ne,Or.inr pr⟩

theorem short_certificate {F : Finset ℕ} {z : ℕ}
    (h : ∃ t ∈ (F.filter (fun p => p ∣ z)).powerset,t.Nonempty ∧ t.card ≤ 2 ∧ (∏ p ∈ t,p)=z) :
    Short F z := by
  obtain ⟨t,ht,ne,hc,pr⟩ := h
  exact ⟨t,fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).1,ne,hc,pr⟩

theorem twofold_short {F : Finset ℕ} {q : ℕ} (two : 2∈F) (iq : q∈F) (big : 2<q) : Short F (2*q) := by
  refine ⟨{2,q},?_,by simp,?_,?_⟩
  · intro p hp; simp only [mem_insert,mem_singleton] at hp; rcases hp with rfl|rfl <;> assumption
  · have ne : (2:ℕ)∉({q}:Finset ℕ) := by simp; omega
    simp [ne]
  · rw [prod_insert (by simp; omega),prod_singleton]

def holes : ℕ → Finset ℕ
  | 0 => {8,50,134}
  | k+1 => insert (s k-u k) (holes k)

structure Shape (k : ℕ) : Prop where
  two : 2∈prefixSet k
  twice : ∃ q∈prefixSet k,2<q ∧ s k-u k=2*q
  top : u k∈holes k
  second : v k∈holes k
  profile : ∀ h∈holes k,0<h ∧ h≤u k ∧ (h=u k ∨ h=v k ∨ 2*h<v k)
  cover : ∀ h∈holes k,Short (prefixSet k) h
  sums : ∀ t,t∈(prefixSet k).subsetSum ↔ t ≤ s k ∧ t∉holes k ∧ s k-t∉holes k

theorem initial_sums : ∀ t,t∈(prefixSet 0).subsetSum ↔ t ≤ s 0 ∧ t∉holes 0 ∧ s 0-t∉holes 0 := by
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
  have fresh3 : 4 ∉ ([1, 2] : List ℕ).toFinset := by decide
  have union3 : insert 4 ([1, 2] : List ℕ).toFinset = ([1, 2, 4] : List ℕ).toFinset := by decide
  have gap3 : (∅ : Finset ℕ).filter (·<4) ∪ (((∅ : Finset ℕ).filter (fun z => 3<4+z ∨ 4+z ∈ (∅ : Finset ℕ))).image (4+·)) ∪ Ioo 3 4 = (∅ : Finset ℕ) := by decide
  have s3 (x : ℕ) : x ∈ ([1, 2, 4] : List ℕ).toFinset.subsetSum ↔ x ≤ 7 ∧ x ∉ (∅ : Finset ℕ) := by
    have r := sum_holes_insert fresh3 s2 (by decide) x
    rwa [union3,gap3] at r
  have fresh4 : 9 ∉ ([1, 2, 4] : List ℕ).toFinset := by decide
  have union4 : insert 9 ([1, 2, 4] : List ℕ).toFinset = ([1, 2, 4, 9] : List ℕ).toFinset := by decide
  have gap4 : (∅ : Finset ℕ).filter (·<9) ∪ (((∅ : Finset ℕ).filter (fun z => 7<9+z ∨ 9+z ∈ (∅ : Finset ℕ))).image (9+·)) ∪ Ioo 7 9 = ({8} : Finset ℕ) := by decide
  have s4 (x : ℕ) : x ∈ ([1, 2, 4, 9] : List ℕ).toFinset.subsetSum ↔ x ≤ 16 ∧ x ∉ ({8} : Finset ℕ) := by
    have r := sum_holes_insert fresh4 s3 (by decide) x
    rwa [union4,gap4] at r
  have fresh5 : 17 ∉ ([1, 2, 4, 9] : List ℕ).toFinset := by decide
  have union5 : insert 17 ([1, 2, 4, 9] : List ℕ).toFinset = ([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
  have gap5 : ({8} : Finset ℕ).filter (·<17) ∪ ((({8} : Finset ℕ).filter (fun z => 16<17+z ∨ 17+z ∈ ({8} : Finset ℕ))).image (17+·)) ∪ Ioo 16 17 = ({8, 25} : Finset ℕ) := by decide
  have s5 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17] : List ℕ).toFinset.subsetSum ↔ x ≤ 33 ∧ x ∉ ({8, 25} : Finset ℕ) := by
    have r := sum_holes_insert fresh5 s4 (by decide) x
    rwa [union5,gap5] at r
  have fresh6 : 25 ∉ ([1, 2, 4, 9, 17] : List ℕ).toFinset := by decide
  have union6 : insert 25 ([1, 2, 4, 9, 17] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
  have gap6 : ({8, 25} : Finset ℕ).filter (·<25) ∪ ((({8, 25} : Finset ℕ).filter (fun z => 33<25+z ∨ 25+z ∈ ({8, 25} : Finset ℕ))).image (25+·)) ∪ Ioo 33 25 = ({8, 50} : Finset ℕ) := by decide
  have s6 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset.subsetSum ↔ x ≤ 58 ∧ x ∉ ({8, 50} : Finset ℕ) := by
    have r := sum_holes_insert fresh6 s5 (by decide) x
    rwa [union6,gap6] at r
  have fresh7 : 59 ∉ ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset := by decide
  have union7 : insert 59 ([1, 2, 4, 9, 17, 25] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
  have gap7 : ({8, 50} : Finset ℕ).filter (·<59) ∪ ((({8, 50} : Finset ℕ).filter (fun z => 58<59+z ∨ 59+z ∈ ({8, 50} : Finset ℕ))).image (59+·)) ∪ Ioo 58 59 = ({8, 50, 67, 109} : Finset ℕ) := by decide
  have s7 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset.subsetSum ↔ x ≤ 117 ∧ x ∉ ({8, 50, 67, 109} : Finset ℕ) := by
    have r := sum_holes_insert fresh7 s6 (by decide) x
    rwa [union7,gap7] at r
  have fresh8 : 67 ∉ ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset := by decide
  have union8 : insert 67 ([1, 2, 4, 9, 17, 25, 59] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
  have gap8 : ({8, 50, 67, 109} : Finset ℕ).filter (·<67) ∪ ((({8, 50, 67, 109} : Finset ℕ).filter (fun z => 117<67+z ∨ 67+z ∈ ({8, 50, 67, 109} : Finset ℕ))).image (67+·)) ∪ Ioo 117 67 = ({8, 50, 134, 176} : Finset ℕ) := by decide
  have s8 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset.subsetSum ↔ x ≤ 184 ∧ x ∉ ({8, 50, 134, 176} : Finset ℕ) := by
    have r := sum_holes_insert fresh8 s7 (by decide) x
    rwa [union8,gap8] at r
  have fresh9 : 176 ∉ ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset := by decide
  have union9 : insert 176 ([1, 2, 4, 9, 17, 25, 59, 67] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
  have gap9 : ({8, 50, 134, 176} : Finset ℕ).filter (·<176) ∪ ((({8, 50, 134, 176} : Finset ℕ).filter (fun z => 184<176+z ∨ 176+z ∈ ({8, 50, 134, 176} : Finset ℕ))).image (176+·)) ∪ Ioo 184 176 = ({8, 50, 134, 226, 310, 352} : Finset ℕ) := by decide
  have s9 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset.subsetSum ↔ x ≤ 360 ∧ x ∉ ({8, 50, 134, 226, 310, 352} : Finset ℕ) := by
    have r := sum_holes_insert fresh9 s8 (by decide) x
    rwa [union9,gap9] at r
  have fresh10 : 226 ∉ ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset := by decide
  have union10 : insert 226 ([1, 2, 4, 9, 17, 25, 59, 67, 176] : List ℕ).toFinset = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset := by decide
  have gap10 : ({8, 50, 134, 226, 310, 352} : Finset ℕ).filter (·<226) ∪ ((({8, 50, 134, 226, 310, 352} : Finset ℕ).filter (fun z => 360<226+z ∨ 226+z ∈ ({8, 50, 134, 226, 310, 352} : Finset ℕ))).image (226+·)) ∪ Ioo 360 226 = ({8, 50, 134, 452, 536, 578} : Finset ℕ) := by decide
  have s10 (x : ℕ) : x ∈ ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226] : List ℕ).toFinset.subsetSum ↔ x ≤ 586 ∧ x ∉ ({8, 50, 134, 452, 536, 578} : Finset ℕ) := by
    have r := sum_holes_insert fresh10 s9 (by decide) x
    rwa [union10,gap10] at r
  intro t
  change t∈([1,2,4,9,17,25,59,67,176,226]:List ℕ).toFinset.subsetSum ↔ t ≤ 586 ∧ t∉({8,50,134}:Finset ℕ) ∧ 586-t∉({8,50,134}:Finset ℕ)
  rw [s10]
  simp only [mem_insert,mem_singleton]
  omega

theorem shape (k : ℕ) : Shape k := by
  induction k with
  | zero =>
    refine ⟨by decide,⟨226,by decide,by decide,by decide⟩,by decide,by decide,by decide,?_,initial_sums⟩
    intro h hh; apply short_certificate
    exact (by decide : ∀ z∈holes 0, ∃ t∈((prefixSet 0).filter (fun p => p∣z)).powerset,
      t.Nonempty ∧ t.card≤2 ∧ (∏ p∈t,p)=z) h hh
  | succ k ih =>
    obtain ⟨vp,sep,tot⟩ := bound k
    obtain ⟨q,hq,big,eq⟩ := ih.twice
    have hit : Short (prefixSet k) (s k-u k) := eq ▸ twofold_short ih.two hq big
    have geo := pair_geometry ih.top ih.second vp sep tot ih.profile ih.sums
      (fun h hh => short_reach (ih.cover h hh)) (short_reach hit)
    refine ⟨mem_insert_of_mem (mem_insert_of_mem ih.two),⟨y k,mem_insert_self _ _,?_,?_⟩,
      mem_insert_self _ _,mem_insert_of_mem ih.top,geo.2.2.2.1,?_,geo.2.2.1⟩
    · change 2<s k-v k+u k; omega
    · change s k+(s k-v k)+(s k-v k+u k)-(s k-u k)=2*(s k-v k+u k); omega
    · intro h hh; apply short_monotone ((subset_insert (x k) _).trans (subset_insert (y k) _))
      rcases mem_insert.mp hh with rfl|old
      · exact hit
      · exact ih.cover h old

theorem short_pair_coverage (k : ℕ) :
    (x k∉(prefixSet k).subsetSum ∧ ∀ z<x k,Reach2 (prefixSet k) z) ∧
    (y k∉(insert (x k) (prefixSet k)).subsetSum ∧ ∀ z<y k,Reach2 (insert (x k) (prefixSet k)) z) := by
  have now := shape k
  obtain ⟨vp,sep,tot⟩ := bound k
  obtain ⟨q,hq,big,eq⟩ := now.twice
  have hit : Short (prefixSet k) (s k-u k) := eq ▸ twofold_short now.two hq big
  have geo := pair_geometry now.top now.second vp sep tot now.profile now.sums
    (fun h hh => short_reach (now.cover h hh)) (short_reach hit)
  have xf : x k ∉ prefixSet k := fun h => geo.1.1 (subset_subsetSum h)
  have yf : y k ∉ insert (x k) (prefixSet k) := fun h => geo.2.1.1 (subset_subsetSum h)
  have xy : x k<y k := by change s k-v k<s k-v k+u k; omega
  have aux (z : ℕ) (hz : z<y k) : z∈(insert (x k) (prefixSet k)).subsetSum ∨ Short (prefixSet k) z := by
    by_cases mem : z∈holes (k+1)
    · right; rcases mem_insert.mp mem with rfl|h
      · exact hit
      · exact now.cover _ h
    · left
      have high : s (k+1)-z ∉ holes (k+1) := by
        intro bad
        have lb := ((shape (k+1)).profile _ bad).2.1
        change s k+x k+y k-z ≤ s k-u k at lb
        omega
      have le : z ≤ s (k+1) := by change z ≤ s k+x k+y k; omega
      have final := ((shape (k+1)).sums z).mpr ⟨le,mem,high⟩
      exact ((insert_sums yf z).mp final).resolve_right (by omega)
  refine ⟨⟨geo.1.1,?_⟩,⟨geo.2.1.1,?_⟩⟩
  · intro z hz; rcases aux z (hz.trans xy) with hs|hh
    · exact Or.inl (((insert_sums xf z).mp hs).resolve_right (by omega))
    · exact Or.inr hh
  · intro z hz; exact (aux z hz).imp id (short_monotone (subset_insert _ _))

end BarkerPairs
