import BarkerModel

namespace Barker065026
open OMA.R_oeis_a065026_R1 OMA.S_oeis_a065026 Finset

def Short (F : Finset ℕ) (z : ℕ) : Prop :=
  ∃ t ⊆ F,t.Nonempty ∧ t.card ≤ 3 ∧ (∏ p ∈ t,p)=z

def Reach3 (F : Finset ℕ) (z : ℕ) : Prop := z ∈ F.subsetSum ∨ Short F z

theorem short_monotone {F G : Finset ℕ} (inc : F ⊆ G) {z : ℕ} (h : Short F z) : Short G z := by
  obtain ⟨t,ht,ne,card,pr⟩ := h
  exact ⟨t,ht.trans inc,ne,card,pr⟩

theorem short_reach {F : Finset ℕ} {z : ℕ} (h : Short F z) : Reachable F z := by
  obtain ⟨t,ht,ne,_,pr⟩ := h
  exact ⟨t,ht,ne,Or.inr pr⟩

theorem short_certificate {F : Finset ℕ} {z : ℕ}
    (h : ∃ t ∈ (F.filter (fun p => p ∣ z)).powerset,t.Nonempty ∧ t.card ≤ 3 ∧ (∏ p ∈ t,p)=z) :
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
  | 0 => {8,50,134,452,536,1256,3752}
  | k+1 => insert (s k-u k) (holes k)

structure Shape (k : ℕ) : Prop where
  two : 2∈prefixSet k
  twice : ∃ q∈prefixSet k,2<q ∧ s k-u k=2*q
  top : u k∈holes k
  second : v k∈holes k
  profile : ∀ h∈holes k,0<h ∧ h≤u k ∧ (h=u k ∨ h=v k ∨ 2*h<v k)
  cover : ∀ h∈holes k,Short (prefixSet k) h
  sums : ∀ t,t∈(prefixSet k).subsetSum ↔ t ≤ s k ∧ t∉holes k ∧ s k-t∉holes k

theorem shape (k : ℕ) : Shape k := by
  induction k with
  | zero =>
    refine ⟨by decide,⟨5728,by decide,by decide,by decide⟩,by decide,by decide,by decide,?_,initial_data.2.2⟩
    intro h hh; apply short_certificate
    exact (by decide : ∀ z∈holes 0, ∃ t∈((prefixSet 0).filter (fun p => p∣z)).powerset,
      t.Nonempty ∧ t.card≤3 ∧ (∏ p∈t,p)=z) h hh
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
    (x k∉(prefixSet k).subsetSum ∧ ∀ z<x k,Reach3 (prefixSet k) z) ∧
    (y k∉(insert (x k) (prefixSet k)).subsetSum ∧ ∀ z<y k,Reach3 (insert (x k) (prefixSet k)) z) := by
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

end Barker065026
