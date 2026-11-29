import BarkerEffective
import BarkerOriginal
import BarkerArity4

namespace Barker065026
open Finset OMA.S_oeis_a065026 OMA.R_oeis_a065026_R1

def CappedReach (d : ℕ) (F : Finset ℕ) (z : ℕ) : Prop :=
  z∈F.subsetSum ∨ ∃ T ⊆ F,T.Nonempty ∧ T.card ≤ d ∧ (∏ v∈T,v)=z

theorem cap_grow {d : ℕ} (lo : 3 ≤ d) {F : Finset ℕ} {z : ℕ} (h : Reach3 F z) :
    CappedReach d F z := by
  rcases h with s|⟨T,ht,ne,c,p⟩
  · exact Or.inl s
  · exact Or.inr ⟨T,ht,ne,c.trans lo,p⟩

theorem encode_subset (n : ℕ) (T : Finset ℕ) (ht : T ⊆ past n) :
    ∃ l : List ℕ,l.Nodup ∧ (∀ i∈l,2 ≤ i ∧ i<n) ∧ l.length=(T.erase 1).card ∧
      (l.map b).prod=∏ v∈T,v := by
  classical
  let V := T.erase 1
  let S := (Ico 2 n).filter (fun i => b i∈T)
  have image : S.image b=V := by
    ext v
    constructor
    · intro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have indices :=  mem_filter.mp hi
      have two : 2 ≤ b i := (mem_Ico.mp indices.1).1.trans strict_b.le_apply
      exact mem_erase.mpr ⟨by omega,indices.2⟩
    · intro h
      have vmem := mem_of_mem_erase h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (ht vmem)
      have lo := (mem_Ico.mp hi).1
      have ne : i≠1 := by intro e; subst i; exact ne_of_mem_erase h rfl
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,(mem_Ico.mp hi).2⟩,vmem⟩,rfl⟩
  refine ⟨S.toList,S.nodup_toList,?_,?_,?_⟩
  · intro i hi; exact mem_Ico.mp (mem_filter.mp (mem_toList.mp hi)).1
  · change S.toList.length=V.card
    rw [length_toList,← image,card_image_of_injective _ strict_b.injective]
  · rw [prod_map_toList]
    calc
      _ = ∏ v∈S.image b,v := (prod_image (fun _ _ _ _ h => strict_b.injective h)).symm
      _ = _ := by rw [image]; exact Finset.prod_erase T (f:=id) (a:=1) rfl

def ExclusionThrough (d : ℕ) := ∀ (l : List ℕ),2 ≤ l.length → l.length ≤ d →
  (∀ i∈l,2 ≤ i) → ∀ n ≥ 17,(l.map b).prod≠b n

theorem nontrivial_factors {l : List ℕ} {n : ℕ} (hn : 17 ≤ n)
    (earlier : ∀ i∈l,i<n) (eq : (l.map b).prod=b n) : 2 ≤ l.length := by
  by_contra! small
  rcases (show l.length=0 ∨ l.length=1 by omega) with z|one
  · rw [List.length_eq_zero_iff.mp z] at eq
    have big : 17 ≤ b n := hn.trans strict_b.le_apply
    change 1=b n at eq; omega
  · obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp one
    have less := strict_b (earlier j (by simp))
    simp at eq; omega

theorem capped_greedy {d : ℕ} (lo : 3 ≤ d) (exc : ExclusionThrough d) (n : ℕ) (hn : 2 ≤ n) :
    0<b n ∧ ¬CappedReach d (past n) (b n) ∧ ∀ z,0<z → z<b n → CappedReach d (past n) z := by
  obtain ⟨pos,no,covered⟩ := greedy_three n hn
  refine ⟨pos,?_,fun z hz lt => cap_grow lo (covered z hz lt)⟩
  rintro (hs|⟨T,ht,_,card,prod⟩)
  · exact no (Or.inl hs)
  · by_cases early : n<17
    · have table : ∀ j : Fin 17,2 ≤ j.val →
          ∀ T∈((past j.val).filter (fun p => p∣b j.val)).powerset,(∏ p∈T,p)≠b j.val := by decide +kernel
      exact product_filter (table ⟨n,early⟩ hn) T ht prod
    · obtain ⟨l,_,all,len,eq⟩ := encode_subset n T ht
      have collision := eq.trans prod
      have two := nontrivial_factors (by omega) (fun i hi => (all i hi).2) collision
      exact exc l two ((len.le.trans (card_le_card (erase_subset 1 T))).trans card)
        (fun i hi => (all i hi).1) n (by omega) collision

theorem discrepancy_witness {cap : ℕ} (exc : ExclusionThrough cap) {n : ℕ}
    (prior : ∀ i<n,a i=b i) (diff : a n≠b n) :
    b n<a n ∧ ∃ l : List ℕ,l.Nodup ∧ cap<l.length ∧ (∀ i∈l,2 ≤ i ∧ i<n) ∧
      (l.map b).prod=b n ∧ n ≤ 2^(9*l.length+7) := by
  obtain ⟨big,gt,T,ht,_,pr⟩ := first_discrepancy n prior diff
  obtain ⟨l,distinct,all,_,eq⟩ := encode_subset n T ht
  have hit := eq.trans pr
  have low := nontrivial_factors big (fun i hi => (all i hi).2) hit
  have good := fun i hi => (all i hi).1
  have above : cap<l.length := by by_contra! h; exact exc l low h good n big hit
  exact ⟨gt,l,distinct,above,all,hit,logarithmic_factor_bound l low good n hit⟩

theorem exclusion_four : ExclusionThrough 4 := by
  intro l lo hi good n hn
  rcases (show l.length=2 ∨ l.length=3 ∨ l.length=4 by omega) with a|b|c
  · exact no_two_or_three good (.inl a) hn
  · exact no_two_or_three good (.inr b) hn
  · exact no_arity_4 l c good n hn

end Barker065026
