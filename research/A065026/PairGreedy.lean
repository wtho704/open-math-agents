import PairSmall
import PairCheck

namespace BarkerPairs
open Finset OMA.R_oeis_a065026_R1

theorem past_succ (n : ℕ) (hn : 1 ≤ n) : past (n+1)=insert (b n) (past n) := by
  ext z
  simp only [past,mem_image,mem_Ico,mem_insert]
  constructor
  · rintro ⟨i,⟨lo,hi⟩,rfl⟩
    rcases lt_or_eq_of_le (by omega : i ≤ n) with h|rfl
    · exact Or.inr ⟨i,⟨lo,h⟩,rfl⟩
    · exact Or.inl rfl
  · rintro (rfl|⟨i,⟨lo,hi⟩,rfl⟩)
    · exact ⟨n,⟨hn,by omega⟩,rfl⟩
    · exact ⟨i,⟨lo,by omega⟩,rfl⟩

theorem past_pair (k : ℕ) : past (11+2*k)=prefixSet k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 11+2*(k+1)=(11+2*k+1)+1 by omega,past_succ _ (by omega),past_succ _ (by omega),ih,
      show 11+2*k+1=12+2*k by omega,bx,byval]; rfl

theorem short_impossible (n : ℕ) (hn : 11 ≤ n) : ¬ Short (past n) (b n) := by
  classical
  rintro ⟨T,ht,_,card,pr⟩
  let V := T.erase 1
  have all (v : ℕ) (hv : v∈V) : ∃ i,2 ≤ i ∧ i<n ∧ b i=v := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (ht (mem_of_mem_erase hv))
    have d := mem_Ico.mp hi
    have ne : i≠1 := by intro h; subst i; exact ne_of_mem_erase hv eq.symm
    exact ⟨i,by omega,d.2,eq⟩
  let ind (v : ℕ) := if h : v∈V then Classical.choose (all v h) else 0
  have parts (v : ℕ) (hv : v∈V) : 2 ≤ ind v ∧ ind v<n ∧ b (ind v)=v := by
    simpa only [ind,dif_pos hv] using Classical.choose_spec (all v hv)
  let is := V.toList.map ind
  have len : is.length ≤ 2 := by
    simpa [is,V] using (card_le_card (erase_subset 1 T)).trans card
  have low (i : ℕ) (h : i∈is) : 2 ≤ i ∧ i<n := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have q := parts v (mem_toList.mp hv)
    exact ⟨q.1,q.2.1⟩
  have prod : (is.map b).prod=b n := by
    calc
      (is.map b).prod = ∏ v∈V,b (ind v) := by simp [is,List.map_map,Function.comp_def]
      _ = ∏ v∈V,v := prod_congr rfl (fun v hv => (parts v hv).2.2)
      _ = ∏ v∈T,v := Finset.prod_erase T (f:=id) (a:=1) rfl
      _ = b n := pr
  rcases (show is.length=0 ∨ is.length=1 ∨ is.length=2 by omega) with z|one|many
  · have ez := List.length_eq_zero_iff.mp z
    rw [ez] at prod
    have lower : 2 ≤ b n := strict_b.le_apply.trans' (by omega)
    change 1=b n at prod; omega
  · obtain ⟨j,js⟩ := List.length_eq_one_iff.mp one
    have jmem : j∈is := by simp [js]
    have less := strict_b (low _ jmem).2
    simp [js] at prod; omega
  · exact no_pair (fun i h => (low i h).1) many hn prod

/-- The exact greedy law with arbitrary subset sums and products of at most
two distinct earlier entries. The first term is prescribed to be one. -/
theorem greedy_two (n : ℕ) (hn : 2 ≤ n) : IsMex (past n) (b n) := by
  by_cases small : n ≤ 10
  · exact early_two n hn small
  have big : 11 ≤ n := by omega
  have short := short_impossible n big
  have pos : 0<b n := lt_of_lt_of_le (by omega : 0<n) strict_b.le_apply
  let k := (n-11)/2
  rcases (show n=11+2*k ∨ n=12+2*k by dsimp [k]; omega) with eq|eq
  · have h := (short_pair_coverage k).1
    have this : b n∉(past n).subsetSum ∧ ∀ t<b n,Reach2 (past n) t := by
      rw [eq,bx,past_pair]; exact h
    exact ⟨pos,fun z => z.elim this.1 short,fun t _ ht => this.2 t ht⟩
  · have h := (short_pair_coverage k).2
    have prev : past (12+2*k)=insert (x k) (prefixSet k) := by
      rw [show 12+2*k=11+2*k+1 by omega,past_succ _ (by omega),bx,past_pair]
    have this : b n∉(past n).subsetSum ∧ ∀ t<b n,Reach2 (past n) t := by
      rw [eq,byval,prev]; exact h
    exact ⟨pos,fun z => z.elim this.1 short,fun t _ ht => this.2 t ht⟩

theorem predicted_recurrence (n : ℕ) (hn : 11<n) :
    (b n:ℤ)=2*(b (n-2):ℤ)+4*(b (n-4):ℤ)-2*(b (n-6):ℤ) := by
  by_cases small : n ≤ 16
  · interval_cases n <;> decide
  · have q := b_step (n-6) (by omega)
    rw [show n-6+6=n by omega,show n-6+4=n-2 by omega,show n-6+2=n-4 by omega] at q
    omega

theorem sharp_start : b 11=536 ∧ 2*b 9+4*b 7-2*b 5=554 := by decide

end BarkerPairs
