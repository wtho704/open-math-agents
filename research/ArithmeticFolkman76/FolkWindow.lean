import FolkSemantics
import research.ArithmeticFolkmanBudget

/-! A 39-point subset of the 76-term interval supplies a forbidden pair of 38-term populations. -/
namespace FolkGeometry
open Finset ArithmeticFolkman Erdos142

def slide (b : ℕ → Bool) (s : ℕ) : ℕ → Bool := fun i => b (s+i)

theorem tally_slide (b : ℕ → Bool) (s k : ℕ) : tally (slide b s) 0 k=tally b s k := by
  simp [tally,slide]

theorem free_slide {b : ℕ → Bool} {n} (h : FourFree b n) {s k : ℕ} (inside : s+k≤n) : FourFree (slide b s) k := by
  intro a d hd bound hs
  apply h (s+a) d hd (by omega)
  simpa [slide,Nat.add_assoc] using hs

def backwards (b : ℕ → Bool) (u : ℕ) : ℕ → Bool := fun i => b (u-i)

theorem free_backwards {b : ℕ → Bool} {u} (h : FourFree b (u+1)) : FourFree (backwards b u) (u+1) := by
  intro a d hd e hit
  dsimp [backwards] at hit
  obtain ⟨p,q,r,s⟩ := hit
  let x := u-(a+3*d)
  apply h x d hd (by dsimp [x]; omega)
  refine ⟨s,?_,?_,?_⟩
  · rwa [show x+d=u-(a+2*d) by dsimp [x]; omega]
  · rwa [show x+2*d=u-(a+d) by dsimp [x]; omega]
  · rwa [show x+3*d=u-a by dsimp [x]; omega]

theorem tally_back (b : ℕ → Bool) {u s k : ℕ} (inside : s+k≤u) :
    tally (backwards b u) s (k+1)=tally b (u-(s+k)) (k+1) := by
  change (∑ i ∈ range (k+1), if b (u-(s+i)) then 1 else 0) = ∑ i ∈ range (k+1), if b (u-(s+k)+i) then (1:ℕ) else 0
  rw [←Finset.sum_flip (n:=k) (fun i => if b (u-(s+k)+i) then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show u-(s+i)=u-(s+k)+(k-i) by omega]

theorem whole_bound
    (h38 : ∀ b, FourFree b 38 → tally b 0 38<22)
    (h20 : ∀ b, FourFree b 76 → 20≤tally b 0 38 → 19≤tally b 38 38 → False)
    (h21 : ∀ b, FourFree b 76 → 21≤tally b 0 38 → 18≤tally b 38 38 → False)
    (b : ℕ → Bool) (free : FourFree b 76) : tally b 0 76≤38 := by
  have hl : tally b 0 38 < 22 := by
    simpa only [tally_slide] using h38 (slide b 0) (free_slide free (s:=0) (k:=38) (by decide))
  have hr : tally b 38 38 < 22 := by
    simpa only [tally_slide] using h38 (slide b 38) (free_slide free (s:=38) (k:=38) (by decide))
  have sum : tally b 0 76=tally b 0 38+tally b 38 38 := tally_split b 0 38 38
  have rev := free_backwards (u:=75) free
  have a : tally (backwards b 75) 0 38=tally b 38 38 := tally_back (s:=0) (k:=37) b (by decide)
  have c : tally (backwards b 75) 38 38=tally b 0 38 := tally_back (s:=38) (k:=37) b (by decide)
  by_contra! too
  by_cases high : 20≤tally b 0 38
  · by_cases top : 21≤tally b 0 38
    · exact h21 b free top (by omega)
    · exact h20 b free high (by omega)
  · by_cases top : 21≤tally b 38 38
    · apply h21 _ rev
      · rw [a]; exact top
      · rw [c]; omega
    · apply h20 _ rev
      · rw [a]; omega
      · rw [c]; omega

theorem free_from_set {N : ℕ} {X : Finset ℕ} (h : (X : Set ℕ).IsAPOfLengthFree 4) :
    FourFree (fun i => decide (i+1∈X)) N := by
  intro a d hd _ hits
  obtain ⟨p,q,r,s⟩ := hits
  simp only [decide_eq_true_eq] at p q r s
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide : 1<4) h
  refine ⟨a+1,d,hd,?_⟩
  intro i hi
  change a+1+i*d ∈ X
  interval_cases i
  · simpa using p
  · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using q
  · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r
  · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using s

theorem tally_card {N : ℕ} {X : Finset ℕ} (sub : X⊆Icc 1 N) :
    tally (fun i => decide (i+1∈X)) 0 N=X.card := by
  let V := (range N).filter (fun i => i+1∈X)
  have image_eq : V.image Nat.succ=X := by
    ext j
    cases j with
    | zero =>
      have no : 0∉X := fun z => by have := (mem_Icc.mp (sub z)).1; omega
      simp [V,no]
    | succ k =>
      constructor
      · intro h
        obtain ⟨i,kept,eq⟩ := mem_image.mp h
        exact (Nat.succ.inj eq) ▸ (mem_filter.mp kept).2
      · intro h
        exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp (sub h)).2; omega),h⟩,rfl⟩
  have card := congrArg Finset.card image_eq
  rw [Finset.card_image_of_injective _ Nat.succ_injective] at card
  rw [←card,Finset.card_eq_sum_ones]
  simp [tally,V,Finset.sum_filter]

theorem max_from_window (h : ∀b,FourFree b 76 → tally b 0 76≤38) : r 4 76 ≤38 := by
  apply csSup_le'
  rintro _ ⟨X,inside,free,rfl⟩
  have estimate := h _ (free_from_set free)
  rwa [tally_card inside] at estimate
end FolkGeometry
