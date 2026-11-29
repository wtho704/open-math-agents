import GridTwoRows
import GridQuadratic
import GridBoxes

/-! Finite searches for the two Laplacian bounds and the exact checkerboard reduction. -/
namespace GridCensus
open GridProfile OMA.S_oeis_a395110

def neighborSum (f : Field) (i j : ℕ) : ℤ := f (i-1,j)+f (i+1,j)+f (i,j-1)+f (i,j+1)
def ceilingAverage (f : Field) (i j : ℕ) : ℤ := (neighborSum f i j+3)/4

theorem lap_three_iff (f : Field) (i j : ℕ) :
    (0 ≤ lap f i j ∧ lap f i j ≤ 3) ↔ f (i,j)=ceilingAverage f i j := by
  dsimp [lap,ceilingAverage,neighborSum]; omega

theorem lap_two_iff (f : Field) (i j : ℕ) :
    (0 ≤ lap f i j ∧ lap f i j ≤ 2) ↔
    f (i,j)=ceilingAverage f i j ∧ neighborSum f i j%4≠1 := by
  dsimp [lap,ceilingAverage,neighborSum]; omega

def black (i j : ℕ) := (i+j)%2=0
instance (i j : ℕ) : Decidable (black i j) := inferInstanceAs (Decidable ((i+j)%2=0))
def keep (f : Field) (p : ℕ × ℕ) : ℤ := if black p.1 p.2 then f p else 0

def fill (h w : ℕ) (b : Field) (p : ℕ × ℕ) : ℤ :=
  if inside h w p.1 p.2 then (if black p.1 p.2 then b p else ceilingAverage b p.1 p.2) else 0

theorem white_neighbors {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (white : ¬black i j) :
    black (i-1) j ∧ black (i+1) j ∧ black i (j-1) ∧ black i (j+1) := by
  dsimp [black] at *; omega

theorem reconstruct {h w K : ℕ} {f : Field} (v : rectK h w K f) (small : K ≤ 3) :
    fill h w (keep f)=f := by
  funext ⟨i,j⟩; by_cases site : inside h w i j
  · dsimp only [fill]; rw [if_pos site]
    by_cases b : black i j
    · simp [b,keep]
    · rw [if_neg b]; obtain ⟨l,r,d,u⟩ := white_neighbors site.1 site.2.2.1 b
      have a := v.2 i j site
      have z := (lap_three_iff f i j).mp (by omega)
      simpa [keep,ceilingAverage,neighborSum,l,r,d,u] using z.symm
  · simp [fill,site,v.1 _ _ site]

structure BlackTest (h w : ℕ) (b : Field) : Prop where
  support : ∀ i j, ¬(inside h w i j ∧ black i j) → b (i,j)=0
  fixed : ∀ i j, inside h w i j → black i j → b (i,j)=ceilingAverage (fill h w b) i j

theorem keep_fill {h w : ℕ} {b : Field}
    (supp : ∀ i j, ¬(inside h w i j ∧ black i j) → b (i,j)=0) :
    keep (fill h w b)=b := by
  funext ⟨i,j⟩
  by_cases a : inside h w i j <;> by_cases c : black i j <;> first
    | simp [keep,fill,a,c,supp i j (by tauto)]
    | simp [keep,fill,a,c]

theorem test_sound {h w : ℕ} {b : Field} (ok : BlackTest h w b) : rectK h w 3 (fill h w b) := by
  refine ⟨fun i j off => by simp [fill,off],?_⟩
  intro i j site; apply (lap_three_iff ..).mpr
  by_cases c : black i j
  · simpa only [fill,if_pos site,if_pos c] using ok.fixed i j site c
  · obtain ⟨l,r,d,u⟩ := white_neighbors site.1 site.2.2.1 c
    have neighbor (x y : ℕ) (good : black x y) : fill h w b (x,y)=b (x,y) := by
      by_cases s : inside h w x y
      · simp [fill,s,good]
      · simp [fill,s,ok.support x y (by tauto)]
    change (if inside h w i j then (if black i j then b (i,j) else ceilingAverage b i j) else 0)=_
    rw [if_pos site,if_neg c]
    simp only [ceilingAverage,neighborSum,neighbor _ _ l,neighbor _ _ r,neighbor _ _ d,neighbor _ _ u]

theorem test_complete {h w : ℕ} {f : Field} (v : rectK h w 3 f) : BlackTest h w (keep f) := by
  refine ⟨?_,?_⟩
  · intro i j bad; by_cases c : black i j
    · have no : ¬inside h w i j := by tauto
      simp [keep,c,v.1 _ _ no]
    · simp [keep,c]
  · intro i j site c
    rw [reconstruct v (by decide)]
    simpa [keep,c] using (lap_three_iff ..).mp (v.2 i j site)

def checkerboard_equiv (h w : ℕ) :
    {f : Field // rectK h w 3 f} ≃ {b : Field // BlackTest h w b} where
  toFun f := ⟨keep f.val,test_complete f.property⟩
  invFun b := ⟨fill h w b.val,test_sound b.property⟩
  left_inv f := Subtype.ext (reconstruct f.property (by decide))
  right_inv b := Subtype.ext (keep_fill b.property.support)

/-- A strictly larger supersolution bounds the ceiling-three fixed-point search. -/
theorem census_bounds {h w : ℕ} {f : Field} (v : rectK h w 3 f) (i j : ℕ)
    (ih : i ≤ h+1) (jh : j ≤ w+1) : 0 ≤ f (i,j) ∧ f (i,j) ≤ 2*wall h i := by
  constructor
  · have max := maximum h w (-f) (by intro x y _ _ off; simp [v.1 _ _ off])
      (by intro x y site; have := (v.2 _ _ site).1; dsimp [lap] at *; omega) i j ih jh
    simpa using max
  · have max := maximum h w (fun p => f p-2*wall h p.1) (by
        intro x y bound _ off
        have z : (x:ℤ) ≤ (h:ℤ)+1 := by exact_mod_cast bound
        have p : 0 ≤ wall h x := mul_nonneg (Nat.cast_nonneg _) (by omega)
        simp only [v.1 _ _ off]; omega)
      (by
        intro x y site
        have q := (v.2 _ _ site).2
        have wallEq := wall_lap (h:=h) (i:=x) (by have := site.1; omega)
        dsimp [lap] at q ⊢; linarith) i j ih jh
    dsimp at max; omega

noncomputable def threshold (h : ℕ) := min (2*budget h+3) (2*(h/2*(h+1))+3)

theorem finite_width_test (h : ℕ)
    (tested : ∀ w, h ≤ w → w ≤ threshold h → Nat.card {f : Field // rectvalid h w f}=2^(h/2))
    (at_cut : h ≤ threshold h) : ∀ w, h ≤ w → Nat.card {f : Field // rectvalid h w f}=2^(h/2) := by
  intro w hw
  by_cases small : w ≤ threshold h
  · exact tested w hw small
  have k := tested (threshold h) at_cut le_rfl
  dsimp only [threshold] at small k
  by_cases e : 2*budget h+3 ≤ 2*(h/2*(h+1))+3
  · rw [min_eq_left e] at small k
    exact (stabilized_count h w (by omega)).trans k
  · rw [min_eq_right (by omega : 2*(h/2*(h+1))+3 ≤ 2*budget h+3)] at small k
    exact (quadratic_stabilization h w (by omega)).trans k

end GridCensus
#print axioms GridCensus.lap_two_iff
#print axioms GridCensus.checkerboard_equiv
#print axioms GridCensus.census_bounds
#print axioms GridCensus.finite_width_test
