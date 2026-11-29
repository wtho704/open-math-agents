import GridEdge

/-! Removing a constant boundary layer, and the classification up to height two. -/
namespace GridProfile
open OMA.S_oeis_a395110

noncomputable def liftLayer (h w : ℕ) (g : Field) (p : ℕ × ℕ) : ℤ := by
  classical exact if inside h w p.1 p.2 then 1+g (p.1-1,p.2-1) else 0

noncomputable def pyramid : ℕ → ℕ → ℕ → Field
  | 0,_,_ => fun _ => 0
  | k+1,h,w => liftLayer h w (pyramid k (h-2) (w-2))

noncomputable def frame (h w : ℕ) (p : ℕ × ℕ) : ℤ := by
  classical exact if inside h w p.1 p.2 then 1+(if core h p.1 then 1 else 0)+(if core w p.2 then 1 else 0) else 0

def OneRim (h w : ℕ) (f : Field) := ∀ i j, inside h w i j → side h i ∨ side w j → f (i,j)=1

theorem side_or_core {s i : ℕ} (lo : 1 ≤ i) (hi : i ≤ s) : side s i ∨ core s i := by
  dsimp [side,core]; omega

theorem core_not_side {s i : ℕ} (c : core s i) : ¬side s i := by
  rcases c with ⟨a,b⟩; dsimp [side]; omega

noncomputable def peel (h w : ℕ) (f : Field) (p : ℕ × ℕ) : ℤ := by
  classical exact if inside (h-2) (w-2) p.1 p.2 then f (p.1+1,p.2+1)-1 else 0

theorem peel_value {h w : ℕ} {f : Field} (hh : 2 ≤ h) (ww : 2 ≤ w) (rim : OneRim h w f)
    {x y : ℕ} (xh : x ≤ h-1) (yh : y ≤ w-1) : peel h w f (x,y)=f (x+1,y+1)-1 := by
  classical
  by_cases ok : inside (h-2) (w-2) x y
  · simp [peel,ok]
  · have inner : inside h w (x+1) (y+1) := by dsimp [inside]; omega
    have edge : side h (x+1) ∨ side w (y+1) := by dsimp [inside] at ok; dsimp [side]; omega
    simp [peel,ok,rim _ _ inner edge]

theorem peel_valid {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h) (ww : 2 ≤ w)
    (rim : OneRim h w f) : rectvalid (h-2) (w-2) (peel h w f) := by
  classical
  constructor
  · intro x y bad; simp [peel,bad]
  · intro x y ⟨xl,xh,yl,yh⟩
    have L := v.2 (x+1) (y+1) ⟨by omega,by omega,by omega,by omega⟩
    unfold lap at L ⊢
    rw [peel_value hh ww rim (by omega) (by omega),peel_value hh ww rim (by omega) (by omega),
      peel_value hh ww rim (by omega) (by omega),peel_value hh ww rim (by omega) (by omega),
      peel_value hh ww rim (by omega) (by omega)]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x),Nat.sub_add_cancel (by omega : 1 ≤ y)]
    simp only [Nat.add_sub_cancel] at L; omega

theorem unpeel {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h) (ww : 2 ≤ w)
    (rim : OneRim h w f) : f=liftLayer h w (peel h w f) := by
  classical
  funext ⟨i,j⟩
  by_cases ok : inside h w i j
  · obtain ⟨il,ih,jl,jh⟩ := ok
    have hv := peel_value hh ww rim (x:=i-1) (y:=j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel il,Nat.sub_add_cancel jl] at hv
    simp [liftLayer,show inside h w i j from ⟨il,ih,jl,jh⟩,hv]
  · simp [liftLayer,ok,v.1 i j ok]

theorem peel_cap {h w : ℕ} {f : Field} (cap : Ceiling 3 f) : Ceiling 2 (peel h w f) := by
  classical
  intro i j; have := cap (i+1) (j+1); dsimp [peel]; split <;> omega

theorem peel_positive {h w : ℕ} {f : Field} (hh : 2 ≤ h) (ww : 2 ≤ w) (c : CoreTwo h w f) :
    Positive (h-2) (w-2) (peel h w f) := by
  classical
  intro i j ok
  simp only [peel,if_pos ok]
  obtain ⟨il,ih,jl,jh⟩ := ok
  have z := c (i+1) (j+1) (by dsimp [core]; omega) (by dsimp [core]; omega)
  omega

theorem edge_cap_two {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h) (cap : Ceiling 2 f)
    {i : ℕ} (s : side h i) (j : ℕ) (jw : j ≤ w) : f (i,j) ≤ 1 := by
  induction j with
  | zero => rw [v.1 i 0 (by simp [inside])]; omega
  | succ j ih =>
    have old := ih (by omega)
    have iR := side_range (by omega) s
    have lp := (v.2 i (j+1) ⟨iR.1,iR.2,by omega,jw⟩).2
    rw [side_lap v hh s,Nat.add_sub_cancel] at lp
    have t₁ := cap (inward h i) (j+1)
    have t₂ := cap i (j+1+1)
    omega

theorem const_one {h w : ℕ} {f : Field} (v : rectvalid h w f)
    (o : ∀ i j, inside h w i j → f (i,j)=1) : f=pyramid 1 h w := by
  funext ⟨i,j⟩
  by_cases ok : inside h w i j
  · simp [pyramid,liftLayer,ok,o i j ok]
  · simp [pyramid,liftLayer,ok,v.1 i j ok]

theorem bounded_two {h w : ℕ} {f : Field} (v : rectvalid h w f) (hh : 2 ≤ h) (ww : 2 ≤ w)
    (p : Positive h w f) (cap : Ceiling 2 f) : f=pyramid 1 h w ∨ f=pyramid 2 h w := by
  classical
  have edge : OneRim h w f := by
    intro i j ok s
    have pos := p i j ok
    rcases s with a|b
    · have l := edge_cap_two v hh cap a j ok.2.2.2; omega
    · have l := edge_cap_two (turn_valid v) ww cap.turn b i ok.2.1
      dsimp only [turn] at l; omega
  by_cases one : f (2,2)=1
  · left; apply const_one v
    intro i j ok
    rcases side_or_core ok.1 ok.2.1 with s|c
    · exact edge i j ok (Or.inl s)
    rcases side_or_core ok.2.2.1 ok.2.2.2 with t|d
    · exact edge i j ok (Or.inr t)
    exact (core_one v p c d).mpr one
  · right
    have eq : peel h w f=pyramid 1 (h-2) (w-2) := by
      apply const_one (peel_valid v hh ww edge)
      intro i j ok
      obtain ⟨il,ih,jl,jh⟩ := ok
      have ci : core h (i+1) := ⟨by omega,by omega⟩
      have cj : core w (j+1) := ⟨by omega,by omega⟩
      have v₁ := p (i+1) (j+1) ⟨by omega,by omega,by omega,by omega⟩
      have v₂ := cap (i+1) (j+1)
      have ne := mt (core_one v p ci cj).mp one
      rw [peel_value hh ww edge (by omega) (by omega)]
      omega
    rw [unpeel v hh ww edge,eq]; rfl

end GridProfile
#print axioms GridProfile.bounded_two
