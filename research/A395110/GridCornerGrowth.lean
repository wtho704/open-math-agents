import GridCensus
import GridGraph

/-! The corner of the maximal ceiling-three field is unbounded. -/
namespace GridCorner
open GridProfile OMA.S_oeis_a395110

structure Sub (h w : ℕ) (f : Field) : Prop where
  off : ∀ i j, ¬inside h w i j → f (i,j)=0
  cap : ∀ i j, inside h w i j → lap f i j ≤ 3

theorem sub_bound {h w : ℕ} {f : Field} (s : Sub h w f) (i j : ℕ) :
    f (i,j) ≤ if inside h w i j then 2*wall h i else 0 := by
  by_cases site : inside h w i j
  · rw [if_pos site]
    have max := maximum h w (fun p => f p-2*wall h p.1) (by
        intro x y bound _ off
        have z : (x:ℤ) ≤ (h:ℤ)+1 := by exact_mod_cast bound
        have p : 0 ≤ wall h x := mul_nonneg (Nat.cast_nonneg _) (by omega)
        simp only [s.off _ _ off]; omega)
      (by
        intro x y xi
        have q := s.cap _ _ xi
        have eq := wall_lap (h:=h) (i:=x) (by have := xi.1; omega)
        dsimp only [lap] at q ⊢; linarith) i j (by have := site.2.1; omega) (by have := site.2.2.2; omega)
    dsimp at max; omega
  · simp [site,s.off _ _ site]

theorem greatest_field (h w : ℕ) :
    ∃ f : Field, rectK h w 3 f ∧ ∀ g, Sub h w g → ∀ p, g p ≤ f p := by
  classical
  let S := {g : Field // Sub h w g}
  let zero : S := ⟨0,⟨by simp,by simp [lap]⟩⟩
  let _ : Nonempty S := ⟨zero⟩
  choose M hit up using fun p : ℕ × ℕ => GridGraph.extremum (fun g : S => g.val p)
    ⟨_,fun g => sub_bound g.property p.1 p.2⟩
  have dominates (g : Field) (s : Sub h w g) (p : ℕ × ℕ) : g p ≤ M p := up p ⟨g,s⟩
  have off (i j : ℕ) (no : ¬inside h w i j) : M (i,j)=0 := by
    obtain ⟨g,e⟩ := hit (i,j); exact e.symm.trans (g.property.off i j no)
  have caps (i j : ℕ) (site : inside h w i j) : lap M i j ≤ 3 := by
    obtain ⟨g,e⟩ := hit (i,j)
    have cap := g.property.cap i j site
    have l := up (i-1,j) g; have r := up (i+1,j) g; have u := up (i,j-1) g; have d := up (i,j+1) g
    dsimp only [lap] at cap ⊢; omega
  refine ⟨M,⟨off,?_⟩,dominates⟩
  intro i j site; refine ⟨?_,caps i j site⟩
  by_contra! neg
  let b (p : ℕ × ℕ) : ℤ := M p + if p=(i,j) then 1 else 0
  have above (p) : M p ≤ b p := by dsimp [b]; split <;> omega
  have small : Sub h w b := by
    refine ⟨?_,?_⟩
    · intro x y out; have ne : (x,y)≠(i,j) := by rintro e; cases e; exact out site
      simp [b,ne,off x y out]
    · intro x y inb
      have l := above (x-1,y); have r := above (x+1,y); have u := above (x,y-1); have d := above (x,y+1)
      by_cases eq : (x,y)=(i,j)
      · cases eq; have top : b (i,j)=M (i,j)+1 := by simp [b]
        dsimp only [lap] at neg ⊢; omega
      · have top : b (x,y)=M (x,y) := by simp [b,eq]
        have ub := caps x y inb; dsimp only [lap] at ub ⊢; omega
  have contradiction := dominates b small (i,j)
  simp [b] at contradiction

def seed (m : ℕ) (p : ℕ × ℕ) : ℤ := profile m (fun _ => true) (depth (2*m) p.1) (depth (2*m) p.2)

theorem seed_valid (m : ℕ) : rectvalid (2*m) (2*m) (seed m) := by
  have h := rect_of_valid (realize_valid (2*m) (fun _ => true))
  have eq : realize (2*m) (fun _ => true)=seed m := by
    funext p
    exact congrArg (fun k : ℕ => profile k (fun _ => true) (depth (2*m) p.1) (depth (2*m) p.2))
      (show 2*m/2=m by omega)
  rw [←eq]; exact h

theorem all_product (m i j : ℕ) (small : i+j ≤ m+1) :
    profile m (fun _ => true) i j=(i:ℤ)*j := by
  induction m generalizing i j with
  | zero =>
    rcases (show i=0 ∨ j=0 by omega) with rfl|rfl <;> simp [profile]
  | succ m ih =>
    have good := profile_good (m+1) (fun _ => true)
    by_cases z : i=0 ∨ j=0
    · rcases z with rfl|rfl
      · simp [good.base]
      · rw [good.sym,good.base]; simp
    have il : i ≤ m+1 := by omega
    have jl : j ≤ m+1 := by omega
    simp only [profile,if_true,clip,min_eq_left il,min_eq_left jl]
    by_cases ij : i ≤ j
    · rw [left_form _ ij,ih _ _ (by omega),Nat.cast_sub (by omega : 1 ≤ j)]
      push_cast; ring
    · rw [right_form _ (by omega),ih _ _ (by omega),Nat.cast_sub (by omega : 1 ≤ i)]
      push_cast; ring

theorem seed_product {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (sum : i+j ≤ m+1) :
    seed m (i,j)=(i:ℤ)*j := by
  have depth_eq (x : ℕ) (hx : x ≤ m) : depth (2*m) x=x := by dsimp [depth]; omega
  simpa [seed,depth_eq _ hi,depth_eq _ hj] using all_product m i j sum

theorem seed_harmonic {m i j : ℕ} (il : 1 ≤ i) (jl : 1 ≤ j) (small : i+j ≤ m) :
    lap (seed m) i j=0 := by
  dsimp only [lap]
  rw [seed_product (by omega) (by omega) (by omega),
      seed_product (i:=i-1) (j:=j) (by omega) (by omega) (by omega),
      seed_product (i:=i+1) (j:=j) (by omega) (by omega) (by omega),
      seed_product (i:=i) (j:=j-1) (by omega) (by omega) (by omega),
      seed_product (i:=i) (j:=j+1) (by omega) (by omega) (by omega)]
  rw [Nat.cast_sub il,Nat.cast_sub jl]; push_cast; ring

structure Lower (N : ℕ) (f : Field) : Prop where
  off : ∀ i j, ¬inside N N i j → f (i,j)=0
  pos : ∀ p, 0 ≤ f p
  cap : ∀ i j, lap f i j ≤ 2

theorem tower (k : ℕ) : ∃ f : Field, Lower (4^k) f ∧ f (1,1)=(k:ℤ) := by
  induction k with
  | zero => exact ⟨0,⟨by simp,by simp,by simp [lap]⟩,by simp⟩
  | succ k ih =>
    obtain ⟨u,prior,val⟩ := ih
    let N := 4^k
    let m := 2*N
    have pos : 0 < N := by dsimp [N]; positivity
    have size : 4^(k+1)=2*m := by dsimp [m,N]; rw [pow_succ]; ring
    have good := seed_valid m
    let f := u+seed m
    have non (p : ℕ × ℕ) : 0 ≤ f p := add_nonneg (prior.pos p) (everywhere_nonnegative good p.1 p.2)
    have off (i j : ℕ) (out : ¬inside (2*m) (2*m) i j) : f (i,j)=0 := by
      have a : ¬inside N N i j := by dsimp [inside,m] at *; omega
      change u (i,j)+seed m (i,j)=0; rw [prior.off i j a,good.1 i j out]; omega
    rw [size]; refine ⟨f,⟨off,non,?_⟩,?_⟩
    · intro i j
      by_cases outer : inside (2*m) (2*m) i j
      · have split : lap f i j=lap u i j+lap (seed m) i j := by dsimp [f,lap]; ring
        rw [split]
        by_cases inner : inside N N i j
        · rcases inner with ⟨il,iu,jl,ju⟩
          rw [seed_harmonic il jl (by dsimp [m]; omega),add_zero]; exact prior.cap i j
        · have z := prior.off i j inner
          have le : lap u i j ≤ 0 := by
            have l := prior.pos (i-1,j); have r := prior.pos (i+1,j)
            have b := prior.pos (i,j-1); have t := prior.pos (i,j+1); dsimp [lap]; omega
          have q := (good.2 i j outer).2; omega
      · have z := off i j outer
        have l := non (i-1,j); have r := non (i+1,j); have b := non (i,j-1); have t := non (i,j+1)
        dsimp only [lap]; omega
    · change u (1,1)+seed m (1,1)=_
      have one : 1 ≤ m := by dsimp [m]; omega
      rw [val,seed_product one one (by omega)]; push_cast; ring

theorem corner_lower (k n : ℕ) (large : 4^k ≤ n) :
    ∃ f : Field, rectK n n 3 f ∧ (k:ℤ) ≤ f (1,1) := by
  obtain ⟨s,l,e⟩ := tower k
  obtain ⟨f,ok,maximal⟩ := greatest_field n n
  have sub : Sub n n s := ⟨fun i j out => l.off i j (by dsimp [inside] at *; omega),
    fun i j _ => (l.cap i j).trans (by decide)⟩
  exact ⟨f,ok,e ▸ maximal s sub (1,1)⟩

end GridCorner
#print axioms GridCorner.greatest_field
#print axioms GridCorner.corner_lower
