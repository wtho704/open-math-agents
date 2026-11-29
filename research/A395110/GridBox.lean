import GridBound

/-! Connectivity of minimum level sets on an inner rectangle. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem walk_iff (L R : ℕ) (P : ℕ → Prop)
    (step : ∀ i, L ≤ i → i < R → (P (i+1) ↔ P i)) (k : ℕ) (kl : L ≤ k) (kr : k ≤ R) :
    P k ↔ P L := by
  induction k with
  | zero =>
    have eq : L=0 := by omega
    rw [eq]
  | succ k ih =>
    by_cases eq : k+1=L
    · rw [eq]
    · exact (step k (by omega) (by omega)).trans (ih (by omega) (by omega))

theorem contact {f : ℕ × ℕ → ℤ} {a : ℤ} {i j : ℕ} (center : f (i,j)=a)
    (low : 0 ≤ lap f i j) (l : a ≤ f (i-1,j)) (r : a ≤ f (i+1,j))
    (d : a ≤ f (i,j-1)) (u : a ≤ f (i,j+1)) :
    f (i-1,j)=a ∧ f (i+1,j)=a ∧ f (i,j-1)=a ∧ f (i,j+1)=a := by
  unfold lap at low; omega

theorem box_contact (L R B T : ℕ) (f : ℕ × ℕ → ℤ) (a : ℤ)
    (step : ∀ x y, L ≤ x → x ≤ R → B ≤ y → y ≤ T → f (x,y)=a →
      f (x-1,y)=a ∧ f (x+1,y)=a ∧ f (x,y-1)=a ∧ f (x,y+1)=a)
    {x y : ℕ} (xl : L ≤ x) (xr : x ≤ R) (yb : B ≤ y) (yt : y ≤ T) :
    f (x,y)=a ↔ f (L,B)=a := by
  have hx := walk_iff L R (fun i => f (i,y)=a) (by
    intro i li ir
    constructor
    · intro q
      simpa using (step (i+1) y (by omega) (by omega) yb yt q).1
    · intro q; exact (step i y li (by omega) yb yt q).2.1) x xl xr
  have hy := walk_iff B T (fun j => f (L,j)=a) (by
    intro j bj jt
    constructor
    · intro q
      simpa using (step L (j+1) le_rfl (by omega) (by omega) (by omega) q).2.2.1
    · intro q; exact (step L j le_rfl (by omega) bj (by omega) q).2.2.2) y yb yt
  exact hx.trans hy

theorem everywhere_nonnegative {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (i j : ℕ) : 0 ≤ f (i,j) := by
  by_cases ok : inside h w i j
  · exact (rect_bounds v i j (by have := ok.2.1; omega) (by have := ok.2.2.2; omega)).1
  · rw [v.1 i j ok]

theorem zero_or_positive {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f) :
    f=(fun _ => 0) ∨ (∀ i j, inside h w i j → 1 ≤ f (i,j)) := by
  have rule (x y : ℕ) (ok : inside h w x y) : f (x,y)=0 ↔ f (1,1)=0 :=
    box_contact 1 h 1 w f 0 (fun i j il ih jl jh eq =>
      contact eq (v.2 i j ⟨il,ih,jl,jh⟩).1 (everywhere_nonnegative v ..)
        (everywhere_nonnegative v ..) (everywhere_nonnegative v ..) (everywhere_nonnegative v ..))
      ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  by_cases z : f (1,1)=0
  · left; funext ⟨i,j⟩; by_cases hv : inside h w i j
    · exact (rule i j hv).mpr z
    · exact v.1 i j hv
  · right; intro i j ok
    have a := everywhere_nonnegative v i j
    have n := mt (rule i j ok).mp z
    omega

def core (s k : ℕ) : Prop := 2 ≤ k ∧ k < s
def side (s k : ℕ) : Prop := k=1 ∨ k=s
def inward (s k : ℕ) := if k=1 then 2 else s-1

theorem core_contact {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (a : ℤ) (near : ∀ x y, core h x → core w y →
      a ≤ f (x-1,y) ∧ a ≤ f (x+1,y) ∧ a ≤ f (x,y-1) ∧ a ≤ f (x,y+1))
    {i j : ℕ} (ci : core h i) (cj : core w j) : f (i,j)=a ↔ f (2,2)=a :=
  box_contact 2 (h-1) 2 (w-1) f a (by
    intro x y xl xh yl yh eq
    have cx : core h x := ⟨xl,by omega⟩
    have cy : core w y := ⟨yl,by omega⟩
    obtain ⟨l,r,d,u⟩ := near x y cx cy
    exact contact eq (v.2 x y ⟨by omega,by omega,by omega,by omega⟩).1 l r d u)
    ci.1 (by have := ci.2; omega) cj.1 (by have := cj.2; omega)

theorem core_one {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (pos : ∀ i j, inside h w i j → 1 ≤ f (i,j)) {i j : ℕ} (ci : core h i) (cj : core w j) :
    f (i,j)=1 ↔ f (2,2)=1 := by
  apply core_contact v 1 _ ci cj
  intro x y ⟨xl,xh⟩ ⟨yl,yh⟩
  exact ⟨pos _ _ (by dsimp [inside]; omega),pos _ _ (by dsimp [inside]; omega),
         pos _ _ (by dsimp [inside]; omega),pos _ _ (by dsimp [inside]; omega)⟩

end GridProfile
#print axioms GridProfile.zero_or_positive
