import GridExact

/-! The complete interpolation also works on every rectangle. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem wider {m t : ℕ} {f : Plane} (g : Good m f) (mt : m ≤ t) : Good t f := by
  refine ⟨g.sym,g.base,?_,g.conv,g.seam⟩
  intro i j hi
  exact (g.flat i j (mt.trans hi)).trans (g.flat t j mt).symm

def rectMake (h w : ℕ) (b : Fin (min h w / 2) → Bool) (p : ℕ × ℕ) : ℤ :=
  profile (min h w / 2) b (depth h p.1) (depth w p.2)

theorem rectMake_valid (h w : ℕ) (b : Fin (min h w / 2) → Bool) :
    rectvalid h w (rectMake h w b) := by
  let f := profile (min h w / 2) b
  have g : Good (min h w / 2) f := profile_good .. 
  constructor
  · intro i j outside
    have h : depth h i=0 ∨ depth w j=0 := by dsimp [inside] at outside; dsimp [depth]; omega
    change f (depth _ i) (depth _ j)=0
    rcases h with hh|hh
    · rw [hh,g.base]
    · rw [hh,g.sym,g.base]
  · intro i j hI
    obtain ⟨il,ih,jl,jh⟩ := hI
    have hx := direction (wider g (show min h w / 2 ≤ h/2 by omega)) (depth w j) il ih
    have hy := direction (wider g (show min h w / 2 ≤ w/2 by omega)) (depth h i) jl jh
    rw [g.sym (depth w j) (depth h i),g.sym (depth w (j-1)) _,g.sym (depth w (j+1)) _] at hy
    dsimp only [rectMake,lap]
    change 0 ≤ 4*f (depth h i) (depth w j)-_ -_ -_ -_ ∧
      4*f (depth h i) (depth w j)-_ -_ -_ -_ ≤ 2
    unfold bit at hx hy; dsimp only [f] at hx hy ⊢; omega

theorem middle_row {h w : ℕ} (hw : h ≤ w) (b : Fin (min h w/2) → Bool) (i : ℕ) :
    rectMake h w b (i,w/2)=profile (min h w/2) b (depth h i) (min h w/2) := by
  have sw : depth w (w/2)=w/2 := by dsimp [depth]; omega
  dsimp only [rectMake]
  rw [sw]
  exact flat_y (profile_good ..) _ _ (by omega)

theorem allrow_nonneg (m i : ℕ) : 0 ≤ profile m (fun _ => true) i m := by
  rw [row_sum]
  apply Finset.sum_nonneg; intro j _; simp <;> omega

theorem allrow_last (m i : ℕ) : ((min i m:ℕ):ℤ) ≤ profile m (fun _ => true) i m := by
  cases m with
  | zero => simp [profile]
  | succ m =>
    rw [profile_row]; simp only [if_true]
    have := allrow_nonneg m i; omega

theorem fills_interval (m i : ℕ) (v : ℤ) (non : 0 ≤ v)
    (hi : v ≤ profile m (fun _ => true) i m) :
    ∃ b : Fin m → Bool, profile m b i m=v := by
  induction m generalizing v with
  | zero =>
    have z : v=0 := by simp only [profile] at hi; omega
    exact ⟨fun _ => false,by simp [profile,z]⟩
  | succ m ih =>
    let a := profile m (fun _ => true) i m
    let t : ℤ := ((min i (m+1):ℕ):ℤ)
    have H := allrow_last m i
    have coin : t ≤ a+1 := by
      have z : min i (m+1) ≤ min i m + 1 := by omega
      have zInt : ((min i (m+1):ℕ):ℤ) ≤ (min i m:ℕ)+1 := by exact_mod_cast z
      dsimp [t,a]; omega
    rw [profile_row] at hi
    simp only [if_true] at hi
    change v ≤ a+t at hi
    let last (word : Fin m → Bool) (flag : Bool) : Fin (m+1) → Bool := Fin.lastCases flag word
    have put (b : Fin m → Bool) (flag : Bool) : profile (m+1) (last b flag) i (m+1) =
        profile m b i m + if flag then t else 0 := by
      simp [profile_row,last,t,Fin.lastCases_last,Fin.lastCases_castSucc]
    by_cases small : v ≤ a
    · obtain ⟨b,eq⟩ := ih v non small
      exact ⟨last b false,by rw [put,eq]; simp⟩
    · obtain ⟨b,eq⟩ := ih (v-t) (by omega) (by omega)
      exact ⟨last b true,by rw [put,eq]; simp⟩

theorem rect_injective (h w : ℕ) : Function.Injective (rectMake h w) := by
  intro b c eq
  let m := min h w / 2
  have at_site (k : ℕ) (hk : k ≤ m) : profile m b k m = profile m c k m := by
    have sh (n : ℕ) (q : ℕ) (hq : q ≤ n/2) : depth n q=q := by dsimp [depth]; omega
    have e := congrFun eq (k,m)
    change profile m b (depth h k) (depth w m)=profile m c (depth h k) (depth w m) at e
    rwa [sh h k (by dsimp [m] at *; omega),sh w m (by dsimp [m]; omega)] at e
  funext i
  have hi : i.val < m := i.isLt
  have e (j : ℕ) : profile m b j m=profile m c j m := by
    rw [←clamp_arg (profile_good m b) j m m le_rfl,←clamp_arg (profile_good m c) j m m le_rfl]
    exact at_site _ (min_le_right ..)
  have s := profile_bits m b i.val hi
  have t := profile_bits m c i.val hi
  simp only [bend,e] at s
  simp only [bend] at t
  cases hb : b i <;> cases hc : c i <;> simp_all

theorem rect_count_lower (h w : ℕ) :
    2^(min h w/2) ≤ Nat.card {f : ℕ × ℕ → ℤ // rectvalid h w f} := by
  letI := finite_rect h w
  let make (b : Fin (min h w/2) → Bool) : {f : ℕ × ℕ → ℤ // rectvalid h w f} :=
    ⟨rectMake h w b,rectMake_valid ..⟩
  have inj : Function.Injective make := fun _ _ eq => rect_injective h w (congrArg Subtype.val eq)
  simpa using Nat.card_le_card_of_injective make inj

end GridProfile
#print axioms GridProfile.rect_count_lower
#print axioms GridProfile.fills_interval
