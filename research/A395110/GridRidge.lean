import GridExact

/-! Sharp universal bounds from the leftmost row maximum. -/
namespace GridProfile
open OMA.S_oeis_a395110 Finset

noncomputable def rowMax (w : ℕ) (f : ℕ × ℕ → ℤ) (i : ℕ) : ℤ :=
  (range (w+2)).sup' (by simp) (fun j => f (i,j))

theorem le_rowMax {w j : ℕ} (f : ℕ × ℕ → ℤ) (i : ℕ) (hj : j ≤ w+1) :
    f (i,j) ≤ rowMax w f i := le_sup' (fun k => f (i,k)) (show j ∈ range (w+2) from mem_range.mpr (by omega))

theorem row_realized (w : ℕ) (f : ℕ × ℕ → ℤ) (i : ℕ) :
    ∃ j ≤ w+1, f (i,j)=rowMax w f i := by
  obtain ⟨j,jmem,top⟩ := exists_max_image (range (w+2)) (fun j => f (i,j)) (by simp)
  have jhi := mem_range.mp jmem
  exact ⟨j,by omega,le_antisymm (le_rowMax f i (by omega)) (sup'_le _ _ top)⟩

theorem row_curvature {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (i : ℕ) (il : 1 ≤ i) (ih : i ≤ h) :
    2*rowMax w f i-rowMax w f (i-1)-rowMax w f (i+1) ≤ 1 := by
  let M := rowMax w f
  have non (a : ℕ) : 0 ≤ M a := by
    have le := le_rowMax (w:=w) f a (j:=0) (by omega)
    rw [v.1 a 0 (by simp [inside])] at le; exact le
  by_cases z : M i=0
  · have := non (i-1); have := non (i+1)
    change 2*M i-M (i-1)-M (i+1) ≤ 1; omega
  obtain ⟨k,kh,kt⟩ := row_realized w f i
  let S := (range (w+2)).filter fun j => f (i,j)=M i
  obtain ⟨j,js,first⟩ := exists_min_image S id ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),kt⟩⟩
  obtain ⟨jR,eq⟩ := mem_filter.mp js
  have jhi := mem_range.mp jR
  have interior : inside h w i j := by
    by_contra bad; have := v.1 i j bad; omega
  have jl := interior.2.2.1; have ju := interior.2.2.2
  have prev := le_rowMax (w:=w) f i (j:=j-1) (by omega)
  have strict : f (i,j-1) < M i := by
    by_contra! bad
    have e := le_antisymm prev bad
    have q := first (j-1) (mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩)
    change j ≤ j-1 at q; omega
  have nx := le_rowMax (w:=w) f i (j:=j+1) (by omega)
  have l := le_rowMax (w:=w) f (i-1) (j:=j) (by omega)
  have r := le_rowMax (w:=w) f (i+1) (j:=j) (by omega)
  have q := (v.2 i j interior).2
  dsimp only [M] at eq strict
  unfold lap at q; omega

theorem single_exception (h c : ℕ) (a : ℕ → ℤ) (start : a 0=0) (finish : a (h+1)=0)
    (step : ∀ i, 1 ≤ i → i ≤ h → 2*a i-a (i-1)-a (i+1) ≤ if i=c then 1 else 0) :
    ∀ t ≤ h+1, a t ≤ 0 := by
  let I := range (h+2)
  obtain ⟨q,qmem,top⟩ := exists_max_image I a (by simp [I])
  have upper (j : ℕ) (hj : j ≤ h+1) : a j ≤ a q := top j (mem_range.mpr (by omega))
  suffices a q ≤ 0 from fun t tH => (upper t tH).trans this
  by_contra! pos
  let S := I.filter fun j => a j=a q
  have non : S.Nonempty := ⟨q,mem_filter.mpr ⟨qmem,rfl⟩⟩
  obtain ⟨l,lS,left⟩ := exists_min_image S id non
  obtain ⟨r,rS,right⟩ := exists_max_image S id non
  have inside_top (j : ℕ) (hj : j ∈ S) : (1 ≤ j ∧ j ≤ h) ∧ a j=a q := by
    obtain ⟨inI,eq⟩ := mem_filter.mp hj
    have jH := mem_range.mp inI
    have nz : j≠0 := by
      intro at_zero
      rw [at_zero,start] at eq
      omega
    have ne : j≠h+1 := by
      intro at_end
      rw [at_end,finish] at eq
      omega
    exact ⟨⟨by omega,by omega⟩,eq⟩
  obtain ⟨⟨ll,lh⟩,le⟩ := inside_top l lS
  obtain ⟨⟨rl,rh⟩,re⟩ := inside_top r rS
  have sL : a (l-1)<a q := by
    have weak := upper (l-1) (by omega)
    by_contra! bad
    have z := left (l-1) (mem_filter.mpr ⟨mem_range.mpr (by omega),le_antisymm weak bad⟩)
    change l ≤ l-1 at z; omega
  have sR : a (r+1)<a q := by
    have weak := upper (r+1) (by omega)
    by_contra! bad
    have z := right (r+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),le_antisymm weak bad⟩)
    change r+1 ≤ r at z; omega
  have ul := upper (l+1) (by omega); have ur := upper (r-1) (by omega)
  have dl := step l ll lh; have dr := step r rl rh
  have lc : l=c := by by_contra z; rw [if_neg z] at dl; omega
  have rc : r=c := by by_contra z; rw [if_neg z] at dr; omega
  subst l; subst r; rw [if_pos rfl] at dl; omega

def ridge (h i : ℕ) : ℤ :=
  profile (h/2) (fun _ => true) (depth h i) (h/2)

theorem ridge_end (h : ℕ) : ridge h 0=0 ∧ ridge h (h+1)=0 := by
  have g := profile_good (h/2) (fun _ => true)
  have z : depth h (h+1)=0 := by simp [depth]
  simp [ridge,z,depth,g.base]

theorem ridge_curvature {h i : ℕ} (lo : 1 ≤ i) (hi : i ≤ h) :
   2*ridge h i-ridge h (i-1)-ridge h (i+1) =
     if i ≤ h/2 ∨ h+1-i ≤ h/2 then 1 else 0 := by
  let m := h/2
  let f := profile m (fun _ => true)
  have g : Good m f := profile_good .. 
  have on (x : ℕ) (xp : 1 ≤ x) (xm : x ≤ m) :
      2*f x m-f (x-1) m-f (min (x+1) m) m=1 := by
    rw [clamp_arg g (x+1) m m le_rfl]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    have curv := profile_bits m (fun _ => true) t (by omega)
    simpa [f,bend] using curv
  change 2*f (depth h i) m - f (depth h (i-1)) m - f (depth h (i+1)) m = _
  by_cases left : i ≤ m
  · rw [if_pos (Or.inl left)]
    have a : depth h i=i := by dsimp [depth,m] at *; omega
    have b : depth h (i-1)=i-1 := by dsimp [depth,m] at *; omega
    have c : depth h (i+1)=min (i+1) m := by dsimp [depth,m] at *; omega
    rw [a,b,c]; exact on i lo left
  · let x := h+1-i
    by_cases right : x ≤ m
    · rw [if_pos (Or.inr right)]
      have a : depth h i=x := by dsimp [depth,x,m] at *; omega
      have b : depth h (i-1)=min (x+1) m := by dsimp [depth,x,m] at *; omega
      have c : depth h (i+1)=x-1 := by dsimp [depth,x,m] at *; omega
      rw [a,b,c]; have good := on x (by dsimp [x]; omega) right; omega
    · rw [if_neg (not_or_intro left right)]
      have a : depth h i=m := by dsimp [depth,x,m] at *; omega
      have b : depth h (i-1)=m := by dsimp [depth,x,m] at *; omega
      have c : depth h (i+1)=m := by dsimp [depth,x,m] at *; omega
      rw [a,b,c]; omega

theorem sharp_row_bound {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (i j : ℕ) (ih : i ≤ h+1) (jh : j ≤ w+1) : f (i,j) ≤ ridge h i := by
  let M := rowMax w f
  have edge (i : ℕ) (outside : i=0 ∨ i=h+1) : M i=0 := by
    obtain ⟨k,kh,eq⟩ := row_realized w f i
    exact eq.symm.trans (v.1 i k (by rcases outside with hh|hh <;> dsimp [inside] <;> omega))
  have non := single_exception h (h/2+1) (fun k => M k-ridge h k)
    (by rw [edge 0 (Or.inl rfl),(ridge_end h).1]; omega)
    (by rw [edge (h+1) (Or.inr rfl),(ridge_end h).2]; omega) (by
      intro k kl ku
      have cap := row_curvature v k kl ku
      change 2*M k-M (k-1)-M (k+1) ≤ 1 at cap
      have rr := ridge_curvature kl ku
      split at rr <;> split <;> omega) i ih
  have u := le_rowMax f i jh
  change f (i,j) ≤ M i at u
  change M i-ridge h i ≤ 0 at non; omega

end GridProfile
#print axioms GridProfile.row_curvature
#print axioms GridProfile.sharp_row_bound
