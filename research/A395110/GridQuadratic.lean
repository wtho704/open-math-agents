import GridBudget

/-! A quadratic bound on the distance a longitudinal variation can penetrate. -/
namespace GridProfile
open OMA.S_oeis_a395110

/-- If trimming leaves both extrema of a varying row, its oscillation has
nonpositive horizontal second difference across the rows. -/
theorem retained_osc {h w : ℕ} {f : Field} (v : slab h w f) {a d i : ℕ}
    (il : 1 ≤ i) (iu : i ≤ h) (last : a+d+2 ≤ w)
    (eq : osc f (a+1) d i=osc f a (d+2) i) (pos : 0 < osc f (a+1) d i) :
    2*osc f a (d+2) i ≤ osc f a (d+2) (i-1)+osc f a (d+2) (i+1) := by
  have u := peak_widen f a d i
  have l := peak_widen (-f) a d i
  have np : 0 < osc (-f) (a+1) d i := by simpa [osc,add_comm] using pos
  dsimp only [osc] at eq
  have up := peak_drop f 2 a d i (fun j jl ju => (v.2 i j ⟨il,iu,by omega,by omega⟩).2)
    (by omega) (peak_miss pos)
  have lo := peak_drop (-f) 0 a d i (by
    intro j jl ju; have b := (v.2 i j ⟨il,iu,by omega,by omega⟩).1
    dsimp [lap] at b ⊢; omega) (by omega) (peak_miss np)
  dsimp only [osc]; omega

def taper (D t d : ℕ) : ℕ := min d ((D+d-t)/2)

theorem taper_fall (D t d : ℕ) (hd : 1 ≤ d)
    (fall : taper D (t+1) d < taper D t d) :
    taper D t d=taper D (t+1) d+1 ∧
    taper D t (d-1)+taper D t (d+1) < 2*taper D t d := by
  dsimp [taper] at *; omega

theorem distance_neighbors (h i : ℕ) (il : 1 ≤ i) (iu : i ≤ h) :
    (distance h (i-1)=distance h i-1 ∧ distance h (i+1) ≤ distance h i+1) ∨
    (distance h (i+1)=distance h i-1 ∧ distance h (i-1) ≤ distance h i+1) := by
  dsimp [distance]; omega

def wave (h q t i : ℕ) : ℤ :=
  (q:ℤ)*(distance h i:ℕ) + (taper ((h+1)/2) t (distance h i):ℕ)

theorem wave_fall (h q t i : ℕ) (il : 1 ≤ i) (iu : i ≤ h)
    (fall : wave h q (t+1) i < wave h q t i) :
    wave h q t i=wave h q (t+1) i+1 ∧
    wave h q t (i-1)+wave h q t (i+1) < 2*wave h q t i := by
  let d := distance h i
  let D := (h+1)/2
  have non : 1 ≤ d := by dsimp [d,distance]; omega
  have down : taper D (t+1) d < taper D t d := by
    dsimp only [wave] at fall; dsimp only [D,d]; omega
  obtain ⟨one,active⟩ := taper_fall D t d non down
  have dn := distance_neighbors h i il iu
  have mono (x y : ℕ) (xy : x ≤ y) : taper D t x ≤ taper D t y := by dsimp [taper]; omega
  have c : distance h (i-1)+distance h (i+1) ≤ 2*d := by rcases dn with z|z <;> dsimp [d] <;> omega
  have sharp : taper D t (distance h (i-1))+taper D t (distance h (i+1)) < 2*taper D t d := by
    rcases dn with ⟨l,r⟩|⟨r,l⟩
    · rw [l]; have := mono _ _ r; dsimp only [d] at *; omega
    · rw [r]; have := mono _ _ l; dsimp only [d] at *; omega
  have cz : ((distance h (i-1):ℕ):ℤ)+((distance h (i+1):ℕ):ℤ) ≤ 2*(d:ℤ) := by exact_mod_cast c
  have mul := mul_le_mul_of_nonneg_left cz (Nat.cast_nonneg (α:=ℤ) q)
  have sz : ((taper D t (distance h (i-1)):ℕ):ℤ)+((taper D t (distance h (i+1)):ℕ):ℤ) < 2*((taper D t d:ℕ):ℤ) := by exact_mod_cast sharp
  have oz : ((taper D t d:ℕ):ℤ)=((taper D (t+1) d:ℕ):ℤ)+1 := by exact_mod_cast one
  dsimp only [wave]; change _ ∧ _
  dsimp only [d,D] at mul sz oz
  constructor
  · omega
  · linarith

theorem sweep_wave {h w : ℕ} {f : Field} (v : slab h w f) (q t a d : ℕ) (right : a+d+2 ≤ w)
    (old : ∀ i, i ≤ h+1 → osc f a (d+2) i ≤ wave h q t i) :
    ∀ i, i ≤ h+1 → osc f (a+1) d i ≤ wave h q (t+1) i := by
  intro i ih
  by_cases edge : i=0 ∨ i=h+1
  · rw [osc_edge v _ _ _ edge]; dsimp [wave]; positivity
  have il : 1 ≤ i := by omega
  have iu : i ≤ h := by omega
  have upper := old i ih
  have small := osc_widen f a d i
  by_contra! bad
  have fall := wave_fall h q t i il iu (by omega)
  have zero : 0 ≤ wave h q (t+1) i := by dsimp [wave]; positivity
  have curve := retained_osc v il iu right (by omega) (by omega)
  have l := old (i-1) (by omega); have r := old (i+1) (by omega)
  omega

theorem wave_many {h w : ℕ} {f : Field} (v : slab h w f) (q a d t : ℕ)
    (right : a+d+2*t ≤ w)
    (old : ∀ i, i ≤ h+1 → osc f a (d+2*t) i ≤ wave h q 0 i) :
    ∀ i, i ≤ h+1 → osc f (a+t) d i ≤ wave h q t i := by
  induction t generalizing d with
  | zero => simpa using old
  | succ t ih =>
    have prev := ih (d+2) (by omega) (by simpa only [show d+2+2*t=d+2*(t+1) by omega] using old)
    exact sweep_wave v q t (a+t) d (by omega) prev

theorem wave_cap (h i : ℕ) : distance h i ≤ (h+1)/2 := by dsimp [distance]; omega

theorem wave_start (h q i : ℕ) : wave h q 0 i=((q+1:ℕ):ℤ)*(distance h i:ℕ) := by
  have hd := wave_cap h i
  have t : taper ((h+1)/2) 0 (distance h i)=distance h i := by dsimp [taper]; omega
  simp only [wave,t,Nat.cast_add_one]; ring

theorem wave_end (h q i : ℕ) : wave h q (h+1) i=(q:ℤ)*(distance h i:ℕ) := by
  have hd := wave_cap h i
  have t : taper ((h+1)/2) (h+1) (distance h i)=0 := by dsimp [taper]; omega
  simp [wave,t]

theorem peel_waves {h w : ℕ} {f : Field} (v : slab h w f) (a d q : ℕ)
    (right : a+d+2*(q*(h+1)) ≤ w)
    (old : ∀ i, i ≤ h+1 → osc f a (d+2*(q*(h+1))) i ≤ (q:ℤ)*(distance h i:ℕ)) :
    ∀ i, i ≤ h+1 → osc f (a+q*(h+1)) d i ≤ 0 := by
  induction q generalizing a with
  | zero => simpa using old
  | succ q ih =>
    have num : (q+1)*(h+1)=q*(h+1)+(h+1) := by ring
    have full : d+2*(q*(h+1))+2*(h+1)=d+2*((q+1)*(h+1)) := by rw [num]; omega
    have step := wave_many v q a (d+2*(q*(h+1))) (h+1) (by rw [num] at right; omega)
      (by intro i hi; rw [wave_start,full]; exact old i hi)
    simp only [wave_end] at step
    have next := ih (a+(h+1)) (by rw [num] at right; omega) step
    simpa only [num,show a+(h+1)+q*(h+1)=a+(q*(h+1)+(h+1)) by omega] using next

theorem quadratic_middle {h w : ℕ} {f : Field} (v : rectvalid h w f)
    (j : ℕ) (left : h/2*(h+1) ≤ j) (right : j+h/2*(h+1)+1 ≤ w) (i : ℕ) :
    f (i,j)=f (i,j+1) := by
  let t := h/2*(h+1)
  let a := j-t
  have old (i : ℕ) (hi : i ≤ h+1) : osc f a (0+2*t) i ≤ ((h/2:ℕ):ℤ)*(distance h i:ℕ) := by
    obtain ⟨s,⟨sl,su⟩,es⟩ := hit_peak f a (0+2*t) i
    obtain ⟨z,_,ez⟩ := hit_peak (-f) a (0+2*t) i
    have bound := sharp_row_bound v i s hi (by dsimp only [a,t] at *; omega)
    have lower := everywhere_nonnegative v i z
    have cap : ridge h i ≤ ((h/2:ℕ):ℤ)*(distance h i:ℕ) := by
      rw [ridge_formula]
      calc _ ≤ ∑ _k : Fin (h/2), ((distance h i:ℕ):ℤ) := by
             apply Finset.sum_le_sum; intro k _; dsimp [distance,depth]; omega
           _ = _ := by simp
    dsimp only [osc]; simp only [Pi.neg_apply] at ez; omega
  have flat := peel_waves (slab_of_rect v) a 0 (h/2) (by dsimp only [a,t] at *; omega) old
  have atj : a+h/2*(h+1)=j := by dsimp [a,t]; omega
  rw [atj] at flat
  by_cases hi : i ≤ h+1
  · have small := flat i hi
    have lu := below_peak f j 0 i j le_rfl (by omega)
    have ru := below_peak f j 0 i (j+1) (by omega) (by omega)
    have ll := below_peak (-f) j 0 i j le_rfl (by omega)
    have rl := below_peak (-f) j 0 i (j+1) (by omega) (by omega)
    dsimp only [osc] at small; simp only [Pi.neg_apply] at ll rl; omega
  · rw [v.1 i j (by dsimp [inside]; omega),v.1 i (j+1) (by dsimp [inside]; omega)]

noncomputable def quadratic_equiv (h w : ℕ) (large : 2*(h/2*(h+1))+3 ≤ w) :
    {f : Field // rectvalid h w f} ≃ {f : Field // rectvalid h (w+1) f} :=
  column_equiv_at h w (h/2*(h+1)) large (fun v => quadratic_middle v)

theorem quadratic_stabilization (h w : ℕ) (large : 2*(h/2*(h+1))+3 ≤ w) :
    Nat.card {f : Field // rectvalid h w f} =
    Nat.card {f : Field // rectvalid h (2*(h/2*(h+1))+3) f} := by
  induction w with
  | zero => omega
  | succ w ind =>
    by_cases eq : w+1=2*(h/2*(h+1))+3
    · rw [eq]
    · have wide : 2*(h/2*(h+1))+3 ≤ w := by omega
      exact (Nat.card_congr (quadratic_equiv h w wide)).symm.trans (ind wide)

end GridProfile
#print axioms GridProfile.quadratic_middle
#print axioms GridProfile.quadratic_stabilization
