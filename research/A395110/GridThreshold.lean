import GridLiouville
import GridCounts

/-! At Laplacian ceiling three, even two rows support exponentially many solutions. -/
namespace GridProfile
open OMA.S_oeis_a395110

def rectK (h w K : ℕ) (f : Field) :=
  (∀ i j, ¬inside h w i j → f (i,j)=0) ∧
  (∀ i j, inside h w i j → 0 ≤ lap f i j ∧ lap f i j ≤ K)

theorem lap_unique {h w : ℕ} {f g : Field}
    (exterior : ∀ i j, ¬inside h w i j → f (i,j)=g (i,j))
    (eq : ∀ i j, inside h w i j → lap f i j=lap g i j) : f=g := by
  have le (a b : Field) (off : ∀ i j, ¬inside h w i j → a (i,j)=b (i,j))
      (same : ∀ i j, inside h w i j → lap a i j=lap b i j) (x y : ℕ)
      (xh : x ≤ h+1) (yh : y ≤ w+1) : a (x,y) ≤ b (x,y) := by
    have m := maximum h w (a-b) (by intro i j _ _ out; simp [off i j out])
      (by intro i j ok; have e := same i j ok; dsimp [lap] at e ⊢; omega) x y xh yh
    simpa using m
  funext ⟨i,j⟩
  by_cases ok : inside h w i j
  · have x : i ≤ h+1 := by have := ok.2.1; omega
    have y : j ≤ w+1 := by have := ok.2.2.2; omega
    exact le_antisymm (le f g exterior eq i j x y) (le g f (fun _ _ e => (exterior _ _ e).symm)
      (fun _ _ e => (eq _ _ e).symm) i j x y)
  · exact exterior i j ok

theorem finite_rectK (h w K : ℕ) : Finite {f : Field // rectK h w K f} := by
  let code (f : {f : Field // rectK h w K f}) (p : Fin h × Fin w) : Fin (K+1) :=
    ⟨(lap f.val (p.1+1) (p.2+1)).toNat,by
      have a := p.1.isLt; have b := p.2.isLt
      have q := f.property.2 (p.1+1) (p.2+1) ⟨by omega,by omega,by omega,by omega⟩
      omega⟩
  apply Finite.of_injective code
  intro f g same; apply Subtype.ext
  apply lap_unique (h:=h) (w:=w)
  · intro i j bad; rw [f.property.1 i j bad,g.property.1 i j bad]
  · intro i j ok; obtain ⟨il,iu,jl,ju⟩ := ok
    let p : Fin h × Fin w := (⟨i-1,by omega⟩,⟨j-1,by omega⟩)
    have e := congrArg Fin.val (congrFun same p)
    change (lap f.val (i-1+1) (j-1+1)).toNat=(lap g.val (i-1+1) (j-1+1)).toNat at e
    rw [Nat.sub_add_cancel il,Nat.sub_add_cancel jl] at e
    have a := (f.property.2 i j ⟨il,iu,jl,ju⟩).1; have b := (g.property.2 i j ⟨il,iu,jl,ju⟩).1
    omega

def pairDigit (k : ℕ) (b : Fin k → Bool) (t : ℕ) : ℤ :=
  if h : 1 ≤ t ∧ t ≤ k then (if b ⟨t-1,by omega⟩ then 2 else 1) else 1

def band (k : ℕ) (b : Fin k → Bool) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j ≤ 2*k+4 then pairDigit k b ((j-1)/2) else 0

def twoRows (k : ℕ) (b : Fin k → Bool) (p : ℕ × ℕ) : ℤ :=
  if p.1=1 ∨ p.1=2 then band k b p.2 else 0

theorem band_inside (k : ℕ) (b : Fin k → Bool) (j : ℕ) (jl : 1 ≤ j) (ju : j ≤ 2*k+4) :
    1 ≤ band k b j ∧ band k b j ≤ 2 := by
  simp only [band,if_pos (show 1 ≤ j ∧ j ≤ 2*k+4 from ⟨jl,ju⟩)]
  unfold pairDigit; split_ifs <;> omega

theorem band_match (k : ℕ) (b : Fin k → Bool) {s t : ℕ}
    (sl : 1 ≤ s) (su : s ≤ 2*k+4) (tl : 1 ≤ t) (tu : t ≤ 2*k+4) (e : (s-1)/2=(t-1)/2) :
    band k b s=band k b t := by
  simp only [band,if_pos (show 1 ≤ s ∧ s ≤ 2*k+4 from ⟨sl,su⟩),
    if_pos (show 1 ≤ t ∧ t ≤ 2*k+4 from ⟨tl,tu⟩)]
  rw [e]

theorem band_lap (k : ℕ) (b : Fin k → Bool) (j : ℕ) (jl : 1 ≤ j) (ju : j ≤ 2*k+4) :
    0 ≤ 3*band k b j-band k b (j-1)-band k b (j+1) ∧
    3*band k b j-band k b (j-1)-band k b (j+1) ≤ 3 := by
  have t := band_inside k b j jl ju
  by_cases left : j=1
  · subst j; have r := band_inside k b 2 (by omega) (by omega)
    have a : band k b 1=1 := by simp [band,pairDigit]
    have z : band k b 0=0 := by simp [band]
    change 0 ≤ 3*band k b 1-band k b 0-band k b 2 ∧ 3*band k b 1-band k b 0-band k b 2 ≤ 3; omega
  by_cases right : j=2*k+4
  · have a : band k b j=1 := by
      simp only [band,if_pos (show 1 ≤ j ∧ j ≤ 2*k+4 from ⟨jl,ju⟩)]
      unfold pairDigit
      rw [dif_neg (by omega : ¬(1 ≤ (j-1)/2 ∧ (j-1)/2 ≤ k))]
    have z : band k b (j+1)=0 := by rw [band,if_neg (by omega)]
    have r := band_inside k b (j-1) (by omega) (by omega); omega
  have l := band_inside k b (j-1) (by omega) (by omega)
  have r := band_inside k b (j+1) (by omega) (by omega)
  by_cases e : (j-1)/2=(j-1-1)/2
  · have v := band_match k b jl ju (by omega) (by omega) e; omega
  · have e' : (j-1)/2=(j+1-1)/2 := by omega
    have v := band_match k b jl ju (by omega) (by omega) e'; omega

theorem twoRows_valid (k : ℕ) (b : Fin k → Bool) : rectK 2 (2*k+4) 3 (twoRows k b) := by
  constructor
  · intro i j out
    by_cases hx : i=1 ∨ i=2
    · have bad : ¬(1 ≤ j ∧ j ≤ 2*k+4) := by dsimp [inside] at out; omega
      simp [twoRows,hx,band,bad]
    · simp [twoRows,hx]
  · intro i j ⟨il,iu,jl,ju⟩
    have z := band_lap k b j jl ju
    interval_cases i <;> dsimp [lap,twoRows] <;> omega

theorem band_reads (k : ℕ) (b : Fin k → Bool) (i : Fin k) :
    twoRows k b (1,2*i.val+3)=if b i then 2 else 1 := by
  have h := i.isLt
  have t : (2*i.val+3-1)/2=i.val+1 := by omega
  simp [twoRows,band,pairDigit,t,show 1 ≤ 2*i.val+3 ∧ 2*i.val+3 ≤ 2*k+4 by omega,
    show 1 ≤ i.val+1 ∧ i.val+1 ≤ k by omega]

theorem ceiling_three_exponential (k : ℕ) : 2^k ≤ Nat.card {f : Field // rectK 2 (2*k+4) 3 f} := by
  letI := finite_rectK 2 (2*k+4) 3
  let make (b : Fin k → Bool) : {f : Field // rectK 2 (2*k+4) 3 f} := ⟨twoRows k b,twoRows_valid ..⟩
  have inj : Function.Injective make := by
    intro b c e; funext i
    have eq := congrArg (fun f : {f : Field // rectK 2 (2*k+4) 3 f} => f.val (1,2*i.val+3)) e
    change twoRows k b (1,2*i.val+3)=twoRows k c (1,2*i.val+3) at eq
    rw [band_reads,band_reads] at eq
    cases hb : b i <;> cases hc : c i <;> simp_all
  simpa using Nat.card_le_card_of_injective make inj

end GridProfile
#print axioms GridProfile.finite_rectK
#print axioms GridProfile.ceiling_three_exponential
