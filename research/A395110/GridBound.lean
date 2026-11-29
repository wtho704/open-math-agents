import GridTrace

/-! The discrete Dirichlet comparison principle and uniform finite strip bounds. -/
namespace GridProfile
open OMA.S_oeis_a395110 Finset

def inside (h w i j : ℕ) := 1 ≤ i ∧ i ≤ h ∧ 1 ≤ j ∧ j ≤ w

def rectvalid (h w : ℕ) (u : ℕ × ℕ → ℤ) :=
  (∀ i j, ¬ inside h w i j → u (i,j)=0) ∧
  (∀ i j, inside h w i j → 0 ≤ lap u i j ∧ lap u i j ≤ 2)

theorem maximum (h w : ℕ) (a : ℕ × ℕ → ℤ)
    (edge : ∀ i j, i ≤ h+1 → j ≤ w+1 → ¬inside h w i j → a (i,j) ≤ 0)
    (sub : ∀ i j, inside h w i j → lap a i j ≤ 0) :
    ∀ i j, i ≤ h+1 → j ≤ w+1 → a (i,j) ≤ 0 := by
  classical
  let B := range (h+2) ×ˢ range (w+2)
  have inB (i j : ℕ) : (i,j)∈B ↔ i ≤ h+1 ∧ j ≤ w+1 := by simp [B]; omega
  obtain ⟨p,pB,top⟩ := exists_max_image B a ⟨(0,0),(inB ..).mpr (by omega)⟩
  let S := B.filter fun z => a z=a p
  have pin : p∈S := mem_filter.mpr ⟨pB,rfl⟩
  obtain ⟨q,qs,east⟩ := exists_max_image S Prod.fst ⟨p,pin⟩
  obtain ⟨qb,eq⟩ := mem_filter.mp qs
  obtain ⟨x,y⟩ := q
  obtain ⟨xhi,yhi⟩ := (inB x y).mp qb
  have ap : a p ≤ 0 := by
    by_contra! pos
    have interior : inside h w x y := by
      by_contra no
      have := edge x y xhi yhi no
      omega
    obtain ⟨xl,xu,yl,yu⟩ := interior
    have small (i j : ℕ) (hi : i ≤ h+1) (hj : j ≤ w+1) : a (i,j) ≤ a p :=
      top _ ((inB ..).mpr ⟨hi,hj⟩)
    have e := small (x+1) y (by omega) yhi
    have l := small (x-1) y (by omega) yhi
    have u := small x (y+1) xhi (by omega)
    have d := small x (y-1) xhi (by omega)
    have dif := sub x y ⟨xl,xu,yl,yu⟩
    unfold lap at dif
    have eEq : a (x+1,y)=a p := by omega
    have inS : (x+1,y)∈S := mem_filter.mpr ⟨(inB ..).mpr (by omega),eEq⟩
    have absurd := east _ inS
    change x+1 ≤ x at absurd; omega
  intro i j hi hj; exact (top _ ((inB ..).mpr ⟨hi,hj⟩)).trans ap

def wall (h i : ℕ) : ℤ := (i:ℤ)*((h:ℤ)+1-i)

theorem wall_lap {h i : ℕ} (hi : 0 < i) :
    2*wall h i - wall h (i-1) - wall h (i+1) = 2 := by
  simp [wall,Nat.cast_sub (by omega : 1 ≤ i)]; ring

theorem rect_bounds {h w : ℕ} {f : ℕ × ℕ → ℤ} (v : rectvalid h w f)
    (i j : ℕ) (hi : i ≤ h+1) (hj : j ≤ w+1) :
    0 ≤ f (i,j) ∧ f (i,j) ≤ wall h i := by
  obtain ⟨off,lapb⟩ := v
  constructor
  · have le := maximum h w (fun p => -f p) (by
      intro a b _ _ out; rw [off _ _ out]; simp) (by
        intro a b inside; have hb := (lapb a b inside).1
        simp only [lap] at hb ⊢; omega) i j hi hj
    omega
  · have le := maximum h w (fun p => f p-wall h p.1) (by
      intro a b au _ out
      have auZ : (a:ℤ) ≤ (h:ℤ)+1 := by exact_mod_cast au
      have non : 0 ≤ wall h a := mul_nonneg (Nat.cast_nonneg _) (by omega)
      simp [off _ _ out,non]) (by
        intro a b inside
        have h1 := (lapb a b inside).2
        have h2 := wall_lap (h:=h) (i:=a) (by have := inside.1; omega)
        simp only [lap] at h1 ⊢; omega) i j hi hj
    change f (i,j)-wall h i ≤ 0 at le
    omega

theorem rect_of_valid {n : ℕ} {f : ℕ × ℕ → ℤ} (v : valid n f) : rectvalid n n f := by
  refine ⟨v.1,?_⟩
  intro i j h
  have t := v.2 i j h.1 h.2.1 h.2.2.1 h.2.2.2
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at t
  omega

theorem finite_rect (h w : ℕ) : Finite {f : ℕ × ℕ → ℤ // rectvalid h w f} := by
  classical
  let U := (h+1)^2
  let code (x : {f : ℕ × ℕ → ℤ // rectvalid h w f}) (p : Fin (h+2) × Fin (w+2)) : Fin (U+1) :=
    ⟨(x.val (p.1.val,p.2.val)).toNat,by
      have hi := p.1.isLt; have hj := p.2.isLt
      obtain ⟨lo,le⟩ := rect_bounds x.property p.1 p.2 (by omega) (by omega)
      have H : wall h p.1 ≤ (U:ℤ) := by
        dsimp [wall,U]; push_cast
        have pbound : (p.1.val:ℤ) ≤ (h:ℤ)+1 := by exact_mod_cast (by omega : p.1.val ≤ h+1)
        calc (p.1.val:ℤ)*((h:ℤ)+1-p.1.val) ≤ ((h:ℤ)+1)*((h:ℤ)+1) :=
               mul_le_mul pbound (by have := Nat.cast_nonneg (α:=ℤ) p.1.val; omega) (by omega) (by positivity)
             _ = _ := by ring
      omega⟩
  apply Finite.of_injective code
  intro x y same
  apply Subtype.ext
  funext p
  obtain ⟨i,j⟩ := p
  by_cases ib : i ≤ h+1 ∧ j ≤ w+1
  · let p : Fin (h+2) × Fin (w+2) := (⟨i,by omega⟩,⟨j,by omega⟩)
    have eq := congrArg Fin.val (congrFun same p)
    change (x.val (i,j)).toNat=(y.val (i,j)).toNat at eq
    have xl := (rect_bounds x.property i j ib.1 ib.2).1
    have yl := (rect_bounds y.property i j ib.1 ib.2).1
    omega
  · have out : ¬inside h w i j := by dsimp [inside]; omega
    rw [x.property.1 _ _ out,y.property.1 _ _ out]

theorem finite_valid (n : ℕ) : Finite {f : ℕ × ℕ → ℤ // valid n f} := by
  letI := finite_rect n n
  exact Finite.of_injective (fun f : {f : ℕ × ℕ → ℤ // valid n f} =>
    (⟨f.val,rect_of_valid f.property⟩ : {f : ℕ × ℕ → ℤ // rectvalid n n f}))
    (fun _ _ eq => Subtype.ext (congrArg (fun h : {f : ℕ × ℕ → ℤ // rectvalid n n f} => h.val) eq))

end GridProfile
#print axioms GridProfile.finite_valid
