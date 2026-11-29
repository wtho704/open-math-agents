import GridOscillation

/-! A bounded integer field on a bi-infinite strip is constant along its length. -/
namespace GridProfile
open Finset

def stripLap (u : ℕ × ℤ → ℤ) (i : ℕ) (z : ℤ) :=
  4*u (i,z)-u (i-1,z)-u (i+1,z)-u (i,z-1)-u (i,z+1)

def wholeStrip (h : ℕ) (K : ℤ) (u : ℕ × ℤ → ℤ) :=
  (∀ z, u (0,z)=0 ∧ u (h+1,z)=0) ∧
  (∀ i z, 1 ≤ i → i ≤ h → 0 ≤ stripLap u i z ∧ stripLap u i z ≤ K)

theorem strip_translation {h : ℕ} {u : ℕ × ℤ → ℤ} (v : wholeStrip h 2 u)
    (lo hi : ℤ) (bounded : ∀ i z, i ≤ h+1 → lo ≤ u (i,z) ∧ u (i,z) ≤ hi)
    (i : ℕ) (ih : i ≤ h+1) (z : ℤ) : u (i,z)=u (i,z+1) := by
  let k := (h+2)*(hi-lo).toNat
  let f : ℕ × ℕ → ℤ := fun p => u (p.1,z+(p.2:ℤ)-(k:ℤ))
  have slabV : slab h (2*k+1) f := by
    constructor
    · intro a j side; dsimp only [f]
      rcases side with e|e <;> subst a
      · exact (v.1 _).1
      · exact (v.1 _).2
    · intro x j ⟨xl,xu,jl,ju⟩
      have b := v.2 x (z+(j:ℤ)-(k:ℤ)) xl xu
      unfold OMA.S_oeis_a395110.lap
      dsimp only [f]
      simp only [Nat.cast_sub jl,Nat.cast_one,Nat.cast_add_one]
      have l : z+(j-1:ℤ)-k=(z+j-k)-1 := by ring
      have r : z+(j+1:ℤ)-k=(z+j-k)+1 := by ring
      simp only [Nat.cast_zero,zero_add] 
      rw [l,r]; exact b
  by_contra diff
  have at_mid : f (i,0+k) ≠ f (i,0+k+1) := by
    dsimp [f]; simpa [add_assoc,add_comm,add_left_comm,sub_eq_add_neg] using diff
  have growth := pay_for_difference slabV 0 k i ih (by omega) at_mid
  have range_rate (i : ℕ) (ih : i ≤ h+1) : osc f 0 (2*k) i ≤ hi-lo := by
    obtain ⟨p,_,eq⟩ := hit_peak f 0 (2*k) i
    obtain ⟨q,_,en⟩ := hit_peak (-f) 0 (2*k) i
    have a := (bounded i (z+(p:ℤ)-(k:ℤ)) ih).2
    have b := (bounded i (z+(q:ℤ)-(k:ℤ)) ih).1
    simp only [Pi.neg_apply] at en
    change u (i,z+(p:ℤ)-k)=peak f 0 (2*k) i at eq
    change -u (i,z+(q:ℤ)-k)=peak (-f) 0 (2*k) i at en
    dsimp only [osc]; omega
  have bound : energy h f 0 (2*k) ≤ (k:ℤ) := by
    calc energy h f 0 (2*k) ≤ ∑ _i ∈ range (h+2), (hi-lo) := sum_le_sum (by
            intro j hj; exact range_rate j (by have := mem_range.mp hj; omega))
         _ = (k:ℤ) := by
           have a := bounded 0 0 (by omega)
           simp [k,Int.toNat_of_nonneg (show 0 ≤ hi-lo by omega)]; ring
  omega

theorem strip_liouville {h : ℕ} {u : ℕ × ℤ → ℤ} (v : wholeStrip h 2 u)
    (lo hi : ℤ) (bound : ∀ i z, i ≤ h+1 → lo ≤ u (i,z) ∧ u (i,z) ≤ hi)
    (i : ℕ) (ih : i ≤ h+1) (z : ℤ) : u (i,z)=u (i,0) := by
  refine Int.inductionOn' (motive:=fun t => u (i,t)=u (i,0)) z 0 ?_ ?_ ?_
  · rfl
  · intro t _ ind; exact (strip_translation v lo hi bound i ih t).symm.trans ind
  · intro t _ ind
    have e := strip_translation v lo hi bound i ih (t-1)
    rw [sub_add_cancel] at e; exact e.trans ind

def periodicExample (p : ℕ × ℤ) : ℤ :=
  if p.1=1 ∨ p.1=2 then (if p.2%4<2 then 1 else 2) else 0

theorem critical_threshold : wholeStrip 2 3 periodicExample ∧
    (∀ i z, 0 ≤ periodicExample (i,z) ∧ periodicExample (i,z) ≤ 2) ∧
    (∀ i z, periodicExample (i,z+4)=periodicExample (i,z)) ∧ periodicExample (1,0)≠periodicExample (1,2) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro z; simp [periodicExample]
  · intro i z il iu; unfold stripLap
    interval_cases i <;> simp [periodicExample] <;> split_ifs <;> omega
  · intro i z; dsimp [periodicExample]; split_ifs <;> omega
  · intro i z; dsimp [periodicExample]; split_ifs <;> omega
  · decide

end GridProfile
#print axioms GridProfile.strip_liouville
#print axioms GridProfile.critical_threshold
