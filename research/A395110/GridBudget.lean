import GridStability
import GridPyramid

/-! Exact cubic expression for the available oscillation budget. -/
namespace GridProfile
open Finset

theorem sum_tent (s k : ℕ) (hk : k ≤ s/2) :
    (∑ i ∈ range (s+2), ((min k (distance s i):ℕ):ℤ)) = (k:ℤ)*((s:ℤ)+1-k) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have step (i : ℕ) (hi : i∈range (s+2)) :
        ((min (k+1) (distance s i):ℕ):ℤ) = ((min k (distance s i):ℕ):ℤ)+
          if k+1 ≤ i ∧ i ≤ s-k then 1 else 0 := by
      have z := mem_range.mp hi; dsimp [distance]; split_ifs <;> omega
    have cells : (range (s+2)).filter (fun i => k+1 ≤ i ∧ i ≤ s-k)=Icc (k+1) (s-k) := by
      ext i; simp; omega
    rw [sum_congr rfl step,sum_add_distrib,ih (by omega),sum_boole,cells,Nat.card_Icc]
    have c : s-k+1-(k+1)=s-2*k := by omega
    rw [c,Nat.cast_sub (by omega : 2*k ≤ s)]
    push_cast; ring

theorem budget_exact (h : ℕ) :
    6*(budget h:ℤ) = ((h/2:ℕ):ℤ)*(((h/2:ℕ):ℤ)+1)*(3*(h:ℤ)+2-2*((h/2:ℕ):ℤ)) := by
  let m := h/2
  have convert' (i : ℕ) : ((ridge h i).toNat:ℤ)=
      ∑ j : Fin m, ((min (j.val+1) (distance h i):ℕ):ℤ) := by
    have nz : 0 ≤ ridge h i := allrow_nonneg (h/2) (depth h i)
    rw [Int.toNat_of_nonneg nz,ridge_formula]
    apply Finset.sum_congr rfl
    intro j _
    have b := j.isLt
    dsimp [distance,depth]; omega
  have steps (t : ℕ) :
      6*(∑ j : Fin t, (((j.val+1:ℕ):ℤ)*((h:ℤ)+1-((j.val+1:ℕ):ℤ)))) =
        (t:ℤ)*(t+1)*(3*(h:ℤ)+2-2*t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add_one] at ih ⊢
      nlinarith
  have er : (budget h:ℤ)=∑ j : Fin m, (((j.val+1:ℕ):ℤ)*((h:ℤ)+1-((j.val+1:ℕ):ℤ))) := by
    dsimp only [budget]
    rw [Nat.cast_sum]
    simp only [convert']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact sum_tent h (j.val+1) j.isLt
  rw [er]; exact steps m

end GridProfile
#print axioms GridProfile.budget_exact
