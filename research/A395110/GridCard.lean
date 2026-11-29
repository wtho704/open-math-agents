import GridTrace

/-! The central curvatures determine the central values. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem trace_recovery (m : ℕ) (u v : ℕ → ℤ) (zero : u 0=v 0)
    (eq : ∀ i : Fin m, 2*u (i.val+1)-u i.val-u (min (i.val+2) m) =
                        2*v (i.val+1)-v i.val-v (min (i.val+2) m)) :
    ∀ j ≤ m, u j=v j := by
  let D := fun i => u (i+1)-u i-(v (i+1)-v i)
  have flat (i : ℕ) (hi : i < m) : D i=0 := by
    have pos : 0 < m := by omega
    apply Nat.decreasingInduction' (P:=fun j => D j=0) (n:=m-1) (m:=i) _ (by omega)
    · have h := eq ⟨m-1,by omega⟩
      change 2*u (m-1+1)-u (m-1)-u (min (m-1+2) m)=_ at h
      simp only [show m-1+1=m by omega, min_eq_right (show m ≤ m-1+2 by omega)] at h
      dsimp [D]; rw [show m-1+1=m by omega]; omega
    · intro j hj _ next
      have h := eq ⟨j,by omega⟩
      change 2*u (j+1)-u j-u (min (j+2) m)=2*v (j+1)-v j-v (min (j+2) m) at h
      rw [min_eq_left (by omega : j+2 ≤ m)] at h
      change u (j+2)-u (j+1)-(v (j+2)-v (j+1))=0 at next
      change u (j+1)-u j-(v (j+1)-v j)=0
      omega
  intro j hj
  induction j with
  | zero => exact zero
  | succ j ih =>
    have d := flat j (by omega)
    have left := ih (by omega)
    dsimp [D] at d; omega

theorem actual_lower (n : ℕ) :
    2^(n/2) ≤ Nat.card {u : ℕ × ℕ → ℤ // valid n u} ∨
      Infinite {u : ℕ × ℕ → ℤ // valid n u} := by
  classical
  let make (b : Fin (n/2) → Bool) : {u : ℕ × ℕ → ℤ // valid n u} := ⟨realize n b,realize_valid n b⟩
  by_cases finite : Finite {u : ℕ × ℕ → ℤ // valid n u}
  · left
    have inj : Function.Injective make := by
      intro b c h
      funext i
      have eq := congrArg (fun x : {u : ℕ × ℕ → ℤ // valid n u} => reading n x.val i) h
      change reading n (realize n b) i=reading n (realize n c) i at eq
      rw [realize_reading,realize_reading] at eq
      cases h₁ : b i <;> cases h₂ : c i <;> simp_all
    simpa using Nat.card_le_card_of_injective make inj
  · right; exact not_finite_iff_infinite.mp finite

end GridProfile
