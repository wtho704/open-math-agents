import GridTwoRows
import Mathlib.RingTheory.PowerSeries.Basic

namespace GridFibonacci
open GridProfile

/-- Index n refers to the board of width n+1. -/
noncomputable def a (n : ℕ) : ℤ := Nat.card {f : Field // rectK 2 (n+1) 3 f}

theorem a_rec (n : ℕ) :
    a (n+5)=3*a (n+4)-3*a (n+3)+a (n+2)+a (n+1)-a n := by
  have e (i : ℕ) : 2*a i=2+(Nat.fib (i+2):ℤ)+phase i := exact_two_rows i
  have h (i : ℕ) : (Nat.fib (i+2):ℤ)=(Nat.fib i:ℤ)+Nat.fib (i+1) := by rw [Nat.fib_add_two,Nat.cast_add]
  have e₀ := e n; have e₁ := e (n+1); have e₂ := e (n+2)
  have e₃ := e (n+3); have e₄ := e (n+4); have e₅ := e (n+5)
  have h₂ := h (n+2); have h₃ := h (n+3); have h₄ := h (n+4); have h₅ := h (n+5)
  have p₂ := phase_step n; have p₃ := phase_step (n+1)
  have p₄ := phase_step (n+2); have p₅ := phase_step (n+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  linarith

def firstNine : ℕ → ℤ
  | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 8 | 6 => 12 | 7 => 18 | _ => 28

theorem first_nine (n : ℕ) (small : n ≤ 8) : a n=firstNine n := by
  have v (i : Fin 9) : 2*firstNine i.val=2+(Nat.fib (i.val+2):ℤ)+phase i.val := by
    exact (by decide +kernel : ∀ j : Fin 9, 2*firstNine j.val=2+(Nat.fib (j.val+2):ℤ)+phase j.val) i
  have p := v ⟨n,by omega⟩; have q := exact_two_rows n
  change 2*a n=_ at q; dsimp only at p; omega

theorem strip_series :
    let X : PowerSeries ℤ := PowerSeries.X
    PowerSeries.mk a * ((1-X)*(1-X-X^2)*(1-X+X^2)) = 2-4*X+2*X^2+X^3-2*X^4 := by
  let X : PowerSeries ℤ := PowerSeries.X
  let G := PowerSeries.mk a
  change G*((1-X)*(1-X-X^2)*(1-X+X^2))=_
  calc
    _ = G-PowerSeries.C 3*(G*X^1)+PowerSeries.C 3*(G*X^2)-G*X^3-G*X^4+G*X^5 := by
      simp only [map_ofNat]; ring
    _ = PowerSeries.C 2-PowerSeries.C 4*X^1+PowerSeries.C 2*X^2+PowerSeries.C 1*X^3-PowerSeries.C 2*X^4 := by
      ext n
      simp only [X,G,map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_C,PowerSeries.coeff_mk]
      match n with
      | 0 | 1 | 2 | 3 | 4 =>
        norm_num [first_nine 0 (by decide),first_nine 1 (by decide),first_nine 2 (by decide),
          first_nine 3 (by decide),first_nine 4 (by decide),firstNine]
      | k+5 =>
        simp (disch := omega) [show k+5-1=k+4 by omega,show k+5-2=k+3 by omega,
          show k+5-3=k+2 by omega,show k+5-4=k+1 by omega]
        linarith [a_rec k]
    _ = _ := by simp only [map_one,map_ofNat]; ring

noncomputable def block (c : Fin 5 → ℚ) (n : ℕ) : ℚ :=
  c 0*a n+c 1*a (n+1)+c 2*a (n+2)+c 3*a (n+3)+c 4*a (n+4)

theorem block_rec (c : Fin 5 → ℚ) (n : ℕ) :
    block c (n+5)=3*block c (n+4)-3*block c (n+3)+block c (n+2)+block c (n+1)-block c n := by
  have r (j : ℕ) : (a (j+5):ℚ)=3*(a (j+4):ℚ)-3*(a (j+3):ℚ)+a (j+2)+a (j+1)-a j := by
    exact_mod_cast a_rec j
  have r₀ := r n; have r₁ := r (n+1); have r₂ := r (n+2); have r₃ := r (n+3); have r₄ := r (n+4)
  dsimp only [block]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  linear_combination c 0*r₀+c 1*r₁+c 2*r₂+c 3*r₃+c 4*r₄

theorem minimal_five (c : Fin 5 → ℚ) (N : ℕ) (vanish : ∀ n, N ≤ n → block c n=0) :
    ∀ i, c i=0 := by
  have back : ∀ K, (∀ n, K ≤ n → block c n=0) → ∀ n, block c n=0 := by
    intro K; induction K with
    | zero => exact fun h n => h n (by omega)
    | succ K ih =>
      intro h; apply ih; intro n hn; by_cases e : n=K
      · subst n
        have r := block_rec c K
        rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)] at r
        linarith
      · exact h n (by omega)
  have all := back N vanish
  have r₀ := all 0; have r₁ := all 1; have r₂ := all 2; have r₃ := all 3; have r₄ := all 4
  norm_num [block,first_nine 0 (by decide),first_nine 1 (by decide),first_nine 2 (by decide),
    first_nine 3 (by decide),first_nine 4 (by decide),first_nine 5 (by decide),first_nine 6 (by decide),
    first_nine 7 (by decide),first_nine 8 (by decide),firstNine] at r₀ r₁ r₂ r₃ r₄
  intro i; fin_cases i <;> dsimp <;> linarith

end GridFibonacci
#print axioms GridFibonacci.strip_series
#print axioms GridFibonacci.minimal_five
