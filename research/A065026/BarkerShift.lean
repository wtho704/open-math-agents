import BarkerProducts

namespace Barker065026

theorem two_bound {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b := pow_le_pow_right₀ (by norm_num) h

theorem multiply_bounds {x y : ℝ} {a b c : ℕ} (hx : x ≤ 2^a) (hy : y ≤ 2^b)
    (pos : 0 ≤ y) (hc : a+b ≤ c) : x*y ≤ 2^c := by
  calc
    _ ≤ (2:ℝ)^a*2^b := mul_le_mul hx hy pos (by positivity)
    _ = _ := (pow_add ..).symm
    _ ≤ _ := two_bound hc

theorem add_bounds {x y : ℝ} {a b : ℕ} (hx : x ≤ 2^a) (hy : y ≤ 2^a)
    (hc : a+1 ≤ b) : x+y ≤ 2^b := by
  apply le_trans _ (two_bound hc); rw [pow_succ]; linarith

theorem lift_power {q : ℝ} {a b c : ℕ} (pos : 0 ≤ q) (hq : q ≤ 2^a) (hc : a*b ≤ c) : q^b ≤ 2^c := by
  have h := pow_le_pow_left₀ pos hq b
  rw [← pow_mul] at h
  exact h.trans (two_bound hc)

theorem normalized_value (g : Roots) (e : Bool) (t : ℕ) :
    normalized g e t*g.L^t=(value e t:ℝ) := by
  unfold normalized; field_simp [show g.L≠0 by linarith [g.large.1]]

theorem collision_shift (g : Roots) (l : Factors) (B ell : ℕ) (o : Bool) (t : ℕ)
    (bp : 0<B) (bl : B ≤ 2^ell) (eq : B*termsProduct l=value o t) :
    let m := levels l-t
    let n := t-levels l
    (B:ℝ)*scaledProduct g l*g.L^m=normalized g o t*g.L^n ∧ m ≤ 16 ∧ n ≤ ell+16*l.length := by
  dsimp only
  have gp := g.large; have lp : 0<g.L := by linarith
  have scaled := scaled_eq g l
  have out := normalized_value g o t
  have product := scaled_product_bounds g l
  have output := ratio_bounds g o t
  have be : (1:ℝ) ≤ B := by exact_mod_cast bp
  have bb : (B:ℝ) ≤ 2^ell := by exact_mod_cast bl
  have raw : (B:ℝ)*scaledProduct g l*g.L^(levels l)=normalized g o t*g.L^t := by
    rw [mul_assoc,scaled,out]; exact_mod_cast eq
  have balance : (B:ℝ)*scaledProduct g l*g.L^(levels l-t)=normalized g o t*g.L^(t-levels l) := by
    apply mul_right_cancel₀ (pow_ne_zero (min (levels l) t) lp.ne')
    simp only [mul_assoc,← pow_add]
    rw [show levels l-t+min (levels l) t=levels l by omega,show t-levels l+min (levels l) t=t by omega]
    simpa only [mul_assoc] using raw
  refine ⟨balance,?_,?_⟩
  · by_cases h : levels l ≤ t
    · omega
    · rw [Nat.sub_eq_zero_of_le (by omega : t ≤ levels l),pow_zero,mul_one] at balance
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      calc
        (2:ℝ)^(levels l-t) ≤ g.L^(levels l-t) := pow_le_pow_left₀ (by norm_num) (by linarith) _
        _ ≤ (B:ℝ)*scaledProduct g l*g.L^(levels l-t) := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le be product.1)
        _ = _ := balance
        _ ≤ 2^16 := by norm_num; exact output.2
  · by_cases h : t ≤ levels l
    · omega
    · rw [Nat.sub_eq_zero_of_le (by omega : levels l ≤ t),pow_zero,mul_one] at balance
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      calc
        (2:ℝ)^(t-levels l) ≤ g.L^(t-levels l) := pow_le_pow_left₀ (by norm_num) (by linarith) _
        _ ≤ normalized g o t*g.L^(t-levels l) := le_mul_of_one_le_left (by positivity) output.1
        _ = _ := balance.symm
        _ ≤ _ := multiply_bounds bb product.2 (by linarith [product.1]) le_rfl

end Barker065026
