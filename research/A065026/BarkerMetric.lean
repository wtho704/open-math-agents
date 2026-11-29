import BarkerBinet

namespace Barker065026
open Polynomial

noncomputable def normalized (g : Roots) (e : Bool) (k : ℕ) : ℝ := (value e k:ℝ)/g.L^k
noncomputable def Dpoly (e : Bool) : ℤ[X] :=
  if e then 68036*Polynomial.X^2+73624*Polynomial.X-43864 else 53932*Polynomial.X^2+57968*Polynomial.X-35792

theorem D_eval (e : Bool) (z : ℝ) : Polynomial.aeval z (Dpoly e)=47*amp e z := by
  cases e <;> simp [Dpoly,amp,numer,map_ofNat] <;> ring

theorem coeff_bounds (g : Roots) (e : Bool) :
    (10000 ≤ amp e g.L ∧ amp e g.L ≤ 50000) ∧ |amp e g.M| ≤ 2000 ∧ |amp e g.N| ≤ 2000 := by
  have l := g.large; have m := g.negative; have n := g.small
  have lpos : 0<g.L := by linarith
  have a : 9<g.L^2 := by nlinarith [mul_pos (by linarith : 0<g.L-3) (by linarith : 0<g.L+3)]
  have b : g.L^2<961/100 := by nlinarith [mul_pos (by linarith : 0<31/10-g.L) (by linarith : 0<31/10+g.L)]
  have c : 9/4<g.M^2 := by nlinarith [mul_pos (by linarith : 0< -g.M-3/2) (by linarith : 0< -g.M+3/2)]
  have d : g.M^2<64/25 := by nlinarith [mul_pos (by linarith : 0<8/5+g.M) (by linarith : 0<8/5-g.M)]
  have f : 4/25<g.N^2 := by nlinarith [mul_pos (by linarith : 0<g.N-2/5) (by linarith : 0<g.N+2/5)]
  have h : g.N^2<81/400 := by nlinarith [mul_pos (by linarith : 0<9/20-g.N) (by linarith : 0<9/20+g.N)]
  cases e <;> simp only [amp,Bool.false_eq_true,if_false,if_true,numer,abs_le] <;>
    constructor <;> constructor <;> first | constructor <;> linarith | linarith

theorem ratio_error (g : Roots) (e : Bool) (k : ℕ) :
    |normalized g e k-amp e g.L| ≤ 4000*(2/3:ℝ)^k := by
  have h := coeff_bounds g e
  have l := g.large; have m := g.negative; have n := g.small
  have lp : 0<g.L := by linarith
  have a : |g.M/g.L| ≤ 2/3 := by rw [abs_div,abs_of_neg (by linarith : g.M<0),abs_of_pos lp,div_le_iff₀ lp]; linarith
  have c : |g.N/g.L| ≤ 2/3 := by rw [abs_div,abs_of_pos (by linarith : 0<g.N),abs_of_pos lp,div_le_iff₀ lp]; linarith
  have expand : normalized g e k-amp e g.L=amp e g.M*(g.M/g.L)^k+amp e g.N*(g.N/g.L)^k := by
    simp only [normalized,binet g e k,formula,div_pow]
    field_simp [lp.ne']; ring
  rw [expand]
  calc
    _ ≤ |amp e g.M*(g.M/g.L)^k|+|amp e g.N*(g.N/g.L)^k| := abs_add_le _ _
    _ ≤ 2000*(2/3:ℝ)^k+2000*(2/3:ℝ)^k := by
      simp only [abs_mul,abs_pow]
      exact add_le_add (mul_le_mul h.2.1 (pow_le_pow_left₀ (abs_nonneg _) a k) (by positivity) (by norm_num))
        (mul_le_mul h.2.2 (pow_le_pow_left₀ (abs_nonneg _) c k) (by positivity) (by norm_num))
    _ = _ := by ring

theorem ratio_bounds (g : Roots) (e : Bool) (k : ℕ) :
    1 ≤ normalized g e k ∧ normalized g e k ≤ 65536 := by
  have h := abs_le.mp (ratio_error g e k)
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 1) (n:=k)
  have c := (coeff_bounds g e).1
  constructor <;> linarith

end Barker065026
