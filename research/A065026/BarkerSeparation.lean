import BarkerShift
import BarkerNorm

namespace Barker065026
open Polynomial

noncomputable def coeffProduct (l : Factors) : ℤ[X] := (l.map fun a => Dpoly a.1).prod
noncomputable def relationPolynomial (B : ℕ) (l : Factors) (o : Bool) (m n : ℕ) : ℤ[X] :=
  47*C (B:ℤ)*coeffProduct l*X^m-(47:ℤ[X])^l.length*Dpoly o*X^n

theorem eval_coeffProduct (z : ℝ) (l : Factors) :
    aeval z (coeffProduct l)=(47:ℝ)^l.length*ampProduct z l := by
  induction l with
  | nil => simp [coeffProduct,ampProduct]
  | cons a l ih =>
    change aeval z (Dpoly a.1*coeffProduct l)=47^(l.length+1)*(amp a.1 z*ampProduct z l)
    rw [map_mul,D_eval,ih,pow_succ]; ring

theorem eval_relation (z : ℝ) (B : ℕ) (l : Factors) (o : Bool) (m n : ℕ) :
    aeval z (relationPolynomial B l o m n)=
      (47:ℝ)^(l.length+1)*((B:ℝ)*ampProduct z l*z^m-amp o z*z^n) := by
  simp [relationPolynomial,eval_coeffProduct,D_eval,map_ofNat,pow_succ]; ring

theorem conjugate_estimate (z : ℝ) (hz : |z| ≤ 2) (coeff : ∀ e,|amp e z| ≤ 2000)
    (B H : ℕ) (l : Factors) (o : Bool) (m n : ℕ) (bb : (B:ℝ) ≤ 2^H)
    (size : 32*(l.length+1) ≤ H) (hm : m ≤ H) (hn : n ≤ H) :
    |aeval z (relationPolynomial B l o m n)| ≤ (2:ℝ)^(5*H) := by
  have bp : |(B:ℝ)| ≤ 2^H := by simpa using bb
  have prod : |ampProduct z l| ≤ (2:ℝ)^H := by
    apply (abs_product_le (fun h : Bool × ℕ => amp h.1 z) 2000 (by norm_num) l (fun a _ => coeff a.1)).trans
    exact lift_power (a:=16) (by norm_num) (by norm_num) (by omega)
  have zp (k : ℕ) (hk : k ≤ H) : |z|^k ≤ (2:ℝ)^H := (pow_le_pow_left₀ (abs_nonneg _) hz _).trans (two_bound hk)
  have single : |amp o z| ≤ (2:ℝ)^H := (coeff o).trans ((by norm_num : (2000:ℝ) ≤ 2^16).trans (two_bound (by omega)))
  have dp : (47:ℝ)^(l.length+1) ≤ 2^H := lift_power (a:=6) (by norm_num) (by norm_num) (by omega)
  rw [eval_relation,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 47^(l.length+1))]
  apply multiply_bounds dp _ (abs_nonneg _) (show H+4*H ≤ 5*H by omega)
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_pow]
  apply add_bounds (a:=3*H) _ _ (by omega)
  · exact multiply_bounds (multiply_bounds bp prod (abs_nonneg _) (le_refl (H+H))) (zp m hm) (by positivity) (by omega)
  · exact multiply_bounds single (zp n hn) (by positivity) (by omega)

theorem principal_estimate (g : Roots) (B H : ℕ) (l : Factors) (o : Bool) (t m n : ℕ)
    (bb : (B:ℝ) ≤ 2^H) (size : 32*(l.length+1) ≤ H) (hm : m ≤ H) (hn : n ≤ H)
    (tall : ∀ a∈l,2*(30*H) ≤ a.2) (tout : 2*(30*H) ≤ t)
    (balance : (B:ℝ)*scaledProduct g l*g.L^m=normalized g o t*g.L^n) :
    |aeval g.L (relationPolynomial B l o m n)| * (2:ℝ)^(30*H) ≤ 2^(6*H) := by
  let w := (2:ℝ)^(30*H)
  have gp := g.large; have lp : 0<g.L := by linarith
  have dpos : 0 ≤ (47:ℝ)^(l.length+1) := by positivity
  have den : (47:ℝ)^(l.length+1) ≤ 2^H := lift_power (a:=6) (by norm_num) (by norm_num) (by omega)
  have pw (k : ℕ) (hk : k ≤ H) : g.L^k ≤ 2^(2*H) := lift_power (a:=2) lp.le (by linarith) (by omega)
  have pe : |scaledProduct g l-ampProduct g.L l| * w ≤ (2:ℝ)^H := by
    apply (product_error g l (30*H) tall).trans
    have count : (l.length:ℝ) ≤ 2^l.length := by exact_mod_cast l.length.lt_two_pow_self.le
    exact multiply_bounds count (lift_power (a:=16) (by norm_num) (by norm_num) (le_refl (16*l.length))) (by positivity) (by omega)
  have oe : |normalized g o t-amp o g.L| * w ≤ (2:ℝ)^H :=
    (tail_decay g o tout).trans ((by norm_num : (65536:ℝ) ≤ 2^16).trans (two_bound (by omega)))
  have diff : (B:ℝ)*ampProduct g.L l*g.L^m-amp o g.L*g.L^n =
      (B:ℝ)*g.L^m*(ampProduct g.L l-scaledProduct g l)+g.L^n*(normalized g o t-amp o g.L) := by
    linear_combination balance
  rw [eval_relation,diff,abs_mul,abs_of_nonneg dpos,mul_assoc]
  apply multiply_bounds den _ (by positivity) (show H+5*H ≤ 6*H by omega)
  calc
    _ ≤ (|(B:ℝ)*g.L^m*(ampProduct g.L l-scaledProduct g l)| + |g.L^n*(normalized g o t-amp o g.L)|)*w :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = ((B:ℝ)*g.L^m)*(|scaledProduct g l-ampProduct g.L l| * w)+g.L^n*(|normalized g o t-amp o g.L| * w) := by
      simp only [abs_mul,abs_sub_comm (ampProduct g.L l),abs_of_nonneg (show (0:ℝ) ≤ B from Nat.cast_nonneg B),
        abs_of_nonneg (pow_pos lp m).le,abs_of_nonneg (pow_pos lp n).le]; ring
    _ ≤ 2^(5*H) := by
      apply add_bounds (a:=4*H) _ _ (by omega)
      · exact multiply_bounds (multiply_bounds bb (pw m hm) (by positivity) (le_refl (H+2*H))) pe (by positivity) (by omega)
      · exact multiply_bounds (pw n hn) oe (by positivity) (by omega)

end Barker065026
