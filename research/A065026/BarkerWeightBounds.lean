import BarkerBinet
import BarkerValuation

namespace Barker065026

theorem narrow_root (g : Roots) : 77/25 < g.L ∧ g.L < 309/100 := by
  have mono (q : ℝ) (hq : 3 ≤ q) :
      0<g.L^2+g.L*q+q^2-2*g.L-2*q-4 := by
    have h:=g.large.1
    nlinarith [sq_nonneg (g.L-3),sq_nonneg (q-3),mul_nonneg (by linarith : 0≤g.L-3) (by linarith : 0≤q-3)]
  have diff (q : ℝ) : poly g.L-poly q=(g.L-q)*(g.L^2+g.L*q+q^2-2*g.L-2*q-4) := by unfold poly; ring
  have low := diff (77/25); have high := diff (309/100)
  rw [g.rootL] at low high
  norm_num [poly] at low high
  constructor
  · by_contra! h
    have z:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mono (77/25) (by norm_num)).le
    linarith
  · by_contra! h
    have z:=mul_nonneg (sub_nonneg.mpr h) (mono (309/100) (by norm_num)).le
    linarith

def RealLaw (f : ℕ → ℝ) : Prop :=
  ∀ t,f (t+3)+2*f t=2*f (t+2)+4*f (t+1)

theorem positive_stream {f : ℕ → ℝ} (h : RealLaw f) (a : 0<f 0) (b : f 0<f 1) (c : f 1<f 2) :
    ∀ t,0<f t := by
  have aux (t : ℕ) : 0<f t ∧ f t<f (t+1) ∧ f (t+1)<f (t+2) := by
    induction t with
    | zero => exact ⟨a,b,c⟩
    | succ t ih =>
      change 0<f (t+1) ∧ f (t+1)<f (t+2) ∧ f (t+2)<f (t+3)
      obtain ⟨p,q,w⟩:=ih
      exact ⟨p.trans q,w,by linarith [h t]⟩
  exact fun t => (aux t).1

theorem real_stream (n : ℕ) (start : 17 ≤ n) : RealLaw fun t => (b (n+2*t):ℝ) := by
  intro t
  have q:=b_step (n+2*t) (by omega)
  simp only [Nat.mul_add,Nat.reduceMul,Nat.add_assoc]
  exact_mod_cast q

theorem real_power (g : Roots) (e : ℕ) (c : ℝ) : RealLaw fun t => c*g.L^(e+t) := by
  intro t
  have q:=power_law g.L g.rootL (e+t)
  simp only [←Nat.add_assoc] at *
  linear_combination c*q

theorem real_sub {f h : ℕ → ℝ} (f' : RealLaw f) (h' : RealLaw h) : RealLaw fun t => f t-h t := by
  intro t; dsimp only; linarith [f' t,h' t]

theorem bound_above (g : Roots) (n e : ℕ) (hn : 17 ≤ n) (c : ℝ) (hc : 0 ≤ c)
    (seed : (b n:ℝ)<c*(77/25)^e ∧
      (b (n+2):ℝ)-(b n:ℝ)<c*(77/25)^e*(77/25-1) ∧
      (b (n+4):ℝ)-(b (n+2):ℝ)<c*(77/25)^(e+1)*(77/25-1)) :
    ∀ t,(b (n+2*t):ℝ)<c*g.L^(e+t) := by
  have root:=narrow_root g
  have lower (j : ℕ) : c*(77/25)^j ≤ c*g.L^j := by gcongr; exact root.1.le
  have delta (j : ℕ) : c*(77/25)^j*(77/25-1) ≤ c*g.L^j*(g.L-1) := by
    apply mul_le_mul (lower j) (by linarith) (by norm_num) (mul_nonneg hc (pow_nonneg (by linarith) _))
  have a:=seed.1.trans_le (lower e)
  have b':=seed.2.1.trans_le (delta e)
  have c':=seed.2.2.trans_le (delta (e+1))
  let f:=fun t => c*g.L^(e+t)-(b (n+2*t):ℝ)
  have h:=real_sub (real_power g e c) (real_stream n hn)
  have pos : ∀ t,0<f t := by
    apply positive_stream h
    · simpa [f] using sub_pos.mpr a
    · change c*g.L^e-(b n:ℝ)<c*g.L^(e+1)-(b (n+2):ℝ)
      rw [pow_succ]; linarith
    · change c*g.L^(e+1)-(b (n+2):ℝ)<c*g.L^(e+2)-(b (n+4):ℝ)
      rw [pow_succ g.L (e+1)]; linarith
  exact fun t => sub_pos.mp (pos t)

theorem bound_below (g : Roots) (n e : ℕ) (hn : 17 ≤ n) (c : ℝ) (hc : 0 ≤ c)
    (seed : c*(309/100)^e<(b n:ℝ) ∧
      c*(309/100)^e*(309/100-1)<(b (n+2):ℝ)-(b n:ℝ) ∧
      c*(309/100)^(e+1)*(309/100-1)<(b (n+4):ℝ)-(b (n+2):ℝ)) :
    ∀ t,c*g.L^(e+t)<(b (n+2*t):ℝ) := by
  have root:=narrow_root g
  have positive := g.large.1
  have upper (j : ℕ) : c*g.L^j ≤ c*(309/100)^j := by gcongr; exact root.2.le
  have delta (j : ℕ) : c*g.L^j*(g.L-1) ≤ c*(309/100)^j*(309/100-1) := by
    apply mul_le_mul (upper j) (by linarith) (by linarith) (mul_nonneg hc (pow_nonneg (by norm_num) _))
  have a:=(upper e).trans_lt seed.1
  have b':=(delta e).trans_lt seed.2.1
  have c':=(delta (e+1)).trans_lt seed.2.2
  let f:=fun t => (b (n+2*t):ℝ)-c*g.L^(e+t)
  have h:=real_sub (real_stream n hn) (real_power g e c)
  have pos : ∀ t,0<f t := by
    apply positive_stream h
    · simpa [f] using sub_pos.mpr a
    · change (b n:ℝ)-c*g.L^e<(b (n+2):ℝ)-c*g.L^(e+1)
      rw [pow_succ]; linarith
    · change (b (n+2):ℝ)-c*g.L^(e+1)<(b (n+4):ℝ)-c*g.L^(e+2)
      rw [pow_succ g.L (e+1)]; linarith
  exact fun t => sub_pos.mp (pos t)

end Barker065026
