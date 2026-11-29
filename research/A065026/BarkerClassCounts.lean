import BarkerProductClasses

namespace Barker065026

theorem middle_product (g : Roots) (l : List ℕ) (good : ∀ i∈l,2 ≤ i)
    (all : ∀ i∈l,middleIndex i) : (2/3:ℝ)^l.length ≤ weight g (l.map b).prod := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    have p:=good i (.head ..)
    have nz : b i≠0 := (lt_of_lt_of_le (by omega : 0 < i) strict_b.le_apply).ne'
    have ok:=fun j hj => good j (.tail _ hj)
    specialize ih ok (fun j hj => all j (.tail _ hj))
    have f:=(middle_lower g i (all i (.head ..))).le
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,weight_mul g nz (product_positive l ok).ne']
    rw [mul_comm ((2/3:ℝ)^l.length)]
    exact mul_le_mul f ih (by positivity) (by linarith)

/-- In a product built entirely from strong and middle factors, at most one
more strong than middle factor is possible. A low target requires at least
four more middle factors than strong factors. -/
theorem class_count_inequalities (high mid : List ℕ) (n : ℕ) (tail : 17 ≤ n)
    (hs : ∀ i∈high,2 ≤ i ∧ strongIndex i) (ms : ∀ i∈mid,2 ≤ i ∧ middleIndex i)
    (hit : (high.map b).prod*(mid.map b).prod=b n) :
    high.length ≤ mid.length+1 ∧
      (¬strongIndex n → high.length+1 ≤ mid.length) ∧
      (¬strongIndex n → ¬middleIndex n → high.length+4 ≤ mid.length) := by
  have hl:=fun i hi => (hs i hi).1
  have ml:=fun i hi => (ms i hi).1
  have a:=strong_product roots high hl (fun i hi => (hs i hi).2)
  have b':=middle_product roots mid ml (fun i hi => (ms i hi).2)
  have lpos : 0<roots.L := by linarith [roots.large.1]
  have combine:=mul_le_mul a b' (by positivity) (by unfold weight; positivity)
  rw [←weight_mul roots (product_positive high hl).ne' (product_positive mid ml).ne',hit] at combine
  let t : ℝ := 3/2
  have pos (k : ℕ) : 0<t^k := by dsimp [t]; positivity
  have mono : Monotone (fun k : ℕ => t^k) := fun _ _ h => pow_le_pow_right₀ (by norm_num [t]) h
  have scale:=mul_le_mul_of_nonneg_right combine (pos mid.length).le
  have inverse : (2/3:ℝ)^mid.length*t^mid.length=1 := by rw [←mul_pow]; norm_num [t]
  rw [mul_assoc,inverse,mul_one] at scale
  change t^high.length ≤ weight roots (b n)*t^mid.length at scale
  refine ⟨?_,?_,?_⟩
  · by_contra! no
    have le:=mono (by omega : mid.length+2 ≤ high.length)
    have upper:=mul_lt_mul_of_pos_right (weight_tail_upper roots n tail) (pos mid.length)
    change t^(mid.length+2) ≤ t^high.length at le
    rw [pow_add] at le
    have sq : t^2=9/4 := by norm_num [t]
    rw [sq] at le; linarith
  · intro no
    by_contra! bad
    have le:=mono (by omega : mid.length ≤ high.length)
    have low:=(weight_classes roots n (by omega)).2 no
    have upper:=mul_lt_mul_of_pos_right low (pos mid.length)
    change t^mid.length ≤ t^high.length at le
    linarith [pos mid.length]
  · intro no midNo
    by_contra! bad
    have le:=mono (by omega : mid.length ≤ high.length+3)
    change t^mid.length ≤ t^(high.length+3) at le
    rw [pow_add] at le
    have cube : t^3=27/8 := by norm_num [t]
    rw [cube] at le
    have upper:=mul_lt_mul_of_pos_right (small_weight roots n (by omega) no midNo) (pos mid.length)
    linarith [pos high.length]

end Barker065026
