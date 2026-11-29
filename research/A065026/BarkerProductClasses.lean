import BarkerWeight

namespace Barker065026

theorem product_positive (l : List ℕ) (good : ∀ i∈l,2 ≤ i) : 0<(l.map b).prod := by
  induction l with
  | nil => decide
  | cons i l ih =>
    have p:=good i (.head ..)
    apply Nat.mul_pos (lt_of_lt_of_le (by omega : 0 < i) strict_b.le_apply)
    exact ih (fun j hj => good j (.tail _ hj))

theorem strong_product (g : Roots) (l : List ℕ) (good : ∀ i∈l,2 ≤ i)
    (all : ∀ i∈l,strongIndex i) : (3/2:ℝ)^l.length ≤ weight g (l.map b).prod := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    have p:=good i (.head ..)
    have nonzero : b i≠0 := (lt_of_lt_of_le (by omega : 0 < i) strict_b.le_apply).ne'
    have ok:=fun j hj => good j (.tail _ hj)
    specialize ih ok (fun j hj => all j (.tail _ hj))
    have f:=((weight_classes g i p).1 (all i (.head ..))).le
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,weight_mul g nonzero (product_positive l ok).ne']
    rw [mul_comm ((3/2:ℝ)^l.length)]
    exact mul_le_mul f ih (by positivity) (by linarith)

theorem weak_product (g : Roots) (l : List ℕ) (good : ∀ i∈l,2 ≤ i)
    (all : ∀ i∈l,¬strongIndex i) : weight g (l.map b).prod ≤ (3/4:ℝ)^l.length := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    have p:=good i (.head ..)
    have nonzero : b i≠0 := (lt_of_lt_of_le (by omega : 0 < i) strict_b.le_apply).ne'
    have ok:=fun j hj => good j (.tail _ hj)
    specialize ih ok (fun j hj => all j (.tail _ hj))
    have f:=((weight_classes g i p).2 (all i (.head ..))).le
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,weight_mul g nonzero (product_positive l ok).ne']
    rw [mul_comm ((3/4:ℝ)^l.length)]
    have lp : 0<g.L := by linarith [g.large.1]
    exact mul_le_mul f ih (by unfold weight; positivity) (by norm_num)

/-- Any product coincidence of any arity must include an index outside the
two specified residue classes and the listed initial exceptions. If the
target belongs to these classes, both kinds of factor must occur. -/
theorem any_arity_partition {l : List ℕ} {n : ℕ} (len : 2 ≤ l.length) (good : ∀ i∈l,2 ≤ i)
    (tail : 17 ≤ n) (hit : (l.map b).prod=b n) :
    (∃ i∈l,¬strongIndex i) ∧ (strongIndex n → ∃ i∈l,strongIndex i) := by
  classical
  constructor
  · by_contra! all
    have lower:=strong_product roots l good all
    rw [hit] at lower
    have upper:=weight_tail_upper roots n tail
    have p:=pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) len
    norm_num at p
    linarith
  · intro goodN
    by_contra! all
    have upper:=weak_product roots l good all
    rw [hit] at upper
    have low:=(weight_classes roots n (by omega)).1 goodN
    have small:=pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) ≤ 1) (n:=l.length)
    linarith

end Barker065026
