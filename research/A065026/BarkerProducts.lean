import BarkerMetric
import BarkerModes

namespace Barker065026

abbrev Factors := List (Bool × ℕ)

def levels (l : Factors) := (l.map Prod.snd).sum
def ys (l : Factors) := (l.map (fun h => h.1.toNat)).sum
def termsProduct (l : Factors) := (l.map fun h => value h.1 h.2).prod
noncomputable def scaledProduct (g : Roots) (l : Factors) := (l.map fun h => normalized g h.1 h.2).prod
noncomputable def ampProduct (z : ℝ) (l : Factors) := (l.map fun h => amp h.1 z).prod

theorem second_count (l : Factors) : ys l ≤ l.length := by
  induction l with
  | nil => decide
  | cons h ts ih => obtain ⟨e,k⟩ := h; cases e <;> simp_all [ys] <;> omega

theorem amp_product_form (g : Roots) (l : Factors) :
    ampProduct g.L l=ampl g^l.length*unitAt g.L^(ys l) := by
  induction l with
  | nil => simp [ampProduct,ys]
  | cons a l ih =>
    change amp a.1 g.L*ampProduct g.L l=ampl g^(l.length+1)*unitAt g.L^(a.1.toNat+ys l)
    rw [amp_factor,ih,pow_add,pow_succ]; unfold ampl; ring

theorem scaled_eq (g : Roots) (l : Factors) :
    scaledProduct g l*g.L^(levels l)=(termsProduct l:ℝ) := by
  have lp : 0<g.L := by linarith [g.large.1]
  induction l with
  | nil => simp [scaledProduct,termsProduct,levels]
  | cons a l ih =>
    change normalized g a.1 a.2*scaledProduct g l*g.L^(a.2+levels l)=((value a.1 a.2*termsProduct l:ℕ):ℝ)
    unfold normalized; push_cast; rw [pow_add,← ih]; field_simp [lp.ne']

theorem scaled_product_bounds (g : Roots) (l : Factors) :
    1 ≤ scaledProduct g l ∧ scaledProduct g l ≤ (2:ℝ)^(16*l.length) := by
  induction l with
  | nil => simp [scaledProduct]
  | cons a l ih =>
    have b := ratio_bounds g a.1 a.2
    change 1 ≤ normalized g a.1 a.2*scaledProduct g l ∧ normalized g a.1 a.2*scaledProduct g l ≤ (2:ℝ)^(16*(l.length+1))
    rw [Nat.mul_add,pow_add]; norm_num
    exact ⟨one_le_mul_of_one_le_of_one_le b.1 ih.1,by nlinarith [mul_le_mul b.2 ih.2 (by linarith : 0 ≤ scaledProduct g l) (by norm_num : (0:ℝ) ≤ 65536)]⟩

theorem abs_product_le {α : Type*} (F : α → ℝ) (U : ℝ) (hU : 0 ≤ U) (l : List α)
    (upper : ∀ a∈l,|F a| ≤ U) : |(l.map F).prod| ≤ U^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,abs_mul]
    rw [mul_comm (U^l.length)]
    exact mul_le_mul (upper a (.head ..)) (ih (fun i hi => upper i (.tail _ hi))) (abs_nonneg _) hU

theorem tail_decay (g : Roots) (e : Bool) {k z : ℕ} (big : 2*z ≤ k) :
    |normalized g e k-amp e g.L| * (2:ℝ)^z ≤ 65536 := by
  have powle := pow_le_pow_of_le_one (by norm_num : 0 ≤ (2/3:ℝ)) (by norm_num : (2/3:ℝ) ≤ 1) big
  have exp : (2/3:ℝ)^(2*z)*(2:ℝ)^z ≤ 1 := by
    rw [pow_mul,← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ (4000*(2/3:ℝ)^k)*(2:ℝ)^z := mul_le_mul_of_nonneg_right (ratio_error _ _ _) (by positivity)
    _ ≤ (4000*(2/3:ℝ)^(2*z))*(2:ℝ)^z := by gcongr
    _ ≤ _ := by linarith [show 4000*((2/3:ℝ)^(2*z)*(2:ℝ)^z) ≤ 4000*1 from mul_le_mul_of_nonneg_left exp (by norm_num)]

theorem product_error (g : Roots) (l : Factors) (z : ℕ) (all : ∀ a∈l,2*z ≤ a.2) :
    |scaledProduct g l-ampProduct g.L l| * (2:ℝ)^z ≤ (l.length:ℝ)*65536^l.length := by
  induction l with
  | nil => simp [scaledProduct,ampProduct]
  | cons a l ih =>
    let f := normalized g a.1 a.2; let c := amp a.1 g.L
    let F := scaledProduct g l; let C := ampProduct g.L l
    let w := (2:ℝ)^z
    have err : |F-C| * w ≤ (l.length:ℝ)*65536^l.length := ih (fun i hi => all i (.tail _ hi))
    have one : |f-c| * w ≤ 65536 := tail_decay _ _ (all a (.head ..))
    have fb : |f| ≤ 65536 := by have fb := ratio_bounds g a.1 a.2; rw [abs_of_nonneg (by dsimp [f]; linarith)] ; exact fb.2
    have cb : |C| ≤ 65536^l.length :=
      abs_product_le _ _ (by norm_num) l (fun h _ => by
        have cp := (coeff_bounds g h.1).1; rw [abs_of_nonneg (by linarith)]; linarith)
    have sub : f*F-c*C=f*(F-C)+(f-c)*C := by ring
    change |f*F-c*C| * w ≤ ((l.length+1:ℕ):ℝ)*65536^(l.length+1)
    rw [sub]; push_cast
    calc
      _ ≤ (|f*(F-C)| + |(f-c)*C|)*w := mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ = |f| * (|F-C| * w)+(|f-c| * w)*|C| := by rw [abs_mul,abs_mul]; ring
      _ ≤ 65536*((l.length:ℝ)*65536^l.length)+65536*65536^l.length :=
        add_le_add (mul_le_mul fb err (by positivity) (by norm_num))
          (mul_le_mul one cb (abs_nonneg _) (by norm_num))
      _ = _ := by rw [pow_succ]; ring

end Barker065026
