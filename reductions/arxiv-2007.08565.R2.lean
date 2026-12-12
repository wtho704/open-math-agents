import OMAStatements.S_arxiv_2007_08565
/-!
# A reduction of AMQ Conjecture 3.1 by the number of parallel classes

For a graph with N edges let e be the number of distinct pairs of endpoints.
Collapsing each parallel class to a single edge leaves a network of e links.
The count e is computed recursively by tracking whether the terminals are
directly adjacent. H1 is a finite problem for any fixed e. The other three
hypotheses concern coefficients when N is at least 65536 e^2.

Prove H2 by marking one or two factors in the network recurrence. For H3 and
H4 compare with the polynomial sum over forests D of (1+X)^(N-|D|).
The strongest form of Mason's theorem gives the required ratio inequalities
for the reference coefficients. H3 calls for an expansion of the loss near
the top degree. H4 concerns individual products on an interval of indices
where the total loss may be large. Separate local Lean proofs of H2 to H4
have been checked. H1 is the outstanding mathematical problem.

The analytic argument below proves an exponential moment estimate by
summing the one-sided bounds on log slopes in both directions. The resulting
variance control gives strict log-concavity near the top even after factorial
scaling. Neither such a variance estimate nor log-concavity of any mixture
is assumed in H2, H3 or H4.

Reference for the forest comparison
Anari, Liu, Oveis Gharan and Vinzant, arXiv 1811.01600, Theorem 1.2.
-/

open OMA.S_arxiv_2007_08565
namespace OMA.R_arxiv_2007_08565_R2
open Real Finset

variable {ι : Type*} {s : Finset ι} {p z : ι → ℝ}



theorem excess_bound {A a : ℝ} (hp : ∀ x ∈ s, 0 ≤ p x) (lo : ∀ x ∈ s, a < z x)
    (tail : ∀ t : ℝ, a ≤ t → ∑ x ∈ s with t ≤ z x, p x ≤ exp (A-t)) :
    ∑ x ∈ s, p x*(z x-a) ≤ exp (A-a) := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]; exact (exp_pos _).le
    obtain ⟨u,hu,hmin⟩ := exists_min_image s z hs
    let r := s.filter (fun x => z u < z x)
    have sub : r ⊆ s := filter_subset _ _
    have ss : r ⊂ s := (ssubset_iff_of_subset sub).mpr ⟨u,hu,by simp [r]⟩
    have step := ih r ss (a:=z u) (fun x hx => hp x (sub hx))
      (fun x hx => (mem_filter.mp hx).2) (by
        intro t ht
        exact (sum_le_sum_of_subset_of_nonneg
          (show r.filter (fun x => t ≤ z x) ⊆ s.filter (fun x => t ≤ z x) from
            fun x hx => mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
          (fun x hx _ => hp x (mem_filter.mp hx).1)).trans (tail t ((lo u hu).le.trans ht)))
    have mass := tail (z u) (lo u hu).le
    rw [show s.filter (fun x => z u ≤ z x) = s from filter_true_of_mem hmin] at mass
    have eq : ∑ x ∈ s, p x*(z x-a) =
        ∑ x ∈ r, p x*(z x-z u) + (∑ x ∈ s, p x)*(z u-a) := by
      unfold r
      rw [sum_filter,sum_mul,←sum_add_distrib]
      refine sum_congr rfl ?_
      intro x hx
      split
      · ring
      · rename_i h
        rw [le_antisymm (hmin x hx) (not_lt.mp h)];ring
    rw [eq]
    refine (add_le_add step (mul_le_mul_of_nonneg_right mass (sub_nonneg.mpr (lo u hu).le))).trans ?_
    have q := mul_le_mul_of_nonneg_left (add_one_le_exp (z u-a)) (exp_pos (A-z u)).le
    rw [←exp_add,show A-z u+(z u-a)=A-a by ring] at q
    linarith

theorem mean_bound {A : ℝ} (hA : 0 ≤ A) (hp : ∀ x ∈ s, 0 ≤ p x) (tot : ∑ x ∈ s, p x=1)
    (tail : ∀ t : ℝ, 0 ≤ t → ∑ x ∈ s with t ≤ z x, p x ≤ exp (A-t)) :
    ∑ x ∈ s, p x*z x ≤ A+1 := by
  classical
  let r := s.filter (fun x => A < z x)
  have sub : r ⊆ s := filter_subset _ _
  have m : ∑ x ∈ r, p x*(z x-A) ≤ exp (A-A) := by
    apply excess_bound (fun x hx => hp x (sub hx)) (fun x hx => (mem_filter.mp hx).2)
    intro t ht
    exact (sum_le_sum_of_subset_of_nonneg
      (show r.filter (fun x => t ≤ z x) ⊆ s.filter (fun x => t ≤ z x) from
        fun x hx => mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
      (fun x hx _ => hp x (mem_filter.mp hx).1)).trans (tail t (hA.trans ht))
  have l : ∑ x ∈ s, p x*z x ≤ (∑ x ∈ s, p x)*A+∑ x ∈ r, p x*(z x-A) := by
    unfold r; rw [sum_mul,sum_filter,←sum_add_distrib]
    refine sum_le_sum ?_
    intro x hx
    split
    · exact le_of_eq (by ring)
    · rename_i h; rw [add_zero]; exact mul_le_mul_of_nonneg_left (not_lt.mp h) (hp x hx)
  rw [tot,one_mul] at l
  simpa using l.trans (add_le_add_right m A)




theorem two_tails {F : ι → ℝ} {B L : ℝ}
    (hp : ∀ x ∈ s, 0 ≤ p x)
    (pos : ∑ x ∈ s, p x*exp (F x) ≤ exp B)
    (neg : ∑ x ∈ s, p x*exp (-F x) ≤ exp B)
    (q : Finset ι) (sub : q ⊆ s) (cut : ∀ x ∈ q, L ≤ |F x|) :
    ∑ x ∈ q, p x ≤ exp (log 2+B-L) := by
  rw [exp_sub,exp_add,exp_log (by norm_num : (0:ℝ)<2),le_div_iff₀ (exp_pos _),sum_mul]
  have comp : ∑ x ∈ q, p x * exp L ≤ ∑ x ∈ q, (p x*exp (F x)+p x*exp (-F x)) := by
    refine sum_le_sum ?_
    intro x hx
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x (sub hx))
    apply (exp_le_exp.mpr (cut x hx)).trans
    rcases le_total 0 (F x) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le
  rw [sum_add_distrib] at comp
  have a := (sum_le_sum_of_subset_of_nonneg (f:=fun x => p x*exp (F x)) sub
    (fun x hx _ => mul_nonneg (hp x hx) (exp_pos _).le)).trans pos
  have b := (sum_le_sum_of_subset_of_nonneg (f:=fun x => p x*exp (-F x)) sub
    (fun x hx _ => mul_nonneg (hp x hx) (exp_pos _).le)).trans neg
  linarith only [comp,a,b]

theorem round_shift {e k x : ℝ} (he : 1 ≤ e) (hk : 4096*e < k)
    (hx : 0 ≤ x) (small : x*k ≤ 14*e) :
    ∃ h : ℕ, (h:ℝ) ≤ k/4 ∧
    256*e*h*((h:ℝ)+1)/k^2-h*x ≤ 1/10 - x^2*k^2/(1024*e) := by
  have ep : 0 < e := by linarith
  have kp : 0 < k := by linarith
  let w := x*k^2/(512*e)
  let h := ⌊w⌋₊
  have wp : 0 ≤ w := by unfold w; positivity
  have hw : (h:ℝ) ≤ w := Nat.floor_le wp
  have hw' : w < (h:ℝ)+1 := Nat.lt_floor_add_one w
  have hb : w ≤ k/4 := by
    unfold w
    apply (div_le_iff₀ (by positivity : 0 < 512*e)).mpr
    linarith only [mul_le_mul_of_nonneg_right small kp.le,mul_pos ep kp]
  refine ⟨h,hw.trans hb,?_⟩
  have err : ((h:ℝ)-w)^2 ≤ 1 := by nlinarith
  have c : 256*e/k^2+x/2 ≤ 1/10 := by
    have a : x ≤ 1/100 := by
      apply le_of_mul_le_mul_right _ kp
      linarith
    have b : 256*e/k^2 ≤ 1/100 := by
      apply (div_le_iff₀ (by positivity : 0 < k^2)).mpr
      nlinarith only [hk,he]
    linarith
  have main : 256*e*h*((h:ℝ)+1)/k^2-h*x+x^2*k^2/(1024*e)
      = (256*e/k^2)*(((h:ℝ)-w)^2+h) := by
    unfold w; field_simp; ring
  have r := mul_le_mul_of_nonneg_left (add_le_add err hw)
    (show 0 ≤ 256*e/k^2 by positivity)
  have eq : 256*e/k^2*(1+w)=256*e/k^2+x/2 := by unfold w; field_simp; ring
  rw [eq] at r
  linarith only [main,r,c]




theorem slope_moment {e k L : ℝ} (he : 1 ≤ e) (hk : 4096*e < k) (hL : 0 ≤ L)
    (hp : ∀ x ∈ s, 0 ≤ p x) (tot : ∑ x ∈ s, p x = 1)
    (small : ∀ x ∈ s, |z x| * k ≤ 14*e)
    (mgf : ∀ h : ℕ, (h:ℝ) ≤ k/4 →
      (∑ x ∈ s, p x * exp (h*z x) ≤ exp (L + 256*e*h*((h:ℝ)+1)/k^2)) ∧
      (∑ x ∈ s, p x * exp (-(h*z x)) ≤ exp (L + 256*e*h*((h:ℝ)+1)/k^2))) :
    ∑ x ∈ s, p x*((z x)^2*k^2) ≤ 1024*e*(2+L) := by
  classical
  have ep : 0 < e := by linarith
  let Y (x : ι) := (z x)^2*k^2/(1024*e)
  have tail : ∀ t : ℝ, 0 ≤ t → ∑ x ∈ s with t ≤ Y x, p x ≤ exp (log 2+1/10+L-t) := by
    intro t _
    let q := s.filter (fun x => t ≤ Y x)
    change ∑ x ∈ q, p x ≤ _
    rcases q.eq_empty_or_nonempty with hq|hq
    · rw [hq,sum_empty]; exact (exp_pos _).le
    obtain ⟨a,ha,amin⟩ := exists_min_image q (fun x => |z x|) hq
    obtain ⟨sa,ta⟩ := mem_filter.mp ha
    obtain ⟨h,hh,err⟩ := round_shift he hk (abs_nonneg _) (small a sa)
    obtain ⟨pos,neg⟩ := mgf h hh
    refine (two_tails (F:=fun x => h*z x) (L:=(h:ℝ)*|z a|) hp pos neg q (filter_subset _ _) ?_).trans ?_
    · intro x hx
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h)]
      exact mul_le_mul_of_nonneg_left (amin x hx) (Nat.cast_nonneg _)
    · apply exp_le_exp.mpr
      rw [sq_abs] at err
      unfold Y at ta
      linarith only [ta,err]
  have A : 0 ≤ log 2 + 1/10 + L := by
    have := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    linarith
  have b := mean_bound A hp tot tail
  have c : (∑ x ∈ s, p x*((z x)^2*k^2))/(1024*e) = ∑ x ∈ s, p x*Y x := by
    rw [sum_div]; simp only [Y,mul_div_assoc]
  rw [mul_comm (1024*e),←div_le_iff₀ (by positivity : 0 < 1024*e),c]
  linarith only [b,log_two_lt_d9]

theorem variance_from_center {f : ι → ℝ} (a : ℝ) (hp : ∑ x ∈ s, p x = 1) :
    let m := ∑ x ∈ s, p x*f x
    ∑ x ∈ s, p x*(f x-m)^2 ≤ ∑ x ∈ s, p x*(f x-a)^2 := by
  intro m
  have eq : ∑ x ∈ s, p x*(f x-a)^2 =
      ∑ x ∈ s, p x*(f x-m)^2 + (m-a)^2 := by
    calc
      _ = ∑ x ∈ s, (p x*(f x-m)^2+2*(m-a)*(p x*f x)+(a^2-m^2)*p x) := by
        refine sum_congr rfl ?_;intros;ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,hp]
        unfold m;ring
  rw [eq]
  exact le_add_of_nonneg_right (sq_nonneg _)




theorem log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (log a - log b)*b ≤ a-b := by
  have x := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne',le_sub_iff_add_le] at x
  linarith only [(le_div_iff₀ hb).mp x]

theorem ratio_pair {a b m M : ℝ} (ap : 0 < a) (bp : 0 < b)
    (ma : m ≤ a) (mb : m ≤ b) (aM : a ≤ M) (bM : b ≤ M) :
    m*|log a-log b| ≤ |a-b| ∧ |a-b| ≤ M*|log a-log b| := by
  have l := log_tangent ap bp
  have r := log_tangent bp ap
  rcases le_total b a with d|d
  · have h := Real.log_le_log bp d
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr d)]
    constructor
    · linarith only [l,mul_le_mul_of_nonneg_left mb (sub_nonneg.mpr h)]
    · linarith only [r,mul_le_mul_of_nonneg_left aM (sub_nonneg.mpr h)]
  · have h := Real.log_le_log ap d
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr d)]
    constructor
    · linarith only [r,mul_le_mul_of_nonneg_left ma (sub_nonneg.mpr h)]
    · linarith only [l,mul_le_mul_of_nonneg_left bM (sub_nonneg.mpr h)]

theorem ratio_control {a b k e : ℝ} (he : 1 ≤ e) (hk : 4096*e < k)
    (ha : |a-k| ≤ 12*e) (hb : |b-k| ≤ e) :
    |log a-log b| * k ≤ 14*e ∧ (a-b)^2 ≤ (121:ℝ)/100 * ((log a-log b)^2*k^2) := by
  rw [abs_le] at ha hb
  obtain ⟨l,r⟩ := ratio_pair (a:=a) (b:=b) (m:=0.99*k) (M:=1.1*k)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  constructor
  · have ab : |a-b| ≤ 13*e := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  · have bnd := pow_le_pow_left₀ (abs_nonneg _) r 2
    rw [sq_abs,mul_pow,sq_abs] at bnd
    linarith only [bnd]

theorem variance_bound {e k L β : ℝ} (he : 1 ≤ e) (hk : 4096*e < k) (hL : 0 ≤ L)
    (hp : ∀ x ∈ s, 0 ≤ p x) (tot : ∑ x ∈ s, p x = 1)
    (small : ∀ x ∈ s, |z x-k| ≤ 12*e) (hb : |β-k| ≤ e)
    (mgf : ∀ h : ℕ, (h:ℝ) ≤ k/4 →
      (∑ x ∈ s, p x * exp (h*(log (z x)-log β)) ≤ exp (L + 256*e*h*((h:ℝ)+1)/k^2)) ∧
      (∑ x ∈ s, p x * exp (-(h*(log (z x)-log β))) ≤ exp (L + 256*e*h*((h:ℝ)+1)/k^2))) :
    let m := ∑ x ∈ s, p x*z x
    ∑ x ∈ s, p x*(z x-m)^2 ≤ 1280*e*(2+L) := by
  have cc := fun x hx => ratio_control he hk (small x hx) hb
  have a := slope_moment (z:=fun x => log (z x)-log β) he hk hL hp tot
    (fun x hx => (cc x hx).1) mgf
  refine (variance_from_center β tot).trans ?_
  have b : ∑ x ∈ s, p x*(z x-β)^2 ≤ (121:ℝ)/100 *
      ∑ x ∈ s, p x*((log (z x)-log β)^2*k^2) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro x hx
    rw [mul_left_comm ((121:ℝ)/100)]
    exact mul_le_mul_of_nonneg_left (cc x hx).2 (hp x hx)
  linarith only [a,b,mul_pos (by linarith : 0 < e) (by linarith : 0 < 2+L)]




/-- One-sided control on the change of the relative log slope. -/
theorem relative_step {e k l A D B F : ℝ}
    (he : 1 ≤ e) (hk : 4096*e < k) (hl : 3*k/4 ≤ l)
    (ha : |A-l| ≤ 12*e) (hd : |D-(l-1)| ≤ 12*e)
    (curv : -200*e ≤ A*(D-A+1))
    (hb : 0 < B) (hf : 0 < F) (ulc : l*F ≤ (l-1)*B) :
    log A-log B ≤ log D-log F+512*e/k^2 := by
  rw [abs_le] at ha hd
  have ep : 0 < e := by linarith
  have kp : 0 < k := by linarith
  have lp : 0 < l := by linarith
  have lm : 0 < l-1 := by linarith
  have a : 0.7*k ≤ A := by linarith
  have d : 0.7*k ≤ D := by linarith
  have ap : 0 < A := by linarith
  have dp : 0 < D := by linarith
  have ratio := Real.log_le_log (mul_pos lp hf) ulc
  rw [Real.log_mul lp.ne' hf.ne',Real.log_mul lm.ne' hb.ne'] at ratio
  have x := log_tangent (mul_pos ap lm) (mul_pos dp lp)
  rw [Real.log_mul ap.ne' lm.ne',Real.log_mul dp.ne' lp.ne'] at x
  have loss : (A*(l-1)-D*l)*A ≤ 224*e*l := by
    linarith only [mul_le_mul_of_nonneg_left curv lp.le,
      mul_le_mul_of_nonneg_left ha.1 ap.le,
      mul_le_mul_of_nonneg_left (show A ≤ 2*l by linarith) ep.le]
  have prod : 0.49*k^2 ≤ A*D := by
    linarith only [mul_le_mul a d (by positivity) ap.le]
  have bound : 224*e*l ≤ (512*e/k^2)*(D*l)*A := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos kp)]
    linarith only [mul_le_mul_of_nonneg_right prod (mul_nonneg ep.le lp.le),
      mul_nonneg (sq_nonneg k) (mul_nonneg ep.le lp.le)]
  have z := ((mul_le_mul_of_nonneg_right x ap.le).trans loss).trans bound
  have y := le_of_mul_le_mul_right (le_of_mul_le_mul_right z ap) (mul_pos dp lp)
  linarith only [ratio,y]

/-- Summing forward from the center. -/
theorem grow_right (x f : ℕ → ℝ) (h : ℕ) {c : ℝ} (cp : 0 ≤ c)
    (step : ∀ a < h, x a ≤ x (a+1)+2*c)
    (slope : ∀ a < h, f (a+1)-f a=x a) :
    f 0+h*x 0-c*h*((h:ℝ)+1) ≤ f h := by
  have iter : ∀ a ≤ h, x 0 ≤ x a+2*c*a ∧
      f 0+a*x 0-c*a*((a:ℝ)+1) ≤ f a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro hh
      obtain ⟨p,q⟩ := ih (by omega)
      push_cast
      constructor
      · linarith only [p,step a hh]
      · linarith only [p,q,slope a hh,cp]
  exact (iter h le_rfl).2

/-- Summing backward, parametrized by the distance from the center. -/
theorem grow_left (x f : ℕ → ℝ) (h : ℕ) {c : ℝ}
    (step : ∀ a < h, x (a+1) ≤ x a+2*c)
    (slope : ∀ a < h, f a-f (a+1)=x (a+1)) :
    f 0-h*x 0-c*h*((h:ℝ)+1) ≤ f h := by
  have iter : ∀ a ≤ h, x a ≤ x 0+2*c*a ∧
      f 0-a*x 0-c*a*((a:ℝ)+1) ≤ f a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro hh
      obtain ⟨p,q⟩ := ih (by omega)
      push_cast
      constructor
      · linarith only [p,step a hh]
      · linarith only [p,q,slope a hh,step a hh]
  exact (iter h le_rfl).2




theorem weight_transfer {L c : ℝ} {A B : ι → ℝ}
    (pa : ∀ x ∈ s, 0 < A x) (pb : ∀ x ∈ s, 0 < B x)
    (mass : ∑ x ∈ s, B x ≤ 1)
    (center : ∀ x ∈ s, p x ≤ exp L * A x)
    (shift : ∀ x ∈ s, log (A x)+z x-c ≤ log (B x)) :
    ∑ x ∈ s, p x*exp (z x) ≤ exp (L+c) := by
  have sumB := mul_le_mul_of_nonneg_left mass (exp_pos (L+c)).le
  rw [mul_one] at sumB
  apply le_trans _ sumB
  rw [mul_sum]
  refine sum_le_sum ?_
  intro x hx
  have b := exp_le_exp.mpr (sub_le_iff_le_add.mp (shift x hx))
  rw [exp_add,exp_add,exp_log (pa x hx),exp_log (pb x hx)] at b
  refine (mul_le_mul_of_nonneg_right (center x hx) (exp_pos _).le).trans ?_
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_left b (exp_pos L).le]

theorem two_shifts (x f : ℤ → ℝ) (h : ℕ) {c : ℝ} (cp : 0 ≤ c)
    (step : ∀ a : ℤ, -(h:ℤ) ≤ a → a < h → x a ≤ x (a+1)+2*c)
    (slope : ∀ a : ℤ, -(h:ℤ) ≤ a → a < h → f (a+1)-f a=x a) :
    f 0+h*x 0-c*h*((h:ℝ)+1) ≤ f h ∧
    f 0+ -(h*x 0)-c*h*((h:ℝ)+1) ≤ f (-(h:ℤ)) := by
  have pos := grow_right (fun i => x i) (fun i => f i) h cp
    (fun a ha => by push_cast; exact step a (by omega) (by omega))
    (fun a ha => by push_cast; exact slope a (by omega) (by omega))
  have neg := grow_left (fun i => x (-(i:ℤ))) (fun i => f (-(i:ℤ))) h (c:=c)
    (fun a ha => by
      have y := step (-(↑(a+1):ℤ)) (by omega) (by omega)
      rw [show -(↑(a+1):ℤ)+1 = -(a:ℤ) by omega] at y
      exact y)
    (fun a ha => by
      have y := slope (-(↑(a+1):ℤ)) (by omega) (by omega)
      rw [show -(↑(a+1):ℤ)+1 = -(a:ℤ) by omega] at y
      exact y)
  simpa only [Nat.cast_zero,neg_zero,sub_eq_add_neg] using And.intro pos neg

theorem window_moment {e k L : ℝ} {A X : ι → ℤ → ℝ}
    (he : 1 ≤ e) (hk : 4096*e < k)
    (center : ∀ x ∈ s, p x ≤ exp L * A x 0)
    (pos : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, 0 < A x a)
    (mass : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∑ x ∈ s, A x a ≤ 1)
    (local_step : ∀ x ∈ s, ∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      X x a ≤ X x (a+1)+512*e/k^2 ∧ log (A x (a+1))-log (A x a)=X x a)
    (h : ℕ) (hh : (h:ℝ) ≤ k/4) :
    (∑ x ∈ s, p x * exp (h*X x 0) ≤ exp (L + 256*e*h*((h:ℝ)+1)/k^2)) ∧
    (∑ x ∈ s, p x * exp (-(h*X x 0)) ≤ exp (L + 256*e*h*((h:ℝ)+1)/k^2)) := by
  let c := 256*e/k^2
  have cp : 0 ≤ c := by
    unfold c
    have : 0 < e := by linarith
    positivity
  have w (a : ℤ) (l : -(h:ℤ) ≤ a) (r : a < h) :
      -(k/4) ≤ (a:ℝ) ∧ (a:ℝ)+1 ≤ k/4 := by
    have bl : -(h:ℝ) ≤ a := by exact_mod_cast l
    have br : (a:ℝ)+1 ≤ h := by exact_mod_cast (show a+1 ≤ (h:ℤ) by omega)
    constructor <;> linarith
  have shift := fun x hx => two_shifts (X x) (fun i => log (A x i)) h cp
    (fun a l r => by
      rw [show 2*c=512*e/k^2 by unfold c;ring]
      exact (local_step x hx a (w a l r).1 (w a l r).2).1)
    (fun a l r => (local_step x hx a (w a l r).1 (w a l r).2).2)
  have zh : |((0:ℤ):ℝ)| ≤ k/4 := by norm_num;linarith
  have ph : |((h:ℤ):ℝ)| ≤ k/4 := by simpa using hh
  have nh : |((-(h:ℤ):ℤ):ℝ)| ≤ k/4 := by simpa using hh
  rw [show 256*e*h*((h:ℝ)+1)/k^2=c*h*((h:ℝ)+1) by unfold c;ring]
  exact ⟨weight_transfer (pos 0 zh) (pos _ ph) (mass _ ph) center (fun x hx => (shift x hx).1),
    weight_transfer (pos 0 zh) (pos _ nh) (mass _ nh) center (fun x hx => (shift x hx).2)⟩




/-- Compare two families on the integer interval |a| ≤ k/4. A is the ratio of
one term to the reference sum, X is that term's slope, and β the reference slope.
The p weights use the actual sum at the center of the interval. -/
theorem window_variance {e k L : ℝ} {A X : ι → ℤ → ℝ} {β : ℤ → ℝ}
    (he : 1 ≤ e) (hk : 4096*e < k) (hL : 0 ≤ L)
    (hp : ∀ x ∈ s, 0 ≤ p x) (tot : ∑ x ∈ s, p x = 1)
    (center : ∀ x ∈ s, p x ≤ exp L * A x 0)
    (pos : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, 0 < A x a)
    (mass : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∑ x ∈ s, A x a ≤ 1)
    (slope : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, |X x a-(k-a)| ≤ 12*e)
    (ref : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → |β a-(k-a)| ≤ e)
    (ulc : ∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      (k-a)*β (a+1) ≤ (k-a-1)*β a)
    (link : ∀ x ∈ s, ∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      A x (a+1)*β a=A x a*X x a ∧ -200*e ≤ X x a*(X x (a+1)-X x a+1)) :
    let m := ∑ x ∈ s, p x*X x 0
    ∑ x ∈ s, p x*(X x 0-m)^2 ≤ 1280*e*(2+L) := by
  have z : |((0:ℤ):ℝ)| ≤ k/4 := by norm_num;linarith
  apply variance_bound (z:=fun x => X x 0) (β:=β 0) he hk hL hp tot
    (fun x hx => by simpa using slope 0 z x hx) (by simpa using ref 0 z)
  refine window_moment (X:=fun x a => log (X x a) - log (β a)) he hk center pos mass ?_
  intro x hx a l r
  have u : |(a:ℝ)| ≤ k/4 := abs_le.mpr ⟨l,by linarith⟩
  have v : |((a+1:ℤ):ℝ)| ≤ k/4 := by push_cast; exact abs_le.mpr ⟨by linarith,r⟩
  have hA := slope a u x hx
  have hD := slope (a+1) v x hx
  have hB := ref a u
  have hF := ref (a+1) v
  rw [Int.cast_add,Int.cast_one,← sub_sub] at hD hF
  have bp : 0 < β a := by linarith [(abs_le.mp hB).1]
  have fp : 0 < β (a+1) := by linarith [(abs_le.mp hF).1]
  have ap : 0 < X x a := by linarith [(abs_le.mp hA).1]
  obtain ⟨eq,curv⟩ := link x hx a l r
  constructor
  · exact relative_step he hk (by linarith) hA hD curv bp fp (ulc a l r)
  · have y := congrArg Real.log eq
    rw [Real.log_mul (pos _ v x hx).ne' bp.ne',Real.log_mul (pos _ u x hx).ne' ap.ne'] at y
    linarith only [y]

theorem end_arithmetic {e k N : ℝ} (he : 1 ≤ e) (hk : 4096*e < k)
    (hn : 65536*e^2 ≤ N) :
    200*e+1280*e*(2+4*e*k/N)<k-12*e := by
  have ep : 0 < e := by linarith
  have kp : 0 < k := by linarith
  have np : 0 < N := by nlinarith
  apply lt_of_mul_lt_mul_right _ np.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hn kp.le,
    mul_lt_mul_of_pos_right hk np,mul_pos kp np]




theorem mix_curvature (tot : ∑ x ∈ s, p x = 1) (f g : ι → ℝ) :
    let m := ∑ x ∈ s, p x*f x
    ∑ x ∈ s, p x*(f x*(g x-f x+1)) + ∑ x ∈ s, p x*(f x-m)^2 =
      ∑ x ∈ s, p x*(f x*g x) - m^2 + m := by
  intro m
  calc
    _ = ∑ x ∈ s, (p x*(f x*g x) + (1-2*m)*(p x*f x) + m^2*p x) := by
      rw [←sum_add_distrib]
      refine sum_congr rfl ?_;intros;ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,tot]
      unfold m;ring

theorem mix_bound {e k N : ℝ} (he : 1 ≤ e) (hk : 4096*e < k) (hn : 65536*e^2 ≤ N)
    (hp : ∀ x ∈ s, 0 ≤ p x) (tot : ∑ x ∈ s, p x = 1) {f g : ι → ℝ}
    (slope : ∀ x ∈ s, |f x-k| ≤ 12*e)
    (curv : ∀ x ∈ s, f x*(g x-f x+1) ≤ 200*e)
    (variance : let m := ∑ x ∈ s, p x*f x
                ∑ x ∈ s, p x*(f x-m)^2 ≤ 1280*e*(2+4*e*k/N)) :
    ∑ x ∈ s, p x*(f x*g x) < (∑ x ∈ s, p x*f x)^2 := by
  have lower : k-12*e ≤ ∑ x ∈ s, p x*f x := by
    calc
      _ = (∑ x ∈ s, p x)*(k-12*e) := by rw [tot,one_mul]
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
          (by linarith only [(abs_le.mp (slope x hx)).1]) (hp x hx))
  have upper : ∑ x ∈ s, p x*(f x*(g x-f x+1)) ≤ 200*e := by
    have t := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (curv x hx) (hp x hx))
    rw [←sum_mul,tot,one_mul] at t
    exact t
  have r := mix_curvature tot f g
  dsimp only at variance r
  linarith only [upper,variance,r,lower,end_arithmetic he hk hn]

theorem mix_low {e : ℝ} (hp : ∀ x ∈ s, 0 ≤ p x) (tot : ∑ x ∈ s, p x = 1)
    {f g : ι → ℝ} (curv : ∀ x ∈ s, -200*e ≤ f x*(g x-f x+1)) :
    let m := ∑ x ∈ s, p x*f x;
    -200*e ≤ ∑ x ∈ s, p x*(f x*g x) - m^2 + m := by
  intro m
  have t := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (curv x hx) (hp x hx))
  rw [←sum_mul,tot,one_mul] at t
  change -200*e ≤ (∑ x ∈ s, p x*(f x*g x)) - (∑ x ∈ s, p x*f x)^2 + (∑ x ∈ s, p x*f x)
  rw [←mix_curvature tot f g]
  exact t.trans (le_add_of_nonneg_right (sum_nonneg (fun x hx => mul_nonneg (hp x hx) (sq_nonneg _))))




theorem center_products {a b c j : ℝ} (ha : 0 < a) (hj : 0 < j)
    {f g u v w : ι → ℝ}
    (a1 : ∑ x ∈ s, v x=b) (a2 : ∑ x ∈ s, w x=c)
    (eq : ∀ x ∈ s, f x*u x=j*v x ∧ g x*v x=(j+1)*w x)
    (h : ∑ x ∈ s, u x/a*(f x*g x) < (∑ x ∈ s, u x/a*f x)^2) :
    (j+1)*a*c<j*b^2 := by
  have l : ∑ x ∈ s, u x/a*(f x*g x) = j*(j+1)*c/a := by
    rw [←a2,Finset.mul_sum,Finset.sum_div]
    refine sum_congr rfl ?_
    intro x hx
    rw [mul_assoc j (j+1),←(eq x hx).2,mul_comm (g x) (v x),←mul_assoc j (v x),←(eq x hx).1]
    ring
  have r : ∑ x ∈ s, u x/a*f x = j*b/a := by
    rw [←a1,Finset.mul_sum,Finset.sum_div]
    refine sum_congr rfl ?_
    intro x hx
    rw [←(eq x hx).1]
    ring
  rw [l,r] at h
  field_simp at h
  linarith only [h]

theorem relative_link {U V A B X Y r : ℝ} (ap : 0 < A) (bp : 0 < B)
    (f : X*U=r*V) (g : Y*A=r*B) : V/B*Y=U/A*X := by
  field_simp
  linarith only [congrArg (fun z => V*z) g,congrArg (fun z => B*z) f]

/-- A comparison with a dominating sequence around the index j-1.
Here k=N-j+1. The ratio conditions are used on |a| ≤ k/4.
The conclusion is strict log-concavity of the factorially scaled coefficients. -/
theorem quadratic_window {e k N j : ℝ} {T X : ι → ℤ → ℝ} {G β : ℤ → ℝ}
    (P : ℤ → ℝ)
    (he : 1 ≤ e) (hk : 4096*e < k) (hn : 65536*e^2 ≤ N) (hj : 0 < j)
    (hP : 0 < P 0) (center : G 0 ≤ exp (4*e*k/N) * P 0)
    (terms : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → (∑ x ∈ s, T x a) = P a ∧ P a ≤ G a ∧ 0 < G a)
    (pos : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, 0 < T x a)
    (slope : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, |X x a-(k-a)| ≤ 12*e)
    (ref : ∀ a : ℤ, |(a:ℝ)| ≤ k/4 → |β a-(k-a)| ≤ e)
    (ulc : ∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      (k-a)*β (a+1) ≤ (k-a-1)*β a ∧ β a*G a=(j+a)*G (a+1))
    (link : ∀ x ∈ s, ∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      X x a*T x a=(j+a)*T x (a+1) ∧ |X x a*(X x (a+1)-X x a+1)| ≤ 200*e) :
    (j+1)*P 0*P 2<j*(P 1)^2 := by
  have ep : 0 < e := by linarith
  have kp : 0 < k := by linarith
  have np : 0 < N := by nlinarith
  have z : |((0:ℤ):ℝ)| ≤ k/4 := by norm_num;linarith
  have o : |((1:ℤ):ℝ)| ≤ k/4 := by norm_num;linarith
  have d : |((2:ℤ):ℝ)| ≤ k/4 := by norm_num;linarith
  let p := fun x => T x 0/P 0
  let A := fun x a => T x a/G a
  have hp : ∀ x ∈ s, 0 ≤ p x := fun x hx => (div_pos (pos 0 z x hx) hP).le
  have tot : ∑ x ∈ s, p x=1 := by
    unfold p;rw [←sum_div,(terms _ z).1,div_self hP.ne']
  have var := window_variance (A:=A) (L:=4*e*k/N) (X:=X) (β:=β)
    he hk (by positivity) hp tot (by
      intro x hx
      unfold p A
      have g := (terms _ z).2.2
      field_simp
      linarith only [mul_le_mul_of_nonneg_left center (pos _ z x hx).le])
    (fun a h x hx => div_pos (pos _ h x hx) (terms _ h).2.2)
    (by
      intro a h
      obtain ⟨t,l,g⟩ := terms a h
      unfold A
      rw [←sum_div,t,div_le_iff₀ g,one_mul]
      exact l)
    slope ref (fun a l r => (ulc a l r).1) (by
      intro x hx a l r
      have u : |(a:ℝ)| ≤ k/4 := abs_le.mpr ⟨l,by linarith⟩
      have v : |((a+1:ℤ):ℝ)| ≤ k/4 := by push_cast;exact abs_le.mpr ⟨by linarith,r⟩
      obtain ⟨eq,curv⟩ := link x hx a l r
      exact ⟨relative_link (terms _ u).2.2 (terms _ v).2.2 eq (ulc a l r).2,by simpa only [neg_mul] using (abs_le.mp curv).1⟩)
  have c (x) (hx : x ∈ s) := link x hx 0 (by norm_num;linarith) (by norm_num;linarith)
  have d' (x) (hx : x ∈ s) := link x hx 1 (by norm_num;linarith) (by norm_num;linarith)
  have ans := mix_bound (f:=fun x => X x 0) (g:=fun x => X x 1)
    he hk hn hp tot (fun x hx => by simpa using slope 0 z x hx)
    (fun x hx => (abs_le.mp (c x hx).2).2) var
  exact center_products hP hj (terms 1 o).1 (terms 2 d).1
    (fun x hx => ⟨by simpa using (c x hx).1,by simpa using (d' x hx).1⟩) ans




theorem small_fraction {k e N G R : ℝ} (he : 1 ≤ e) (hk : 2 ≤ k)
    (ku : k ≤ 4096*e) (hn : 65536*e^2 ≤ N) (gp : 0 < G)
    (hr : R*(N-e) ≤ 2*e*k*G) :
    (k+212*e)*R<k/4*G := by
  have ep : 0 < e := by linarith
  have kp : 0 < k := by linarith
  have q : 8*e*(k+212*e) < N-e := by
    nlinarith only [mul_le_mul_of_nonneg_left ku ep.le,hn,he]
  have ne : 0 < N-e := by linarith [show 0 < 8*e*(k+212*e) by positivity]
  apply lt_of_mul_lt_mul_right _ ne.le
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ k+212*e by positivity),
    mul_lt_mul_of_pos_right q (mul_pos kp gp)]

theorem forest_gap {j k G H I β : ℝ} (kp : 2 ≤ k) (gp : 0 < G)
    (be : β*G=j*H) (low : k/2 ≤ β)
    (ulc : k*(j+1)*I ≤ (k-1)*β*H) (jp : 0 < j) :
    j*(j+1)*I-2*β*j*H+β^2*G ≤ -(k/4)*G := by
  have bp : 0 < β := by linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < k)
  linarith only [mul_le_mul_of_nonneg_left ulc jp.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ k/2) low 2) gp.le,
    congrArg (fun z => β*k*z) be,congrArg (fun z => β*z) be]

theorem error_gap {e k j β : ℝ} {u v w f g : ι → ℝ}
    (eq : ∀ x ∈ s, 0 ≤ u x ∧ j*v x=f x*u x ∧ (j+1)*w x=g x*v x ∧
      f x ≤ k+12*e ∧ -200*e ≤ f x*(g x-f x+1)) :
    -(k+212*e)*(∑ x ∈ s, u x) ≤
      j*(j+1)*(∑ x ∈ s, w x)-2*β*j*(∑ x ∈ s, v x)+β^2*(∑ x ∈ s, u x) := by
  rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨hp,l,r,b,h⟩ := eq x hx
  have a : -(k+212*e) ≤ f x*g x-2*β*f x+β^2 := by
    linarith only [b,h,sq_nonneg (f x-β)]
  linarith only [mul_le_mul_of_nonneg_right a hp,congrArg (fun c => g x*c) l,
    congrArg (fun c => 2*β*c) l,congrArg (fun c => j*c) r]

/-- The uppermost coefficients, allowing zeros in the rejected terms. -/
theorem quadratic_top {e k N j β a b c G H I : ℝ} {u v w f g : ι → ℝ}
    (he : 1 ≤ e) (hk : 2 ≤ k) (ku : k ≤ 4096*e) (hn : 65536*e^2 ≤ N)
    (jp : 0 < j) (ap : 0 < a) (gp : 0 < G)
    (be : β*G=j*H) (low : k/2 ≤ β) (ulc : k*(j+1)*I ≤ (k-1)*β*H)
    (hr : (G-a)*(N-e) ≤ 2*e*k*G)
    (sa : ∑ x ∈ s, u x=G-a) (sb : ∑ x ∈ s, v x=H-b) (sc : ∑ x ∈ s, w x=I-c)
    (eq : ∀ x ∈ s, 0 ≤ u x ∧ j*v x=f x*u x ∧ (j+1)*w x=g x*v x ∧
      f x ≤ k+12*e ∧ -200*e ≤ f x*(g x-f x+1)) :
    (j+1)*a*c<j*b^2 := by
  have x := small_fraction he hk ku hn gp hr
  have y := forest_gap hk gp be low ulc jp
  have z := error_gap (β:=β) eq
  rw [sa,sb,sc] at z
  have d : j*(j+1)*c-2*β*j*b+β^2*a < 0 := by linarith only [x,y,z]
  apply lt_of_mul_lt_mul_right _ jp.le
  linarith only [mul_neg_of_neg_of_pos d ap,sq_nonneg (j*b-β*a)]




/-- The initial segment from bounds on the two successive slopes. -/
theorem quadratic_bottom {e N j a b c : ℝ} (he : 1 ≤ e) (hn : 65536*e^2 ≤ N)
    (hj : 1 ≤ j) (lo : j < 4*e+4) (ap : 0 < a) (bp : 0 < b)
    (first : |j*b-(N-j+1)*a| ≤ 2*e*a)
    (next : |(j+1)*c-(N-j)*b| ≤ 2*e*b) :
    a*c<b^2 := by
  have t : 2*e*(2*j+1)<N+1 := by
    nlinarith only [he,hn,mul_le_mul_of_nonneg_left lo.le (by linarith : 0 ≤ e)]
  have jp : 0 < j := by linarith
  apply lt_of_mul_lt_mul_right _ (mul_nonneg jp.le (show 0 ≤ j+1 by linarith))
  linarith only [mul_lt_mul_of_pos_right t (mul_pos ap bp),
    mul_le_mul_of_nonneg_right (abs_le.mp first).1 (show 0 ≤ (j+1)*b by positivity),
    mul_le_mul_of_nonneg_right (abs_le.mp next).2 (show 0 ≤ j*a by positivity)]

/-- A second marked derivative bound is sufficient in the middle. -/
theorem quadratic_middle {e N j a b c : ℝ} (he : 1 ≤ e) (hn : 65536*e^2 ≤ N)
    (hj : 1 ≤ j) (high : N/8 ≤ N-j+1) (ap : 0 < a)
    (first : |j*b-(N-j+1)*a| ≤ 2*e*a)
    (second :
      (j*((j+1)*c-(N-j)*b)-(N-j+1)*(j*b-(N-j+1)*a))*j ≤ 72*e^2*N*a) :
    a*c < b^2 := by
  let k := N-j+1
  have h : N/8 ≤ k := high
  have total : N+1 = k+j := by unfold k; ring
  have kg : 288*e^2 < k := by nlinarith only [he,hn,h]
  have np : 0 < N := by nlinarith
  have kp : 0 < k := by linarith
  have jp : 0 < j := by linarith
  have low : k*a/2 < j*b := by
    have q : 2*e < k/2 := by nlinarith only [he,kg]
    have p := (abs_le.mp first).1
    rw [←show k=N-j+1 from rfl] at p
    linarith only [p,mul_lt_mul_of_pos_right q ap]
  have ss : 72*e^2*N*a^2 < (j*b)^2 + j*(j*b)*a := by
    have a1 := mul_lt_mul_of_pos_right kg (show 0 < N*a^2 by positivity)
    have a2 := mul_self_lt_mul_self (show 0 ≤ k*a/2 by positivity) low
    have a3 := mul_lt_mul_of_pos_right low (show 0 < j*a by positivity)
    linarith only [a1,a2,a3,congrArg (fun y => y*k*a^2) total,
      mul_pos (mul_pos jp kp) (sq_pos_of_pos ap),mul_pos kp (sq_pos_of_pos ap)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ j^2*(j+1) by positivity)
  rw [←show k=N-j+1 from rfl,show N-j=k-1 by linarith] at second
  linarith only [ss,mul_le_mul_of_nonneg_right second ap.le,
    mul_nonneg jp.le (sq_nonneg (j*b-k*a))]


/-- The remaining range is bounded at each number of distinct pairs of endpoints.
The two entries of the recursion count distinct links and track the presence
of a direct edge between the terminals. -/
def H1 : Prop :=
  ∀ (g : Network) (i : ℕ), 0 < i →
  let p := complementPolynomial g
  let e : ℝ := (Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1
  let N : ℝ := p.natDegree
  i < p.natDegree → N < 65536*e^2 →
    p.coeff (i-1) * p.coeff (i+1) ≤ p.coeff i ^ 2

/-- Mark one operation, then two, in the expansion by ratio counts. The two
inequalities control the first two applications of (1+X)d/dX-N. -/
def H2 : Prop :=
  ∀ (g : Network) (i : ℕ), 0 < i →
  let p := complementPolynomial g
  let e : ℝ := (Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1
  let N : ℝ := p.natDegree
  i < p.natDegree → 65536*e^2 ≤ N →
  let j : ℝ := i
  let a : ℝ := p.coeff (i-1)
  let b : ℝ := p.coeff i
  let c : ℝ := p.coeff (i+1)
  let u := j*b-(N-j+1)*a
  let v := (j+1)*c-(N-j)*b
  0 < a ∧ 0 < b ∧ |u| ≤ 2*e*a ∧ |v| ≤ 2*e*b ∧
    (4*e+4 ≤ j → N/8 ≤ N-j+1 → (j*v-(N-j+1)*u)*j ≤ 72*e^2*N*a)

/-- At the top compare with three coefficients of the forest polynomial
sum_D (1+X)^(N-|D|) over all forests D, including the empty one. Expand
the difference as a sum of rejected products with slopes f and d. -/
def H3 : Prop :=
  ∀ (g : Network) (i : ℕ), 0 < i →
  let p := complementPolynomial g
  let e : ℝ := (Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1
  let N : ℝ := p.natDegree
  i < p.natDegree → 65536*e^2 ≤ N →
  let j : ℝ := i
  let k := N-j+1
  let a : ℝ := p.coeff (i-1)
  let b : ℝ := p.coeff i
  let c : ℝ := p.coeff (i+1)
  k < N/8 → k ≤ 4096*e →
  ∃ (G H I β : ℝ) (s : Finset ℕ) (u v w f d : ℕ → ℝ),
    0 < G ∧ β*G=j*H ∧ k/2 ≤ β ∧ k*(j+1)*I ≤ (k-1)*β*H ∧
    (G-a)*(N-e) ≤ 2*e*k*G ∧
    (∑ x ∈ s, u x)=G-a ∧ (∑ x ∈ s, v x)=H-b ∧ (∑ x ∈ s, w x)=I-c ∧
    ∀ x ∈ s, 0 ≤ u x ∧ j*v x=f x*u x ∧ (j+1)*w x=d x*v x ∧
      f x ≤ k+12*e ∧ -200*e ≤ f x*(d x-f x+1)

/-- In a window about i-1, decompose into positive products T and compare with
forest coefficients G. X and β are the respective successive ratios scaled
by the index. No upper bound on curvature of the mixture is assumed. -/
def H4 : Prop :=
  ∀ (g : Network) (i : ℕ), 0 < i →
  let p := complementPolynomial g
  let e : ℝ := (Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1
  let N : ℝ := p.natDegree
  i < p.natDegree → 65536*e^2 ≤ N →
  let j : ℝ := i
  let k := N-j+1
  let P := fun a : ℤ => (p.coeff ((i:ℤ)-1+a).toNat : ℝ)
  k < N/8 → 4096*e < k →
  ∃ (s : Finset ℕ) (T X : ℕ → ℤ → ℝ) (G β : ℤ → ℝ),
    G 0 ≤ exp (4*e*k/N) * P 0 ∧
    (∀ a : ℤ, |(a:ℝ)| ≤ k/4 → (∑ x ∈ s, T x a) = P a ∧ P a ≤ G a ∧ 0 < G a) ∧
    (∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, 0 < T x a) ∧
    (∀ a : ℤ, |(a:ℝ)| ≤ k/4 → ∀ x ∈ s, |X x a-(k-a)| ≤ 12*e) ∧
    (∀ a : ℤ, |(a:ℝ)| ≤ k/4 → |β a-(k-a)| ≤ e) ∧
    (∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      (k-a)*β (a+1) ≤ (k-a-1)*β a ∧ β a*G a=(j+a)*G (a+1)) ∧
    (∀ x ∈ s, ∀ a : ℤ, -(k/4) ≤ (a:ℝ) → (a:ℝ)+1 ≤ k/4 →
      X x a*T x a=(j+a)*T x (a+1) ∧ |X x a*(X x (a+1)-X x a+1)| ≤ 200*e)

theorem links_pos (g : Network) :
    1 ≤ (Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1 := by
  have merge (x y : ℕ) (b : Bool) (l : 1 ≤ x) (r : 1 ≤ y) :
      1 ≤ x+y-b.toNat := by
    cases b <;> simp <;> omega
  induction g with
  | edge => exact le_rfl
  | series _ _ l r => dsimp only; omega
  | parallel _ _ l r => dsimp only; exact merge _ _ _ l r

theorem strict_above (h₂ : H2) (h₃ : H3) (h₄ : H4) (g : Network) (i : ℕ) (hi : 0 < i) :
    let p := complementPolynomial g
    let e : ℝ := (Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1
    let N : ℝ := p.natDegree
    i < p.natDegree → 65536*e^2 ≤ N →
      p.coeff (i-1) * p.coeff (i+1) < p.coeff i ^ 2 := by
  intro p e N ht hn
  let j : ℝ := i
  let k := N-j+1
  let a : ℝ := p.coeff (i-1)
  let b : ℝ := p.coeff i
  let c : ℝ := p.coeff (i+1)
  have he : 1 ≤ e := by unfold e; exact_mod_cast links_pos g
  have hj : 1 ≤ j := by unfold j; exact_mod_cast (show 1 ≤ i by omega)
  have jp : 0 < j := by linarith only [hj]
  have hk : 2 ≤ k := by
    have d : j+1 ≤ N := by unfold j N; exact_mod_cast (show i+1 ≤ p.natDegree by omega)
    unfold k;linarith only [d]
  obtain ⟨ap,bp,first,second,twice⟩ := h₂ g i hi ht hn
  change 0 < a at ap
  change 0 < b at bp
  have claim : a*c < b^2 := by
    by_cases low : j < 4*e+4
    · exact quadratic_bottom he hn hj low ap bp first second
    by_cases far : N/8 ≤ k
    · exact quadratic_middle he hn hj far ap first (twice (not_lt.mp low) far)
    have near := not_le.mp far
    have strong : (j+1)*a*c < j*b^2 := by
      rcases le_or_gt k (4096*e) with small|big
      · obtain ⟨G,H,I,β,s,u,v,w,f,d,gp,be,lb,ulc,hr,sa,sb,sc,eq⟩ :=
          h₃ g i hi ht hn near small
        exact quadratic_top he hk small hn jp ap gp be lb ulc hr sa sb sc eq
      · obtain ⟨s,T,X,G,β,center,terms,pos,slope,ref,ulc,link⟩ := h₄ g i hi ht hn near big
        let P := fun z : ℤ => (p.coeff ((i:ℤ)-1+z).toNat : ℝ)
        have q : P 0=a := by
          unfold P a
          rw [show ((i:ℤ)-1+0).toNat=i-1 by omega]
        have r : P 1=b := by
          unfold P b
          rw [show ((i:ℤ)-1+1).toNat=i by omega]
        have t : P 2=c := by
          unfold P c
          rw [show ((i:ℤ)-1+2).toNat=i+1 by omega]
        rw [←q,←r,←t]
        exact quadratic_window (T:=T) (X:=X) (G:=G) (β:=β) P
          he big hn jp (by rw [q];exact ap) center terms pos slope ref ulc link
    apply lt_of_mul_lt_mul_left _ jp.le
    have cp : 0 ≤ c := Nat.cast_nonneg _
    linarith only [strong,mul_nonneg ap.le cp]
  unfold a b c at claim
  exact_mod_cast claim

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2007_08565.main := by
  intro h₁ h₂ h₃ h₄ g p i hi ht
  exact (lt_or_ge (p.natDegree:ℝ) (65536*((Network.rec (motive := fun _ => ℕ × Bool) (1,true)
    (fun _ _ x y => (x.1+y.1,false))
    (fun _ _ x y => (x.1+y.1-(x.2 && y.2).toNat,x.2 || y.2)) g).1:ℝ)^2)).elim
    (h₁ g i hi ht) (fun hn => (strict_above h₂ h₃ h₄ g i hi ht hn).le)

end OMA.R_arxiv_2007_08565_R2
