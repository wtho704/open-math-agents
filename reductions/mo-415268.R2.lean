import OMAStatements.S_mo_415268
import Mathlib

-- Reduction mo-415268.R2
-- Credit: @wtho704
/-!
The fourth power can be made small on a fixed quartic without changing
the cube. Thus it is enough to find signed integer points after scaling,
even when the fourth power exceeds the entire target. The second step
concerns the cubic alone (see also mo-415268, note 602812).
-/

namespace OMA.R_mo_415268_R2

/-- Signed integral specialization, with no size bound on the coordinates. -/
def H1 : Prop := ∀ n : ℤ, 0 < n → ∃ d a b c : ℤ, d ≠ 0 ∧ c ≠ 0 ∧
  n*d^12 = a^4 - b^3 + c^2

/-- Turn a rational point of an affine Mordell curve into a representation
by a nonnegative cube and a square. -/
def H2 : Prop := ∀ A : ℚ, 0 < A → ∀ t w : ℚ, w^2 = t^3+A →
  ∃ y z : ℚ, 0 ≤ y ∧ 0 ≤ z ∧ A = y^3+z^2

/-- The addition formula in rational coordinates. For B = 1 it acts on
x⁴ + z² = C. For C = 1 it subtracts two shifts on the auxiliary curve. -/
lemma move {B C x z u v : ℚ} (hB : 0 < B) (hx : z^2 + B*x^4 = C)
    (hu : v^2 + B*C*u^4 = 1) :
    ∃ Z : ℚ, Z^2 + B*((x*v-z*u)/(1+B*x^2*u^2))^4 = C := by
  let D := 1+B*x^2*u^2
  let N := z*v*(1-B*x^2*u^2)+2*B*x*u*(x^2+C*u^2)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨N/D^2, ?_⟩
  change (N/D^2)^2 + B*((x*v-z*u)/D)^4 = C
  field_simp
  dsimp [N,D]
  have h1 : z^2 = C-B*x^4 := by linarith
  have h2 : v^2 = 1-B*C*u^4 := by linarith
  ring_nf
  simp only [show z^3 = z^2*z by ring,show z^4 = (z^2)^2 by ring,
    show v^3 = v^2*v by ring,show v^4 = (v^2)^2 by ring,h1,h2]
  ring

lemma twice {A x z : ℚ} (hA : 0 < A) (hx : z^2+x^4 = A) :
    ∃ v : ℚ, v^2 + A*(2*x*z/(A+x^4))^4 = 1 := by
  refine ⟨(A^2-6*A*x^4+x^8)/(A+x^4)^2, ?_⟩
  have h1 : z^4 = (A-x^4)^2 := by rw [show A-x^4 = z^2 by linarith]; ring
  field_simp
  ring_nf
  rw [h1]
  ring

/-- Rational duplication strictly decreases the 2-adic norm of a nonzero
shift. The two summands in its denominator have different valuation parity. -/
lemma shrink {u v : ℚ} (hu : 0 < u) (hv : 0 < v) :
    padicNorm 2 (2*u*v/(2-v^2)) < padicNorm 2 u := by
  have hp : padicNorm 2 2 = 1/2 := by simpa [one_div] using (padicNorm.padicNorm_p (p:=2) (by norm_num))
  have ne : padicNorm 2 2 ≠ padicNorm 2 (-(v^2)) := by
    rw [padicNorm.neg, padicNorm.eq_zpow_of_nonzero two_ne_zero,
      padicNorm.eq_zpow_of_nonzero (pow_ne_zero 2 hv.ne')]
    have hs : padicValRat 2 2 = 1 := by
      simpa using (padicValRat.self (p:=2) (by norm_num))
    rw [hs,padicValRat.pow]
    intro he
    have := (zpow_right_strictMono₀ (show (1:ℚ) < (↑(2:ℕ) : ℚ) by norm_num)).injective he
    norm_num at this
    omega
  have hpos : 0 < padicNorm 2 u := (padicNorm.nonneg u).lt_of_ne
    (Ne.symm (padicNorm.nonzero hu.ne'))
  rw [padicNorm.div,sub_eq_add_neg,padicNorm.add_eq_max_of_ne ne,padicNorm.neg,
    sq,padicNorm.mul,padicNorm.mul,padicNorm.mul,hp]
  set t := padicNorm 2 v
  have ht : 1/2 ≤ max (1/2) (t*t) := le_max_left _ _
  have hi : 1/2*t < max (1/2) (t*t) := by
    nlinarith [sq_nonneg (t-1/2),le_max_right (1/2) (t*t)]
  rw [div_lt_iff₀ (by linarith : 0 < max (1/2) (t*t))]
  nlinarith [mul_lt_mul_of_pos_left hi hpos]

lemma shift_ne {A : ℚ} (hns : ∀ t : ℚ, t^2 ≠ A) {u v : ℚ} (h : v^2+A*u^4=1) :
    0 < |v| := by
  apply abs_pos.mpr
  intro he
  rw [he] at h
  apply hns (A*u^2)
  linear_combination A*h

lemma many {A x z : ℚ} (hA : 0 < A) (hns : ∀ t : ℚ, t^2 ≠ A)
    (hx : 0 < x) (hz : 0 < z) (eq : z^2+x^4=A) :
    {u : ℚ | 0 < u ∧ ∃ v : ℚ, 0 < v ∧ v^2+A*u^4=1}.Infinite := by
  let S := {u : ℚ | 0 < u ∧ ∃ v : ℚ, 0 < v ∧ v^2+A*u^4=1}
  have hS : S.Nonempty := by
    obtain ⟨v,hv⟩ := twice hA eq
    exact ⟨2*x*z/(A+x^4), by positivity, |v|, shift_ne hns hv, by rw [sq_abs]; exact hv⟩
  intro hf
  obtain ⟨u,⟨hu,v,hv,he⟩,hmin⟩ := Set.exists_min_image S (padicNorm 2) hf hS
  have small := shrink hu hv
  rw [show (2:ℚ)-v^2=1+A*u^4 by linarith] at small
  have hm := move (C:=1) (u:=-u) (v:=v) hA he (by rw [mul_one,show (-u)^4=u^4 by ring]; exact he)
  rw [show u*v-v*(-u)=2*u*v by ring,show 1+A*u^2*(-u)^2=1+A*u^4 by ring] at hm
  obtain ⟨w,hw⟩ := hm
  exact (not_le.mpr small) (hmin _ ⟨by positivity,|w|,shift_ne hns hw,by rw [sq_abs];exact hw⟩)

lemma pigeon {S : Set ℚ} (hinf : S.Infinite) (f : ℚ → ℚ) {M ε : ℚ} (hε : 0 < ε)
    (hb : ∀ u ∈ S, 0 ≤ f u ∧ f u ≤ M) :
    ∃ u ∈ S, ∃ w ∈ S, u < w ∧ f u-f w < ε := by
  let g : ℚ → ℤ := fun u => ⌊f u / ε⌋
  have hf : (g '' S).Finite := by
    apply (Set.finite_Icc (⌊(0:ℚ)⌋) ⌊M/ε⌋).subset
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨Int.floor_mono (div_nonneg (hb u hu).1 hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right (hb u hu).2 hε.le)⟩
  have hi : ¬ Set.InjOn g S := fun h => hinf (hf.of_finite_image h)
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨u,hu,w,hw,he,hne⟩ := hi
  have hlt (s t : ℚ) (hst : g s = g t) : f s-f t < ε := by
    have hs : f s/ε < (g s:ℚ)+1 := Int.lt_floor_add_one _
    rw [hst] at hs
    have ht : (g t:ℚ) ≤ f t/ε := Int.floor_le _
    have h : (f s-f t)/ε < 1 := by rw [sub_div]; linarith
    exact (div_lt_one hε).mp h
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ⟨u,hu,w,hw,hl,hlt _ _ he⟩
  · exact ⟨w,hw,u,hu,hl,hlt _ _ he.symm⟩

lemma smallShift {A : ℚ} (hA : 0 < A)
    (hinf : {u : ℚ | 0 < u ∧ ∃ v : ℚ, 0 < v ∧ v^2+A*u^4=1}.Infinite)
    {δ : ℚ} (hδ : 0 < δ) :
    ∃ u v : ℚ, 0 < u ∧ u < δ ∧ v^2+A*u^4=1 := by
  classical
  by_contra! hbad
  let S := {u : ℚ | 0 < u ∧ ∃ v : ℚ, 0 < v ∧ v^2+A*u^4=1}
  let f := fun u : ℚ => if hu : u ∈ S then Classical.choose hu.2 else 0
  let M : ℚ := 1+1/A
  have hM : 0 < M := by dsimp [M]; positivity
  have spec (u : ℚ) (hu : u ∈ S) :
      0 < u ∧ 0 < f u ∧ f u ^ 2 + A*u^4 = 1 ∧ f u ≤ 1 ∧ δ ≤ u ∧ u ≤ M := by
    have hh : 0 < f u ∧ f u ^ 2 + A*u^4 = 1 := by
      simp only [f,dif_pos hu]
      exact Classical.choose_spec hu.2
    obtain ⟨hp,he⟩ := hh
    have hq : 0 < u := hu.1
    refine ⟨hq,hp,he,?_,le_of_not_gt (fun h => hbad u (f u) hq h he),?_⟩
    · nlinarith [show 0 < A*u^4 by positivity]
    · have h1 : u^4 ≤ 1/A := by rw [le_div_iff₀ hA]; nlinarith [sq_nonneg (f u)]
      have h2 : u ≤ 1+u^4 := by
        rcases le_or_gt u 1 with h|h
        · linarith [show 0 ≤ u^4 by positivity]
        · linarith [le_self_pow₀ h.le (show 4 ≠ 0 by decide)]
      dsimp [M]
      linarith
  have bound (u : ℚ) (hu : u ∈ S) : 0 ≤ f u/u ∧ f u/u ≤ 1/δ := by
    obtain ⟨hp,hq,_,h1,h2,_⟩ := spec u hu
    exact ⟨by positivity,div_le_div₀ zero_le_one h1 hδ h2⟩
  obtain ⟨u,hu,w,hw,hlt,hs⟩ :=
    pigeon hinf (fun u => f u/u) (show 0 < δ/(M*M) by positivity) bound
  obtain ⟨hu0,hu1,eu,_,_,huM⟩ := spec u hu
  obtain ⟨hw0,hw1,ew,_,_,hwM⟩ := spec w hw
  have hfw : f w < f u := by
    nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hu0.le (by decide : 4 ≠ 0)) hA]
  have hd : 0 < w*f u-f w*u := by
    nlinarith [mul_lt_mul_of_pos_left hfw hw0,mul_lt_mul_of_pos_right hlt hw1]
  have ht : w*f u-f w*u < δ := by
    calc
      _ = (f u/u-f w/w)*(u*w) := by field_simp
      _ < (δ/(M*M))*(u*w) := mul_lt_mul_of_pos_right hs (by positivity)
      _ ≤ (δ/(M*M))*(M*M) := by gcongr
      _ = δ := by field_simp
  obtain ⟨v,hv⟩ := move (C:=1) (u:=u) (v:=f u) hA ew (by rw [mul_one]; exact eu)
  have hd1 : 0 < 1+A*w^2*u^2 := by positivity
  apply hbad ((w*f u-f w*u)/(1+A*w^2*u^2)) v (div_pos hd hd1) _ hv
  rw [div_lt_iff₀ hd1]
  nlinarith [show 0 < δ*A*w^2*u^2 by positivity]

/-- Repeating the same small rational shift contracts x as long as the
numerator remains nonnegative. At the first sign change it is already small. -/
lemma slide {A u v r : ℚ} (hu : 0 < u) (hv : 0 ≤ v)
    (hs : v^2+A*u^4=1) (hsu : A^2*u^4 < r) :
    ∀ n : ℕ, ∀ x z : ℚ, 0 ≤ x → 0 ≤ z → z^2+x^4=A → x^4*(v^4)^n < r →
      ∃ X Z : ℚ, Z^2+X^4=A ∧ X^4 < r := by
  intro n
  induction n with
  | zero =>
    intro x z _ _ he h
    exact ⟨x,z,he,by simpa using h⟩
  | succ n ih =>
    intro x z hx hz he h
    obtain ⟨Z,hZ⟩ := move (B:=1) (C:=A) (x:=x) (z:=z) (u:=u) (v:=v)
      zero_lt_one (by simpa using he) (by simpa using hs)
    simp only [one_mul] at hZ
    let X := (x*v-z*u)/(1+x^2*u^2)
    have hden : 1 ≤ 1+x^2*u^2 := le_add_of_nonneg_right (by positivity)
    change Z^2+X^4=A at hZ
    rcases le_or_gt (z*u) (x*v) with hs0 | hs0
    · have h0 : 0 ≤ X := div_nonneg (sub_nonneg.mpr hs0) (by positivity)
      have h1 : X ≤ x*v := by
        simpa using div_le_div₀ (show 0 ≤ x*v by positivity)
          (sub_le_self (x*v) (show 0 ≤ z*u by positivity)) zero_lt_one hden
      refine ih X |Z| h0 (abs_nonneg _) (by rw [sq_abs];exact hZ) ?_
      calc
        _ ≤ (x*v)^4*(v^4)^n := by gcongr
        _ = x^4*(v^4)^(n+1) := by ring
        _ < r := h
    · have h0 : 0 ≤ -X := by
        dsimp [X]
        rw [← neg_div,neg_sub]
        exact div_nonneg (sub_nonneg.mpr hs0.le) (by positivity)
      have h1 : -X ≤ z*u := by
        dsimp [X]
        rw [← neg_div,neg_sub]
        simpa using div_le_div₀ (show 0 ≤ z*u by positivity)
          (sub_le_self (z*u) (show 0 ≤ x*v by positivity)) zero_lt_one hden
      have h2 : z^2 ≤ A := by linarith [show 0 ≤ x^4 by positivity]
      refine ⟨X,Z,hZ,?_⟩
      calc
        _ = (-X)^4 := by ring
        _ ≤ (z*u)^4 := by gcongr
        _ = (z^2)^2*u^4 := by ring
        _ ≤ A^2*u^4 := by gcongr
        _ < r := hsu

/-- Any positive sum of a nonzero fourth power and a nonzero square of
rationals can be represented with the fourth power below any prescribed
positive bound, keeping the total fixed. -/
lemma tiny {A x z r : ℚ} (hr : 0 < r) (hx : 0 < x) (hz : 0 < z)
    (he : z^2+x^4=A) : ∃ X Z : ℚ, Z^2+X^4=A ∧ X^4 < r := by
  have hA : 0 < A := by rw [← he]; positivity
  by_cases h : ∃ t : ℚ, t^2=A
  · obtain ⟨t,ht⟩ := h
    exact ⟨0,t,by simpa,by simpa⟩
  push Not at h
  have hδ : 0 < min 1 (r/A^2) := by positivity
  obtain ⟨u,v,hu,hu',eq⟩ := smallShift hA (many hA h hx hz he) hδ
  obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu'
  have hsu : A^2*u^4 < r := by
    have h1 : u^4 < r/A^2 := lt_of_le_of_lt (pow_le_of_le_one hu.le hu1.le (by decide)) hu2
    rwa [mul_comm,← lt_div_iff₀ (show 0 < A^2 by positivity)]
  have hv : |v| < 1 := by
    nlinarith [sq_abs v,show 0 < A*u^4 by positivity]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < r/x^4 by positivity)
    (pow_lt_one₀ (abs_nonneg v) hv (by decide : 4 ≠ 0))
  apply slide hu (abs_nonneg v) (by rw [sq_abs];exact eq) hsu n x z hx.le hz.le he
  rwa [mul_comm,← lt_div_iff₀ (show 0 < x^4 by positivity)]


lemma clearDenominators (h : H1) {r : ℚ} (hr : 0 < r) :
    ∃ x t z : ℚ, 0 ≤ x ∧ 0 < z ∧ r = x^4 - t^3 + z^2 := by
  have hd : (0:ℤ) < r.den := by exact_mod_cast r.den_pos
  have hh : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hn : 0 < r.num := by
    have he : 0 < (r.num:ℚ)/r.den := (Rat.num_div_den r).symm ▸ hr
    have hp : (0:ℚ) < r.den := by exact_mod_cast r.den_pos
    exact_mod_cast (show (0:ℚ) < r.num from by simpa using (lt_div_iff₀ hp).mp he)
  obtain ⟨d,a,b,c,h0,hc,eq⟩ := h (r.num*r.den^11) (by positivity)
  have hd0 : (d:ℚ) ≠ 0 := by exact_mod_cast h0
  have hc0 : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have he : (r.num:ℚ)*r.den^11*(d:ℚ)^12=(a:ℚ)^4-(b:ℚ)^3+(c:ℚ)^2 := by
    exact_mod_cast eq
  let m := (r.den:ℚ)*d
  have hm : m ≠ 0 := mul_ne_zero hh hd0
  refine ⟨|(a:ℚ)/m^3|,(b:ℚ)/m^4,|(c:ℚ)/m^6|,abs_nonneg _,
    abs_pos.mpr (div_ne_zero hc0 (pow_ne_zero _ hm)),?_⟩
  rw [sq_abs, ← abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((a:ℚ)/m^3)^4)]
  calc
    r = (r.num:ℚ)/r.den := (Rat.num_div_den r).symm
    _ = ((a:ℚ)^4-(b:ℚ)^3+(c:ℚ)^2)/m^12 := by rw [← he]; dsimp [m]; field_simp
    _ = _ := by field_simp

theorem main : H1 → H2 → type_of% @OMA.S_mo_415268.main := by
  intro h1 h2 r hr
  rcases hr.eq_or_lt with he|hp
  · exact ⟨0,0,0,le_rfl,le_rfl,le_rfl,by simp [← he]⟩
  obtain ⟨x,t,z,hx,hz,eq⟩ := clearDenominators h1 hp
  have hex : ∃ X Z : ℚ, Z^2+X^4=z^2+x^4 ∧ X^4<r := by
    rcases hx.eq_or_lt with he|h
    · exact ⟨x,z,rfl,by simpa [← he] using hp⟩
    · exact tiny hp h hz rfl
  obtain ⟨X,Z,hX,hlt⟩ := hex
  obtain ⟨y,w,hy,hw,he⟩ := h2 (r-X^4) (sub_pos.mpr hlt) t Z (by linarith)
  refine ⟨|X|,y,w,abs_nonneg _,hy,hw,?_⟩
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ X^4)]
  linarith

end OMA.R_mo_415268_R2
