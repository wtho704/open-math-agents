import OMAReductions.R_mo_446494_R2_H2_R1
import Mathlib

/-!
# Four integer-valued polynomial cubes with affine sum

MathOverflow 446494, https://mathoverflow.net/questions/446494

* `WeightedThree.four_cubes` allows any degree for summands with denominator 3-part at most 3^19.
* `WeightedThree.degree44` proves divisibility of the slope by 3 if all degrees are at most 44.
* `WeightedThree.counterexample_shape` gives a necessary condition without a degree bound.

The weights encode a ramified substitution using rational coefficients and residues in F₃.
At the critical weight a Vieta descent for the Markov equation forces the denominator
of the critical slope to be divisible by 3. Integral Newton interpolation then bounds the
possible weights. The last case uses a second coefficient layer and an explicit linear relation.
-/

open Polynomial

/-! ## Arithmetic of weighted initial forms -/

namespace WeightedThree

/-- Weight d for a rational after extending the 3-adic valuation by v(3)=e.
The residue is the coefficient at weight d (zero if the weight is higher). -/
def AtLeast (e d : ℤ) (q : ℚ) (r : ZMod 3) : Prop :=
  ∃ (k a b : ℤ), (b : ZMod 3) ≠ 0 ∧
    q=(a:ℚ)/b*3^k ∧ d ≤ e*k ∧ r=if d=e*k then (a:ZMod 3)/b else 0

namespace AtLeast

variable {e d t : ℤ} {p q : ℚ} {r s : ZMod 3}

lemma unit_cast {b : ℤ} (h : (b:ZMod 3) ≠ 0) : (b:ℚ) ≠ 0 := by
  have h0 : b ≠ 0 := by intro ha; rw [ha] at h; simp at h
  exact_mod_cast h0

lemma zero (he : 0 < e) (d : ℤ) : AtLeast e d 0 0 := by
  refine ⟨max d 0,0,1,by simp,by simp,?_,by simp⟩
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ e by omega) (le_max_right d 0)
  linarith [le_max_left d 0]

lemma from_zero (h : AtLeast e d 0 r) : r=0 := by
  obtain ⟨k,a,b,hb,hq,_,hr⟩ := h
  have h0 : (a:ℚ)=0 := by
    have := unit_cast hb
    have hn : (3:ℚ)^k ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hq.symm).resolve_right hn)).resolve_right this
  have ha : a=0 := by exact_mod_cast h0
  simpa [ha] using hr

lemma neg (h : AtLeast e d p r) : AtLeast e d (-p) (-r) := by
  obtain ⟨k,a,b,hb,rfl,hd,rfl⟩ := h
  exact ⟨k,-a,b,hb,by push_cast; ring,hd,by split <;> simp [neg_div]⟩

lemma weaken (h : AtLeast e d p r) (ht : t < d) : AtLeast e t p 0 := by
  obtain ⟨k,a,b,hb,hq,hd,_⟩ := h
  exact ⟨k,a,b,hb,hq,ht.le.trans hd,(if_neg (ht.trans_le hd).ne).symm⟩

lemma mul (h : AtLeast e d p r) (g : AtLeast e t q s) :
    AtLeast e (d+t) (p*q) (r*s) := by
  obtain ⟨k,a,b,hb,rfl,hd,rfl⟩ := h
  obtain ⟨l,c,f,hf,rfl,ht,rfl⟩ := g
  refine ⟨k+l,a*c,b*f,by push_cast; exact mul_ne_zero hb hf,?_,?_,?_⟩
  · push_cast
    rw [zpow_add₀ (by norm_num : (3:ℚ) ≠ 0)]
    ring
  · rw [mul_add]; omega
  · rw [mul_add]
    by_cases h₁ : d=e*k
    · by_cases h₂ : t=e*l
      · simp only [if_pos h₁,if_pos h₂,if_pos (congrArg₂ (· + ·) h₁ h₂)]
        push_cast
        ring
      · rw [if_neg h₂, mul_zero, if_neg (by omega)]
    · rw [if_neg h₁, zero_mul, if_neg (by omega)]

lemma add_aux (he : 0 < e) {k l a b c f : ℤ} (hb : (b:ZMod 3) ≠ 0)
    (hf : (f:ZMod 3) ≠ 0) (hd : d ≤ e*k) (hkl : k ≤ l) :
    AtLeast e d ((a:ℚ)/b*3^k+(c:ℚ)/f*3^l)
      ((if d=e*k then (a:ZMod 3)/b else 0)+(if d=e*l then (c:ZMod 3)/f else 0)) := by
  let j := (l-k).toNat
  have hj : (j:ℤ)=l-k := Int.toNat_of_nonneg (by omega)
  have hp : (3:ℚ)^l=3^k*3^j := by
    calc
      _ = (3:ℚ)^(k+(j:ℤ)) := by rw [hj,show k+(l-k)=l by ring]
      _ = _ := by rw [zpow_add₀ (by norm_num : (3:ℚ)≠0),zpow_natCast]
  refine ⟨k,a*f+c*b*3^j,b*f,by push_cast; exact mul_ne_zero hb hf,?_,hd,?_⟩
  · have hb' := unit_cast hb
    have hf' := unit_cast hf
    push_cast
    rw [hp]
    field_simp
  · rcases hkl.eq_or_lt with h|h
    · subst l
      have hj0 : j=0 := by omega
      rw [hj0]
      split
      · push_cast
        field_simp
      · simp_all
    · have hj0 : j≠0 := by omega
      have hlt := mul_lt_mul_of_pos_left h he
      rw [if_neg (hd.trans_lt hlt).ne,add_zero]
      split
      · push_cast
        rw [show (3:ZMod 3)=0 by decide,zero_pow hj0,mul_zero,add_zero]
        field_simp
      · rfl

lemma add (he : 0 < e) (h : AtLeast e d p r) (g : AtLeast e d q s) :
    AtLeast e d (p+q) (r+s) := by
  obtain ⟨k,a,b,hb,rfl,hd,rfl⟩ := h
  obtain ⟨l,c,f,hf,rfl,ht,rfl⟩ := g
  rcases le_total k l with h|h
  · exact add_aux he hb hf hd h
  · rw [add_comm, add_comm (ite _ (_ : ZMod 3) _)]
    exact add_aux he hf hb ht h


lemma raise (he : 0 < e) (h : AtLeast e d p 0) :
    ∃ z : ZMod 3, AtLeast e (d+1) p z := by
  obtain ⟨k,a,b,hb,hq,hd,hr⟩ := h
  rcases hd.eq_or_lt with hp|hp
  · rw [if_pos hp] at hr
    have ha := (div_eq_zero_iff.mp hr.symm).resolve_right hb
    obtain ⟨x,hx⟩ : (3:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ha
    refine ⟨_,k+1,x,b,hb,?_,?_,rfl⟩
    · rw [hq,hx,zpow_add₀ (by norm_num : (3:ℚ)≠0),zpow_one]
      push_cast
      ring
    · rw [mul_add,mul_one]; omega
  · exact ⟨_,k,a,b,hb,hq,by omega,rfl⟩

lemma sum (he : 0 < e) {ι : Type*} (I : Finset ι) (a : ι → ℚ) (b : ι → ZMod 3)
    (h : ∀ i ∈ I, AtLeast e d (a i) (b i)) :
    AtLeast e d (∑ i ∈ I, a i) (∑ i ∈ I,b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero he d
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add he (h i (by simp)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end AtLeast

/-- The weight-d initial form of f after scaling the variable by a
uniformizer to the power m. The terms of lower weight must all vanish. -/
def Layer (e m d : ℤ) (f : ℚ[X]) (F : (ZMod 3)[X]) : Prop :=
  ∀ j : ℕ, AtLeast e (d-m*j) (f.coeff j) (F.coeff j)

namespace Layer
variable {e m d t : ℤ} {f g : ℚ[X]} {F G : (ZMod 3)[X]}

lemma add (he : 0 < e) (h : Layer e m d f F) (g' : Layer e m d g G) :
    Layer e m d (f+g) (F+G) := by
  intro j
  rw [coeff_add,coeff_add]
  exact AtLeast.add he (h j) (g' j)

lemma neg (h : Layer e m d f F) : Layer e m d (-f) (-F) := by
  intro j
  rw [coeff_neg,coeff_neg]
  exact (h j).neg

lemma mul (he : 0 < e) (h : Layer e m d f F) (g' : Layer e m t g G) :
    Layer e m (d+t) (f*g) (F*G) := by
  intro j
  rw [coeff_mul,coeff_mul]
  apply AtLeast.sum he
  intro x hx
  have eq : x.1+x.2=j := by simpa using hx
  rw [← eq,Nat.cast_add,show d+t-m*((x.1:ℤ)+x.2) = (d-m*x.1)+(t-m*x.2) by ring]
  exact (h x.1).mul (g' x.2)

lemma weaken (h : Layer e m d f F) (ht : t < d) : Layer e m t f 0 := by
  intro j
  rw [coeff_zero]
  exact (h j).weaken (by omega)

lemma from_zero (h : Layer e m d 0 F) : F=0 := by
  ext j
  have hj := h j
  rw [coeff_zero] at hj ⊢
  exact hj.from_zero

lemma unique (he : 0 < e) (h : Layer e m d f F) (g' : Layer e m d f G) : F=G := by
  have q := h.add he g'.neg
  rw [add_neg_cancel] at q
  exact eq_of_add_neg_eq_zero q.from_zero

lemma const (he : 0 < e) {q : ℚ} {r : ZMod 3} (h : AtLeast e d q r) :
    Layer e m d (C q) (C r) := by
  intro j
  by_cases h0 : j=0
  · simpa [h0] using h
  · rw [coeff_C,coeff_C,if_neg h0,if_neg h0]
    exact AtLeast.zero he _

lemma raise (he : 0 < e) (h : Layer e m d f 0) :
    ∃ H : (ZMod 3)[X], Layer e m (d+1) f H := by
  classical
  have hh (j : ℕ) : ∃ v : ZMod 3, AtLeast e (d+1-m*j) (f.coeff j) v := by
    have hj := h j
    rw [coeff_zero] at hj
    rw [show d+1-m*j=d-m*j+1 by ring]
    exact AtLeast.raise he hj
  choose v hv using hh
  refine ⟨∑ j ∈ f.support, C (v j) * X^j, ?_⟩
  intro j
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ∈ f.support
  · simpa [hj] using hv j
  · have hz := notMem_support_iff.mp hj
    rw [hz]
    simpa [hj] using AtLeast.zero he (d+1-m*j)

end Layer
end WeightedThree

/-! ## Vieta descent over the residue field -/

namespace CubeMarkov

lemma anisotropic (x y : (ZMod 3)[X]) (h : x^2+y^2=0) : x = 0 ∧ y = 0 := by
  have he := congrArg Polynomial.leadingCoeff (eq_neg_of_add_eq_zero_left h)
  rw [leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_pow] at he
  have hn : ∀ a b : ZMod 3, a^2 = -b^2 → a = 0 ∧ b = 0 := by decide
  obtain ⟨h1,h2⟩ := hn _ _ he
  exact ⟨leadingCoeff_eq_zero.mp h1, leadingCoeff_eq_zero.mp h2⟩

lemma posdeg {x : (ZMod 3)[X]} (h0 : eval 0 x=0) (hx : x≠0) :
    0 < x.natDegree := by
  by_contra! h
  apply hx
  have := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  simpa [coeff_zero_eq_eval_zero,h0] using this

/-- A polynomial Markov triple over F₃ specializing to the origin is zero. -/
theorem markov (x y z : (ZMod 3)[X])
    (hx : eval 0 x=0) (hy : eval 0 y=0) (hz : eval 0 z=0)
    (h : x^2 + y^2 + z^2 = x*y*z) : x=0 ∧ y=0 ∧ z=0 := by
  suffices main : ∀ n : ℕ, ∀ a b c : (ZMod 3)[X],
      a.natDegree+b.natDegree+c.natDegree = n →
      eval 0 a=0 → eval 0 b=0 → eval 0 c=0 →
      a^2+b^2+c^2=a*b*c → a=0 ∧ b=0 ∧ c=0 from
    main _ x y z rfl hx hy hz h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hn ha hb hc he
    by_cases h1 : a=0
    · subst a
      simp only [zero_pow (by decide : 2 ≠ 0),zero_add,zero_mul] at he
      exact ⟨rfl,anisotropic b c he⟩
    by_cases h2 : b=0
    · subst b
      simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_mul] at he
      exact (h1 (anisotropic a c he).1).elim
    by_cases h3 : c=0
    · subst c
      simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at he
      exact (h1 (anisotropic a b he).1).elim
    have drop (u v w : (ZMod 3)[X]) (hu : eval 0 u=0) (hv : eval 0 v=0)
        (hw : eval 0 w=0) (nu : u≠0) (nw : w≠0)
        (eq : u^2+v^2+w^2=u*v*w) (eqn : u.natDegree+v.natDegree+w.natDegree = n)
        (hle : u.natDegree ≤ w.natDegree) (hle' : v.natDegree ≤ w.natDegree) : False := by
      have nv : v ≠ 0 := by
        intro h0
        rw [h0] at eq
        exact nu (anisotropic u w (by simpa using eq)).1
      have bound := natDegree_add_le (u^2) (v^2)
      have bound' := natDegree_add_le (u^2+v^2) (w^2)
      rw [natDegree_pow,natDegree_pow] at bound
      rw [eq,natDegree_mul (mul_ne_zero nu nv) nw,natDegree_mul nu nv,natDegree_pow] at bound'
      have up := posdeg hu nu
      have vp := posdeg hv nv
      let q := u*v-w
      have hq : w*q = u^2 + v^2 := by dsimp [q]; linear_combination -eq
      have nq : q ≠ 0 := by
        intro hzero
        rw [hzero,mul_zero] at hq
        exact nu (anisotropic u v hq.symm).1
      have sum_deg := bound
      rw [← hq,natDegree_mul nw nq] at bound
      have sm : u.natDegree+v.natDegree+q.natDegree < n := by omega
      have hm : eval 0 q=0 := by simp [q,hu,hw]
      have hm' : u^2+v^2+q^2=u*v*q := by dsimp [q]; linear_combination eq
      exact nu (ih _ sm u v q rfl hu hv hm hm').1
    exfalso
    rcases le_total a.natDegree b.natDegree with h1'|h1'
    · rcases le_total b.natDegree c.natDegree with h2'|h2'
      · exact drop a b c ha hb hc h1 h3 he hn (h1'.trans h2') h2'
      · exact drop a c b ha hc hb h1 h2 (by linear_combination he) (by omega) h1' h2'
    · rcases le_total a.natDegree c.natDegree with h2'|h2'
      · exact drop a b c ha hb hc h1 h3 he hn h2' (h1'.trans h2')
      · exact drop b c a hb hc ha h2 h1 (by linear_combination he) (by omega) h1' h2'


lemma threezero : (3 : (ZMod 3)[X])=0 := by
  have h := CharP.cast_eq_zero ((ZMod 3)[X]) 3
  simpa using h

end CubeMarkov

/-! ## Initial form of the cubic equation -/

namespace WeightedThree
namespace Layer

variable {e m d : ℤ} {f g : ℚ[X]} {F G : (ZMod 3)[X]}

lemma sub (he : 0 < e) (h : Layer e m d f F) (g' : Layer e m d g G) :
    Layer e m d (f-g) (F-G) := by
  simpa only [sub_eq_add_neg] using (h.add he g'.neg)

lemma two (he : 0 < e) : Layer e m 0 2 2 := by
  have h : AtLeast e 0 2 2 := ⟨0,2,1,by simp,by simp,by simp,by simp⟩
  simpa [C_ofNat] using (const (m:=m) he h)

lemma three (he : 0 < e) : Layer e m e 3 1 := by
  have h : AtLeast e e 3 1 := ⟨1,1,1,by simp,by simp,by simp,by simp⟩
  simpa [C_ofNat] using (const (m:=m) he h)

lemma squared (he : 0 < e) (h : Layer e m d f F) :
    Layer e m (2*d) (f^2) (F^2) := by
  simpa [two_mul,sq] using h.mul he h

lemma cubed (he : 0 < e) (h : Layer e m d f F) :
    Layer e m (3*d) (f^3) (F^3) := by
  rw [show 3*d=2*d+d by ring,pow_succ,pow_succ]
  exact (h.squared he).mul he h

lemma shifted (he : 0 < e) (h : Layer e m d f F) :
    Layer e m (e+d) (3*f) F := by
  simpa only [one_mul] using (three he).mul he h

lemma cube_min {f g : ℚ[X]} {F G : (ZMod 3)[X]} (he : 0 < e)
    (h : Layer e m 0 f F) (g' : Layer e m 0 g G)
    (hz : Layer e m e (f^3+3*g) 0) (j : ℕ) (hj : 3*((j:ℤ)-1) < e) :
    ∃ B, Layer e m j f B := by
  induction j with
  | zero => exact ⟨F,by simpa using h⟩
  | succ j ih =>
    obtain ⟨B,hB⟩ := ih (by omega)
    have he' : 3*(j:ℤ)<e := by omega
    have hG : Layer e m (3*(j:ℤ)) (3*g) 0 :=
      (g'.shifted he).weaken (by omega)
    have hm := (hB.cubed he).add he hG
    have hv := unique he hm (hz.weaken he')
    rw [add_zero] at hv
    have h0 : B=0 := eq_zero_of_pow_eq_zero hv
    rw [h0] at hB
    rw [Nat.cast_succ]
    exact hB.raise he

/-- If e is prime to 3 then the residual Markov equation has no trace term. -/
lemma noTrace {f g : ℚ[X]} {F G : (ZMod 3)[X]} (he : 0 < e) (he3 : ¬ (3:ℤ) ∣ e)
    (h : Layer e m 0 f F) (g' : Layer e m 0 g G)
    (hz : Layer e m e (f^3+3*g) 0) : G=0 := by
  obtain ⟨B,hB⟩ := cube_min he h g' hz (e.toNat/3+1) (by omega)
  have hc : Layer e m e (f^3) 0 := (hB.cubed he).weaken (by omega)
  have hG : Layer e m e (3*g) G := by simpa using g'.shifted he
  simpa using unique he (hc.add he hG) hz

/-- In the ramified case the term is exactly a cube. -/
lemma withTrace {f g : ℚ[X]} {F G : (ZMod 3)[X]} (he : 0 < e) (he3 : (3:ℤ) ∣ e)
    (h : Layer e m 0 f F) (g' : Layer e m 0 g G)
    (hz : Layer e m e (f^3+3*g) 0) :
    ∃ B, Layer e m (e/3) f B ∧ B^3+G=0 := by
  obtain ⟨B,hB⟩ := cube_min he h g' hz (e.toNat/3) (by omega)
  rw [show ((e.toNat/3:ℕ):ℤ)=e/3 by omega] at hB
  have hc : Layer e m e (f^3) (B^3) := by
    have c := hB.cubed he
    rwa [show 3*(e/3)=e by omega] at c
  have hG : Layer e m e (3*g) G := by simpa using g'.shifted he
  exact ⟨B,hB,unique he (hc.add he hG) hz⟩

/-- An identity at a critical scale, in Hadamard coordinates s,u,v,w.
We specify s₀ separately so that the constant contribution s₀³ cancels. -/
lemma critical {s s₀ u v w : ℚ[X]} {S U V W : (ZMod 3)[X]} (he : 0 < e)
    (h₀ : Layer e m 0 s₀ 1) (hs : Layer e m 0 s S)
    (hu : Layer e m 0 u U) (hv : Layer e m 0 v V) (hw : Layer e m 0 w W)
    (eu : eval 0 U=0) (ev : eval 0 V=0) (ew : eval 0 W=0)
    (hn : ¬ (S=1 ∧ U=0 ∧ V=0 ∧ W=0))
    (hz : Layer e m e (s^3+3*(s*(u^2+v^2+w^2)+2*u*v*w)-s₀^3) 0) :
    (3:ℤ) ∣ e ∧ S=1 ∧ ∃ B : (ZMod 3)[X], B≠0 ∧ Layer e m (e/3) (s-s₀) B ∧
      U^2+V^2+W^2-U*V*W = -B^3 := by
  let g := s*(u^2+v^2+w^2)+2*u*v*w+s₀*s*(s-s₀)
  let G := S*(U^2+V^2+W^2)+2*U*V*W+1*S*(S-1)
  have hg : Layer e m 0 g G := by
    have ht := ((Layer.two (m:=m) he).mul he hu).mul he hv
    have hq := ((hu.squared he).add he (hv.squared he)).add he (hw.squared he)
    exact ((hs.mul he hq).add he (ht.mul he hw)).add he ((h₀.mul he hs).mul he (hs.sub he h₀))
  have h : Layer e m e ((s-s₀)^3+3*g) 0 := by
    rwa [show (s-s₀)^3+3*g=s^3+3*(s*(u^2+v^2+w^2)+2*u*v*w)-s₀^3 by dsimp [g]; ring]
  have hd := hs.sub he h₀
  obtain ⟨D,hD⟩ := cube_min he hd hg h 1 (by omega)
  have hs1 : S=1 := sub_eq_zero.mp (hd.unique he (hD.weaken (by norm_num)))
  have htwo : (2:(ZMod 3)[X])= -1 := by
    rw [eq_neg_iff_add_eq_zero,show (2:(ZMod 3)[X])+1=3 by norm_num,CubeMarkov.threezero]
  have hg' : G=U^2+V^2+W^2-U*V*W := by dsimp [G]; rw [hs1,htwo]; ring
  have gne : G≠0 := by
    rw [hg', ne_eq, sub_eq_zero]
    intro heq
    exact hn ⟨hs1,CubeMarkov.markov _ _ _ eu ev ew heq⟩
  have h3 : (3:ℤ) ∣ e := by
    by_contra h3
    exact gne (noTrace he h3 hd hg h)
  obtain ⟨B,hB,eq⟩ := withTrace he h3 hd hg h
  refine ⟨h3,hs1,B,?_,hB,?_⟩
  · intro hB0
    exact gne (by simpa [hB0] using eq)
  · rw [← hg']
    linear_combination eq

end Layer
end WeightedThree

namespace WeightedThree.Layer

lemma not_cubic_plus (D : (ZMod 3)[X]) {p : ZMod 3} (hp : p ≠ 0) :
    D^3+D ≠ C p*X := by
  intro eq
  have hg := congrArg Polynomial.natDegree eq
  rw [natDegree_C_mul hp,natDegree_X] at hg
  by_cases hd : D.natDegree=0
  · have ht := natDegree_add_le (D^3) D
    rw [hg,natDegree_pow,hd] at ht
    norm_num at ht
  · have hg' := congrArg Polynomial.natDegree (show D+D^3=C p*X by rw [add_comm,eq])
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_pow]; omega),
      natDegree_pow,natDegree_C_mul hp,natDegree_X] at hg'
    omega

/-- An identity whose first nonconstant layers all lie strictly below
the critical norm at slope 3/2 would give an impossible cubic identity. -/
lemma half {s s₀ u v w : ℚ[X]} {D U V W : (ZMod 3)[X]} {p : ZMod 3}
    (hp : p≠0) (h₀ : Layer 2 3 0 s₀ 1) (hd : Layer 2 3 1 (s-s₀) D)
    (hu : Layer 2 3 1 u U) (hv : Layer 2 3 1 v V) (hw : Layer 2 3 1 w W)
    (hz : Layer 2 3 3 (s^3+3*(s*(u^2+v^2+w^2)+2*u*v*w)-s₀^3) (C p*X)) : False := by
  have h : (0:ℤ)<2 := by norm_num
  have hs : Layer 2 3 0 s 1 := by
    simpa using (hd.weaken (by decide : (0:ℤ)<1)).add h h₀
  have hc : Layer 2 3 3 ((s-s₀)^3) (D^3) := hd.cubed h
  have hl : Layer 2 3 3 (3*(s₀*s*(s-s₀))) D := by
    simpa using (((h₀.mul h hs).mul h hd).shifted h)
  have hq := (hu.squared h).add h (hv.squared h)
  have hsq := hs.mul h (hq.add h (hw.squared h))
  have hpr := (((two (m:=3) h).mul h hu).mul h hv).mul h hw
  have hs1 : Layer 2 3 1 (s*(u^2+v^2+w^2)) 0 := hsq.weaken (by decide)
  have hp1 : Layer 2 3 1 (2*u*v*w) 0 := hpr.weaken (by decide)
  have ht := (hc.add h hl).add h ((hs1.add h hp1).shifted h)
  rw [show (s-s₀)^3+3*(s₀*s*(s-s₀))+3*(s*(u^2+v^2+w^2)+2*u*v*w) =
    s^3+3*(s*(u^2+v^2+w^2)+2*u*v*w)-s₀^3 by ring,add_zero,add_zero] at ht
  exact not_cubic_plus D hp (ht.unique h hz)

end WeightedThree.Layer

/-! ## Weighted residues and the rational valuation -/

namespace WeightedThree

lemma unit_part {a : ℤ} (ha : a ≠ 0) :
    ∃ u : ℤ, (u:ZMod 3)≠0 ∧ a=3^(padicValInt 3 a)*u := by
  obtain ⟨u,h⟩ := padicValInt_dvd (p:=3) a
  refine ⟨u,?_,h⟩
  intro h0
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp h0
  have h1 : (↑(3:ℕ):ℤ) ^ (padicValInt 3 a+1) ∣ a := by
    refine ⟨y,?_⟩
    conv_lhs => rw [h,hy]
    rw [pow_succ,mul_assoc]
  exact (Nat.not_succ_le_self _) ((padicValInt_dvd_iff _ _).mp h1 |>.resolve_left ha)

lemma unit_rat {p : ℚ} (hp : p≠0) :
    ∃ a b : ℤ, (a:ZMod 3)≠0 ∧ (b:ZMod 3)≠0 ∧ p=(a:ℚ)/b*3^padicValRat 3 p := by
  obtain ⟨a,ha,ea⟩ := unit_part (Rat.num_ne_zero.mpr hp)
  obtain ⟨b,hb,eb⟩ := unit_part (a:=(p.den : ℤ)) (by exact_mod_cast p.den_ne_zero)
  refine ⟨a,b,ha,hb,?_⟩
  have ha' := congrArg (fun z : ℤ => (z:ℚ)) ea
  have hb' := congrArg (fun z : ℤ => (z:ℚ)) eb
  have hb0 := AtLeast.unit_cast hb
  simp only [show padicValInt 3 (p.den:ℤ)=padicValNat 3 p.den by simp [padicValInt]] at hb'
  push_cast at ha' hb'
  rw [padicValRat_def,zpow_sub₀ (by norm_num : (3:ℚ)≠0),zpow_natCast,zpow_natCast]
  conv_lhs => rw [← Rat.num_div_den p,ha',hb']
  field_simp

namespace AtLeast
variable {e d m : ℤ} {p : ℚ} {r : ZMod 3}

lemma exactVal (e : ℤ) (hp : p ≠ 0) : ∃ z, z≠0 ∧ AtLeast e (e*padicValRat 3 p) p z := by
  obtain ⟨a,b,ha,hb,eq⟩ := unit_rat hp
  exact ⟨(a:ZMod 3)/b,div_ne_zero ha hb,_,a,b,hb,eq,le_rfl,(if_pos rfl).symm⟩

lemma of_lt (he : 0<e) (ht : p≠0 → d < e*padicValRat 3 p) : AtLeast e d p 0 := by
  by_cases hp : p=0
  · rw [hp]
    exact zero he _
  obtain ⟨_,_,h⟩ := exactVal e hp
  exact h.weaken (ht hp)

lemma unique (he : 0<e) (h : AtLeast e d p r) {z : ZMod 3} (g : AtLeast e d p z) :
    r=z := by
  have h' := add he h g.neg
  rw [add_neg_cancel] at h'
  exact eq_of_add_neg_eq_zero h'.from_zero

lemma of_val (he : 0<e) (ht : p≠0 → d ≤ e*padicValRat 3 p) :
    ∃ z, AtLeast e d p z := by
  by_cases hp : p=0
  · exact ⟨0,by rw [hp];exact zero he _⟩
  obtain ⟨z,_,h⟩ := exactVal e hp
  rcases (ht hp).eq_or_lt with eq|lt
  · exact ⟨z,eq.symm ▸ h⟩
  · exact ⟨0,h.weaken lt⟩

lemma nonzero_iff (he : 0<e) (h : AtLeast e d p r) :
    r≠0 ↔ p≠0 ∧ d=e*padicValRat 3 p := by
  constructor
  · intro hr
    have hp : p≠0 := by intro heq;rw [heq] at h; exact hr h.from_zero
    obtain ⟨z,hz,hz'⟩ := exactVal e hp
    refine ⟨hp,?_⟩
    rcases lt_trichotomy d (e*padicValRat 3 p) with hl|eq|hl
    · exact (hr (h.unique he (hz'.weaken hl))).elim
    · exact eq
    · exact (hz (hz'.unique he (h.weaken hl))).elim
  · rintro ⟨hp,eq⟩
    obtain ⟨z,hz,hz'⟩ := exactVal e hp
    rw [eq] at h
    rwa [h.unique he hz']

end AtLeast
namespace Layer
variable {e m d : ℤ} {f : ℚ[X]}

lemma of_val (he : 0 < e) (hv : ∀ j : ℕ, f.coeff j≠0 → d ≤ e*padicValRat 3 (f.coeff j)+m*j) :
    ∃ F, Layer e m d f F := by
  classical
  have hh (j : ℕ) : ∃ v : ZMod 3, AtLeast e (d-m*j) (f.coeff j) v :=
    AtLeast.of_val he (fun h => sub_le_iff_le_add.mpr (hv j h))
  choose v h using hh
  refine ⟨∑ j ∈ f.support, C (v j) * X^j, ?_⟩
  intro j
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ∈ f.support
  · simpa [hj] using h j
  · rw [notMem_support_iff.mp hj]
    simpa [hj] using AtLeast.zero he (d-m*j)

lemma linear {p : ℚ} {z : ZMod 3} (he : 0 < e) (h : AtLeast e 0 p z) :
    Layer e m m (C p*X) (C z*X) := by
  intro j
  rw [coeff_C_mul_X,coeff_C_mul_X]
  split
  · subst j;simpa using h
  · exact AtLeast.zero he _

end Layer
end WeightedThree

/-! ## The largest denominator growth rate -/

namespace WeightedThree

def rate (p : ℚ[X]) (j : ℕ) : ℚ := -(padicValRat 3 (p.coeff j) : ℚ) / j

lemma rate_le {p : ℚ[X]} {j : ℕ} (hj : 0 < j) {m e : ℤ} (he : 0 < e) :
    rate p j ≤ (m:ℚ)/e ↔ 0 ≤ e*padicValRat 3 (p.coeff j)+m*j := by
  have hq : (0:ℚ)<e := by exact_mod_cast he
  rw [rate,div_le_div_iff₀ (by positivity) hq]
  have h : -(padicValRat 3 (p.coeff j):ℚ)*e ≤ (m:ℚ)*j ↔
      0 ≤ (e:ℚ)*padicValRat 3 (p.coeff j)+(m:ℚ)*j := by constructor <;> intro <;> linarith
  rw [h]
  norm_cast

lemma rate_eq {p : ℚ[X]} {j : ℕ} (hj : 0 < j) {m e : ℤ} (he : 0 < e) :
    rate p j = (m:ℚ)/e ↔ 0 = e*padicValRat 3 (p.coeff j)+m*j := by
  have hq : (0:ℚ)<e := by exact_mod_cast he
  rw [rate,div_eq_div_iff (by positivity) hq.ne']
  have h : -(padicValRat 3 (p.coeff j):ℚ)*e = (m:ℚ)*j ↔
      0 = (e:ℚ)*padicValRat 3 (p.coeff j)+(m:ℚ)*j := by constructor <;> intro <;> linarith
  rw [h]
  norm_cast

lemma max_rate (A : Set ℚ[X]) (ha : A.Finite) :
    ∃ r : ℚ, 3/2 ≤ r ∧
      (∀ f ∈ A, ∀ j : ℕ, 0 < j → f.coeff j≠0 → rate f j ≤ r) ∧
      (r = 3/2 ∨ ∃ f ∈ A, ∃ j : ℕ, 0 < j ∧ f.coeff j≠0 ∧ rate f j=r) := by
  classical
  let rates := fun f : ℚ[X] => (rate f) '' ((↑(f.support.erase 0)) : Set ℕ)
  let B := insert (3/2 : ℚ) (⋃ f ∈ A, rates f)
  have hf : B.Finite :=
    (ha.biUnion (fun f _ => ((f.support.erase 0).finite_toSet.image (rate f)))).insert _
  obtain ⟨r,hr,hm⟩ := Set.exists_max_image B id hf ⟨3/2,Set.mem_insert _ _⟩
  refine ⟨r,hm _ (Set.mem_insert _ _),?_,?_⟩
  · intro p hp j hj hn
    apply hm (rate p j)
    refine Set.mem_insert_of_mem _ (Set.mem_biUnion hp ?_)
    exact ⟨j,Finset.mem_erase.mpr ⟨hj.ne',mem_support_iff.mpr hn⟩,rfl⟩
  · rcases Set.mem_insert_iff.mp hr with h|h
    · exact Or.inl h
    obtain ⟨f,hf,j,hj,hj'⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨h0,hh⟩ := Finset.mem_erase.mp hj
    exact Or.inr ⟨f,hf,j,Nat.pos_of_ne_zero h0,mem_support_iff.mp hh,hj'⟩

lemma profile {p : ℚ[X]} {e m : ℤ} (he : 0 < e)
    (hc : p.coeff 0 ≠ 0 → 0 < padicValRat 3 (p.coeff 0))
    (hr : ∀ j : ℕ, 0 < j → p.coeff j≠0 → rate p j ≤ (m:ℚ)/e) :
    ∃ P, Layer e m 0 p P ∧ eval 0 P=0 := by
  have hv : ∀ j : ℕ, p.coeff j≠0 → 0 ≤ e*padicValRat 3 (p.coeff j)+m*j := by
    intro j hn
    rcases Nat.eq_zero_or_pos j with h0|hp
    · subst j
      simpa using (mul_pos he (hc hn)).le
    · exact (rate_le hp he).mp (hr _ hp hn)
  obtain ⟨P,hP⟩ := Layer.of_val he hv
  refine ⟨P,hP,?_⟩
  rw [← coeff_zero_eq_eval_zero]
  exact (hP 0).unique he (AtLeast.of_lt he (fun hn => by simpa using mul_pos he (hc hn)))

lemma attained {e m : ℤ} {p : ℚ[X]} {j : ℕ} (he : 0 < e)
    (hj : 0<j) (hn : p.coeff j ≠ 0) (hr : rate p j=(m:ℚ)/e) (hz : Layer e m 0 p 0) :
    False := by
  have heq := (rate_eq hj he).mp hr
  have h := ((hz j).nonzero_iff he).mpr ⟨hn,by linarith⟩
  exact h (coeff_zero _)

end WeightedThree

namespace WeightedThree

/-- The four polynomials for applying the coefficient test are the
nonconstant part of the mean and the three signed Hadamard coordinates. -/
theorem obstruction (a u v w : ℚ[X]) {t p k : ℚ} {z : ZMod 3}
    (ht : ∀ e, AtLeast e 0 t 1) (hp : ∀ e, AtLeast e 0 p z) (hz : z≠0)
    (hk : k≠0 → 2 ≤ padicValRat 3 k)
    (hc : ∀ f ∈ ({a,u,v,w} : Set ℚ[X]), f.coeff 0≠0 → 0 < padicValRat 3 (f.coeff 0))
    (eq : (C t+a)^3+3*((C t+a)*(u^2+v^2+w^2)+2*u*v*w)-(C t)^3 = C k+C p*X) :
    ∃ r : ℚ, 3/2 < r ∧ (3:ℤ) ∣ (r.den:ℤ) ∧
      (∀ f ∈ ({a,u,v,w} : Set ℚ[X]), ∀ j : ℕ, 0 < j → f.coeff j≠0 → rate f j ≤ r) ∧
      (∃ f ∈ ({a,u,v,w} : Set ℚ[X]), ∃ j : ℕ, 0 < j ∧ f.coeff j≠0 ∧ rate f j=r) ∧
      ∃ U V W B : (ZMod 3)[X], B≠0 ∧ Layer r.den r.num ((r.den:ℤ)/3) a B ∧
        Layer r.den r.num 0 u U ∧ Layer r.den r.num 0 v V ∧ Layer r.den r.num 0 w W ∧
        U^2+V^2+W^2-U*V*W= -B^3 := by
  let A : Set ℚ[X] := {a,u,v,w}
  have fin : A.Finite := by unfold A; simp
  obtain ⟨r,hr,hm,heq⟩ := max_rate A fin
  let e := (r.den:ℤ)
  let m := r.num
  have h0 : 0 < e := by dsimp [e]; exact_mod_cast r.den_pos
  have hr0 : (m:ℚ)/e = r := by simpa [e,m] using r.num_div_den
  have he : e < m := by
    have hn : (1:ℚ)<(m:ℚ)/e := by rw [hr0];linarith
    have hp' : (0:ℚ)<e := by exact_mod_cast h0
    exact_mod_cast (one_lt_div hp').mp hn
  have hprof (f : ℚ[X]) (hf : f ∈ A) : ∃ F, Layer e m 0 f F ∧ eval 0 F=0 :=
    profile h0 (hc f hf) (by rw [hr0];exact hm f hf)
  obtain ⟨D,hd,ed⟩ := hprof a (by simp [A])
  obtain ⟨U,hu,eu⟩ := hprof u (by simp [A])
  obtain ⟨V,hv,ev⟩ := hprof v (by simp [A])
  obtain ⟨W,hw,ew⟩ := hprof w (by simp [A])
  have ht0 : Layer e m 0 (C t) 1 := by simpa using (Layer.const (m:=m) h0 (ht e))
  have hs := ht0.add h0 hd
  have hkg : Layer e m e (C k) 0 := by
    have ht' : AtLeast e e k 0 := AtLeast.of_lt h0 (by
      intro h
      nlinarith [mul_le_mul_of_nonneg_left (hk h) h0.le])
    simpa using Layer.const (m:=m) h0 ht'
  have heq' : Layer e m e
      ((C t+a)^3+3*((C t+a)*(u^2+v^2+w^2)+2*u*v*w)-(C t)^3) 0 := by
    rw [eq]
    simpa using hkg.add h0 ((Layer.linear (m:=m) h0 (hp e)).weaken he)
  have hn : ¬ (1+D=1 ∧ U=0 ∧ V=0 ∧ W=0) := by
    rintro ⟨hh,rfl,rfl,rfl⟩
    have hD : D=0 := add_left_cancel (show 1+D=1+0 by simpa using hh)
    subst D
    have hall (f : ℚ[X]) (hf : f ∈ A) : Layer e m 0 f 0 := by
      simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
      rcases hf with h|h|h|h <;> subst f <;> assumption
    rcases heq with low|⟨f,hf,j,hj,hj',eqj⟩
    · have he2 : e=2 := by rw [show e=(r.den:ℤ) from rfl,low]; norm_num
      have hm3 : m=3 := by rw [show m=r.num from rfl,low]; norm_num
      rw [he2,hm3] at ht0 hd hu hv hw
      have h2 : (0:ℤ)<2 := by decide
      obtain ⟨R,hR⟩ := hd.raise h2
      obtain ⟨U',hU'⟩ := hu.raise h2
      obtain ⟨V',hV'⟩ := hv.raise h2
      obtain ⟨W',hW'⟩ := hw.raise h2
      have ht' : AtLeast 2 3 k 0 := AtLeast.of_lt h2 (by intro h;have := hk h;omega)
      have hkg' : Layer 2 3 3 (C k) 0 := by simpa using Layer.const (m:=3) h2 ht'
      have hx := hkg'.add h2 (Layer.linear (m:=3) h2 (hp 2))
      rw [zero_add,← eq] at hx
      refine Layer.half (s:=C t+a) (D:=R) hz ht0 ?_ hU' hV' hW' hx
      simpa using hR
    · exact attained h0 hj hj' (eqj.trans hr0.symm) (hall _ hf)
  obtain ⟨h3,_,B,hB,hb,hM⟩ := Layer.critical h0 ht0 hs hu hv hw eu ev ew hn heq'
  have hne : r≠3/2 := by
    intro h
    have he2 : e=2 := by rw [show e=(r.den:ℤ) from rfl,h]; norm_num
    rw [he2] at h3
    norm_num at h3
  refine ⟨r,hr.lt_of_ne (Ne.symm hne),h3,hm,heq.resolve_left hne,U,V,W,B,hB,?_,hu,hv,hw,hM⟩
  simpa using hb

end WeightedThree

namespace WeightedThree

lemma modint (z e : ℤ) : AtLeast e 0 (z:ℚ) (z:ZMod 3) := by
  exact ⟨0,z,1,by simp,by simp,by simp,by simp⟩

lemma int_positive (n : ℤ) (hn : (n:ZMod 3) = 0) (h : (n:ℚ) ≠ 0) :
    0 < padicValRat 3 (n:ℚ) := by
  have hd : (↑(3:ℕ):ℤ)^1 ∣ n := by
    rw [pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hn' : n ≠ 0 := by exact_mod_cast h
  have hv := ((padicValInt_dvd_iff _ _).mp hd).resolve_left hn'
  rw [padicValRat.of_int]
  omega

lemma int_two (n : ℤ) (hn : (n:ZMod 9) = 0) (h : (n:ℚ) ≠ 0) :
    2 ≤ padicValRat 3 (n:ℚ) := by
  have hd : (↑(3:ℕ):ℤ)^2 ∣ n := by
    rw [show (↑(3:ℕ):ℤ)^2=↑(9:ℕ) by norm_num]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hn' : n ≠ 0 := by exact_mod_cast h
  have hv := ((padicValInt_dvd_iff _ _).mp hd).resolve_left hn'
  rw [padicValRat.of_int]
  omega

lemma integer_obstruction {a u v w : ℚ[X]} {s p k : ℤ}
    (ht : (s:ZMod 3)=1) (hp : (p:ZMod 3)≠0) (hk : (k:ZMod 9)=0)
    (hc : ∀ f ∈ ({a,u,v,w} : Set ℚ[X]), ∃ n : ℤ, f.coeff 0=(n:ℚ) ∧ (n:ZMod 3)=0)
    (eq : (C (s:ℚ)+a)^3+3*((C (s:ℚ)+a)*(u^2+v^2+w^2)+2*u*v*w)-(C (s:ℚ))^3 =
      C (k:ℚ)+C (p:ℚ)*X) :
    ∃ r : ℚ, 3/2 < r ∧ (3:ℤ) ∣ (r.den:ℤ) ∧
      (∀ f ∈ ({a,u,v,w} : Set ℚ[X]), ∀ j : ℕ, 0 < j → f.coeff j≠0 → rate f j ≤ r) ∧
      (∃ f ∈ ({a,u,v,w} : Set ℚ[X]), ∃ j : ℕ, 0 < j ∧ f.coeff j≠0 ∧ rate f j=r) ∧
      ∃ U V W B : (ZMod 3)[X], B≠0 ∧ Layer r.den r.num ((r.den:ℤ)/3) a B ∧
        Layer r.den r.num 0 u U ∧ Layer r.den r.num 0 v V ∧ Layer r.den r.num 0 w W ∧
        U^2+V^2+W^2-U*V*W= -B^3 := by
  refine obstruction a u v w (fun e => ht ▸ modint s e) (modint p) hp (int_two k hk) ?_ eq
  intro f hf
  obtain ⟨n,hn,hn'⟩ := hc f hf
  rw [hn]
  exact int_positive n hn'

end WeightedThree

/-! ## Translation to four unit constant terms -/

namespace WeightedThree

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L14-L15 (via LTS Wiki)
-- Reduction from 9 to 3 is written out explicitly below.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L17-L19 (via LTS Wiki)
theorem unit9 (a : ZMod 9) :
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) a ≠ 0 → a ^ 6 = 1 := by
  fin_cases a <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L36-L38 (via LTS Wiki)
theorem cubeCases (a : ZMod 9) :
    a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = -1 := by
  fin_cases a <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L40-L42 (via LTS Wiki)
theorem cubeOne (a : ZMod 9) :
    a ^ 3 = 1 → (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) a = 1 := by
  fin_cases a <;> decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L44-L66 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
theorem fourCubes
    (a b c d : ZMod 9)
    (h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 4) :
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) a = 1 ∧ (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) b = 1 ∧
      (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) c = 1 ∧ (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) d = 1 := by
  have hall :
      a ^ 3 = 1 ∧ b ^ 3 = 1 ∧
        c ^ 3 = 1 ∧ d ^ 3 = 1 := by
    rcases cubeCases a with ha | ha | ha <;>
      rcases cubeCases b with hb | hb | hb <;>
      rcases cubeCases c with hc | hc | hc <;>
      rcases cubeCases d with hd | hd | hd <;>
      rw [ha, hb, hc, hd] at h ⊢ <;>
      first
      | decide
      | exfalso
        revert h
        decide
  exact ⟨cubeOne a hall.1,
    cubeOne b hall.2.1,
    cubeOne c hall.2.2.1,
    cubeOne d hall.2.2.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L68-L83 (via LTS Wiki)
theorem shiftExists
    (P Q : ℤ) (hP : (P : ZMod 3) ≠ 0) :
    ∃ t : ℤ,
      (P : ZMod 9) * (t : ZMod 9) +
        (Q : ZMod 9) = 4 := by
  have hp : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) (P : ZMod 9) ≠ 0 := by
    simpa only [map_intCast] using hP
  have hu := unit9 (P : ZMod 9) hp
  refine ⟨(4 - Q) * P ^ 5, ?_⟩
  push_cast
  calc
    (P : ZMod 9) * ((4 - (Q : ZMod 9)) *
        (P : ZMod 9) ^ 5) + (Q : ZMod 9) =
        (4 - (Q : ZMod 9)) * (P : ZMod 9) ^ 6 +
          (Q : ZMod 9) := by ring
    _ = 4 := by rw [hu]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-446494.R2.H1.lean#L85-L144 (via LTS Wiki)
theorem valuesOne
    (α : Fin 4 → Polynomial ℚ) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ,
      ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 =
      C (P : ℚ) * X + C (Q : ℚ))
    (z : ℤ)
    (hz : (P : ZMod 9) * (z : ZMod 9) +
      (Q : ZMod 9) = 4) :
    ∃ a : Fin 4 → ℤ,
      (∀ i, (α i).eval (z : ℚ) = (a i : ℚ)) ∧
      (∀ i, (a i : ZMod 3) = 1) := by
  classical
  choose a ha using fun i : Fin 4 => hv i z
  have he := congrArg
    (fun f : Polynomial ℚ => f.eval (z : ℚ)) hs
  simp only [Polynomial.eval_finsetSum,
    Polynomial.eval_pow, ha, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at he
  have heZ : ∑ i : Fin 4, a i ^ 3 = P * z + Q := by
    exact_mod_cast he
  have he9 := congrArg (Int.castRingHom (ZMod 9)) heZ
  simp only [map_sum, map_pow, map_add, map_mul] at he9
  simp only [Int.coe_castRingHom] at he9
  have hsum9 :
      ∑ i : Fin 4, (a i : ZMod 9) ^ 3 = 4 :=
    he9.trans hz
  have hh := fourCubes
    (a 0 : ZMod 9) (a 1 : ZMod 9)
    (a 2 : ZMod 9) (a 3 : ZMod 9)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hsum9)
  refine ⟨a, ha, ?_⟩
  intro i
  have hlt : i.val < 4 := i.isLt
  have hi :
      i.val = 0 ∨ i.val = 1 ∨
        i.val = 2 ∨ i.val = 3 := by
    omega
  rcases hi with hi | hi | hi | hi
  · have ei : i = (0 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.1
  · have ei : i = (1 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.2.1
  · have ei : i = (2 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.2.2.1
  · have ei : i = (3 : Fin 4) := by
      apply Fin.ext
      exact hi
    rw [ei]
    simpa only [map_intCast] using hh.2.2.2

theorem initial (α : Fin 4 → ℚ[X]) {P Q : ℤ}
    (hv : ∀ i : Fin 4, ∀ x : ℤ, ∃ w : ℤ, (α i).eval (x:ℚ)=(w:ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (hp : ¬ (3:ℤ) ∣ P) :
    ∃ t : ℤ, (P:ZMod 9)*t+Q = 4 ∧
     ∃ a : Fin 4 → ℤ, (∀ i, (α i).eval (t:ℚ)=(a i:ℚ)) ∧ (∀ i, (a i:ZMod 3)=1) := by
  have hP : (P:ZMod 3) ≠ 0 := fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  obtain ⟨t,ht⟩ := shiftExists P Q hP
  exact ⟨t,ht,valuesOne α P Q hv hs t ht⟩

end WeightedThree

namespace WeightedThree

lemma first_cubes (s : ℤ) (hs : (s:ZMod 3)=1) : (s:ZMod 9)^3=1 := by
  have hd : (3:ℤ) ∣ s-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; rw [hs,sub_self])
  obtain ⟨n,hn⟩ := hd
  have he : s=1+3*n := by omega
  rw [he]
  push_cast
  have h : ∀ a : ZMod 9,(1+3*a)^3=1 := by decide
  exact h _

lemma transformed {a b c d : ℚ[X]} {a₀ b₀ c₀ d₀ P Q : ℤ}
    (ha : a.coeff 0=(a₀:ℚ)) (hb : b.coeff 0=(b₀:ℚ))
    (hc : c.coeff 0=(c₀:ℚ)) (hd : d.coeff 0=(d₀:ℚ))
    (ha₀ : (a₀:ZMod 3)=1) (hb₀ : (b₀:ZMod 3)=1)
    (hc₀ : (c₀:ZMod 3)=1) (hd₀ : (d₀:ZMod 3)=1)
    (hp : ¬ (3:ℤ) ∣ P) (hq : (Q:ZMod 9)=4)
    (eq : a^3+b^3+c^3+d^3=C (P:ℚ)*X+C (Q:ℚ)) :
    let g := a+b+c+d-C ((a₀+b₀+c₀+d₀:ℤ):ℚ)
    let u := a+b-c-d
    let v := a-b+c-d
    let w := a-b-c+d
    ∃ r : ℚ, 3/2 < r ∧ (3:ℤ) ∣ (r.den:ℤ) ∧
      (∀ f ∈ ({g,u,v,w} : Set ℚ[X]), ∀ j : ℕ, 0 < j → f.coeff j≠0 → rate f j ≤ r) ∧
      (∃ f ∈ ({g,u,v,w} : Set ℚ[X]), ∃ j : ℕ, 0 < j ∧ f.coeff j≠0 ∧ rate f j=r) ∧
      ∃ U V W B : (ZMod 3)[X], B≠0 ∧ Layer r.den r.num ((r.den:ℤ)/3) g B ∧
        Layer r.den r.num 0 u U ∧ Layer r.den r.num 0 v V ∧ Layer r.den r.num 0 w W ∧
        U^2+V^2+W^2-U*V*W= -B^3 := by
  let s := a₀+b₀+c₀+d₀
  have ht : (s:ZMod 3)=1 := by
    dsimp [s]; push_cast; rw [ha₀,hb₀,hc₀,hd₀]; decide
  have hx : ((16*P:ℤ):ZMod 3)≠0 := by
    push_cast
    exact mul_ne_zero (by decide) (fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  have hk : ((16*Q-s^3:ℤ):ZMod 9)=0 := by
    push_cast
    rw [hq,first_cubes s ht]; decide
  intro g u v w
  apply integer_obstruction ht hx hk
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with h|h|h|h <;> subst f
    · refine ⟨0,?_,by simp⟩
      simp [g,ha,hb,hc,hd]
    · refine ⟨a₀+b₀-c₀-d₀,?_,?_⟩
      · simp [u,ha,hb,hc,hd]
      · push_cast;rw [ha₀,hb₀,hc₀,hd₀];decide
    · refine ⟨a₀-b₀+c₀-d₀,?_,?_⟩
      · simp [v,ha,hb,hc,hd]
      · push_cast;rw [ha₀,hb₀,hc₀,hd₀];decide
    · refine ⟨a₀-b₀-c₀+d₀,?_,?_⟩
      · simp [w,ha,hb,hc,hd]
      · push_cast;rw [ha₀,hb₀,hc₀,hd₀];decide
  · dsimp [s,g,u,v,w]
    push_cast
    simp only [_root_.map_add,_root_.map_sub,_root_.map_pow,_root_.map_mul,C_ofNat]
    linear_combination 16*eq

end WeightedThree

/-! ## A necessary condition in arbitrary degree -/

namespace WeightedThree

theorem counterexample_shape (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ x : ℤ, ∃ w : ℤ, (α i).eval (x:ℚ)=(w:ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (hp : ¬ (3:ℤ) ∣ P) :
    ∃ t : ℤ, (P:ZMod 9)*t+Q=4 ∧
    let f := fun i => (α i).comp (X+C (t:ℚ))
    let s := f 0+f 1+f 2+f 3
    let g := s-C (s.coeff 0)
    let u := f 0+f 1-f 2-f 3
    let v := f 0-f 1+f 2-f 3
    let w := f 0-f 1-f 2+f 3
    ∃ r : ℚ, 3/2 < r ∧ (3:ℤ) ∣ (r.den:ℤ) ∧
      (∀ F ∈ ({g,u,v,w} : Set ℚ[X]), ∀ j : ℕ, 0 < j → F.coeff j≠0 → rate F j ≤ r) ∧
      (∃ F ∈ ({g,u,v,w} : Set ℚ[X]), ∃ j : ℕ, 0 < j ∧ F.coeff j≠0 ∧ rate F j=r) ∧
      ∃ U V W B : (ZMod 3)[X], B≠0 ∧ Layer r.den r.num ((r.den:ℤ)/3) g B ∧
        Layer r.den r.num 0 u U ∧ Layer r.den r.num 0 v V ∧ Layer r.den r.num 0 w W ∧
        U^2+V^2+W^2-U*V*W= -B^3 := by
  obtain ⟨t,ht,x,hx,hx'⟩ := initial α hv hs hp
  refine ⟨t,ht,?_⟩
  intro f s g u v w
  have hf (i : Fin 4) : (f i).coeff 0=(x i:ℚ) := by
    simp [f,coeff_zero_eq_eval_zero,eval_comp,hx]
  have eq : f 0^3+f 1^3+f 2^3+f 3^3 = C (P:ℚ)*X+C ((P*t+Q:ℤ):ℚ) := by
    rw [Fin.sum_univ_four] at hs
    have h := congrArg (fun p : ℚ[X] => p.comp (X+C (t:ℚ))) hs
    simp only [add_comp,pow_comp,mul_comp,C_comp,X_comp] at h
    dsimp [f]
    push_cast
    rw [_root_.map_add,_root_.map_mul]
    linear_combination h
  have hq : ((P*t+Q:ℤ):ZMod 9)=4 := by push_cast;exact ht
  have hh := transformed (hf 0) (hf 1) (hf 2) (hf 3) (hx' 0) (hx' 1) (hx' 2) (hx' 3) hp hq eq
  have gh : g=f 0+f 1+f 2+f 3-C ((x 0+x 1+x 2+x 3:ℤ):ℚ) := by
    dsimp [g,s]
    simp only [coeff_add,hf,Int.cast_add]
  rw [gh]
  exact hh

lemma div_three_at_max {F : ℚ[X]} {r : ℚ} {j : ℕ}
    (hr : (3:ℤ) ∣ (r.den:ℤ)) (he : rate F j=r) (hj : 0 < j) :
    (3:ℕ) ∣ j := by
  have h : 0 = (r.den:ℤ)*padicValRat 3 (F.coeff j) + r.num*j := by
    apply (rate_eq hj (show (0:ℤ)<r.den by exact_mod_cast r.den_pos)).mp
    simpa using he.trans r.num_div_den.symm
  have h3 : (3:ℤ) ∣ r.num * j := by
    rw [show r.num*(j:ℤ) = -((r.den:ℤ)*padicValRat 3 (F.coeff j)) by linarith]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hr _)
  rcases (show Prime (3:ℤ) by norm_num).dvd_or_dvd h3 with hn|hd
  · have hnr : 3 ∣ r.num.natAbs := Int.ofNat_dvd_left.mp hn
    have hdr : 3 ∣ r.den := Int.natCast_dvd_natCast.mp hr
    have hh := Nat.dvd_gcd hnr hdr
    rw [r.reduced.gcd_eq_one] at hh
    omega
  · exact Int.natCast_dvd_natCast.mp hd

end WeightedThree

/-! ## Integral interpolation in the Newton basis -/

namespace WeightedThree

noncomputable def bin (n : ℕ) : ℚ[X] := C (n.factorial:ℚ)⁻¹ * descPochhammer ℚ n

lemma bin_eval (n i : ℕ) : (bin n).eval (i:ℚ) = i.choose n := by
  rw [bin,eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,div_eq_inv_mul]

lemma bin_deg (n : ℕ) : (bin n).natDegree ≤ n := by
  unfold bin
  exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ n).le

/-- An integer-valued polynomial is an integral combination of binomial
polynomials. Only integer values at 0 through d are needed. -/
lemma expand_int (f : ℚ[X]) (d : ℕ) (hd : f.natDegree ≤ d)
    (hv : ∀ i : ℕ, i ≤ d → ∃ x : ℤ, f.eval (i:ℚ) = (x:ℚ)) :
    ∃ c : ℕ → ℤ, f=∑ j ∈ Finset.range (d+1), C ((c j):ℚ)*bin j := by
  have aux : ∀ n, n ≤ d+1 → ∃ c : ℕ → ℤ, ∀ k : ℕ, k<n →
      f.eval (k:ℚ)=∑ j ∈ Finset.range n, (c j:ℚ)*(k.choose j:ℚ) := by
    intro n hn
    induction n with
    | zero => exact ⟨fun _ => 0,by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih (by omega)
      obtain ⟨x,hx⟩ := hv n (by omega)
      let y : ℤ := x-∑ j ∈ Finset.range n, c j*(n.choose j:ℤ)
      refine ⟨fun j => if j=n then y else c j,?_⟩
      intro k hk
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hr : ∑ j ∈ Finset.range n, ((if j=n then y else c j : ℤ):ℚ)*(k.choose j:ℚ) =
          ∑ j ∈ Finset.range n, (c j:ℚ)*(k.choose j:ℚ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg (Finset.mem_range.mp hi).ne]
      rw [hr]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he|hl
      · subst k
        dsimp [y]
        rw [hx,Nat.choose_self]
        push_cast
        ring
      · rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero,mul_zero,add_zero,hc k hl]
  obtain ⟨c,hc⟩ := aux (d+1) le_rfl
  refine ⟨c,?_⟩
  apply eq_of_natDegree_lt_card_of_eval_eq (f:=fun i : Fin (d+1) => (i.val:ℚ))
  · intro i j h
    dsimp at h
    exact Fin.ext (by exact_mod_cast h)
  · intro i
    rw [hc i.val i.isLt,eval_finsetSum]
    simp only [eval_mul,eval_C,bin_eval]
  · rw [Fintype.card_fin,max_lt_iff]
    refine ⟨by omega, Nat.lt_succ_of_le ?_⟩
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans ((bin_deg i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end WeightedThree

/-! ## Stirling numbers and a finite coefficient certificate -/

namespace WeightedThree

def nextRow (n : ℤ) : ℤ → List ℤ → List ℤ
  | last, [] => [last]
  | last, z::zs => (last-n*z)::nextRow n z zs

def row : ℕ → List ℤ
  | 0 => [1]
  | n+1 => nextRow n 0 (row n)

lemma head_next (a b : ℤ) (L : List ℤ) :
    (nextRow a b L)[0]?.getD 0 = b - a * (L[0]?.getD 0) := by
  cases L <;> simp [nextRow]

lemma succ_next (a b : ℤ) (L : List ℤ) (j : ℕ) :
    (nextRow a b L)[j+1]?.getD 0 = L[j]?.getD 0 - a * (L[j+1]?.getD 0) := by
  induction j generalizing b L with
  | zero =>
    cases L with
    | nil => simp [nextRow]
    | cons z L => simpa [nextRow] using head_next a z L
  | succ j ih =>
    cases L with
    | nil => simp [nextRow]
    | cons z L => simpa [nextRow] using ih z L

lemma stirling (n k : ℕ) :
    (descPochhammer ℤ n).coeff k = (row n)[k]?.getD 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [row,coeff_one]
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, ← C_eq_natCast, coeff_mul_C, row]
    cases k with
    | zero => rw [coeff_mul_X_zero,head_next,ih];ring
    | succ j => rw [coeff_mul_X, succ_next,ih,ih];ring

end WeightedThree

namespace WeightedThree

def lim (j : ℕ) : ℕ :=
  [0,3,5,7,9,10,11,12,13,13,15,16,17,18][j]?.getD 19

def digit (j n : ℕ) : ℤ := (row n)[j]?.getD 0
def factor (n : ℕ) : ℤ := (Nat.factorial 44 : ℤ)/(Nat.factorial n : ℤ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma cert : ∀ n : Fin 45,
    (∀ j : Fin 14, (3:ℤ)^19 ∣ (3:ℤ)^(lim j) * factor n * digit j n) ∧
    (3:ℤ)^20 ∣ factor n*(3^9*digit 4 n+3^11*digit 6 n+3^13*digit 8 n) := by
  decide +kernel

end WeightedThree

namespace WeightedThree

def oddPart : ℤ := 2287154526123895638057512760177065984000000000

lemma odd_ne : (oddPart : ZMod 3) ≠ 0 := by decide +kernel

lemma scale_fact : ((Nat.factorial 44 : ℕ) : ℤ) = 3^19 * oddPart := by decide +kernel

lemma factor_eq (n : ℕ) (hn : n ≤ 44) :
    factor n * (n.factorial:ℤ) = Nat.factorial 44 := by
  apply Int.ediv_mul_cancel
  exact_mod_cast Nat.factorial_dvd_factorial hn

lemma bin_scale (n j : ℕ) (hn : n ≤ 44) :
    (Nat.factorial 44:ℚ) * (bin n).coeff j = ((factor n * digit j n:ℤ):ℚ) := by
  have hd : (descPochhammer ℚ n).coeff j=((digit j n):ℚ) := by
    rw [← descPochhammer_map (Int.castRingHom ℚ),coeff_map,stirling]
    rfl
  have hh := congrArg (fun z : ℤ => (z:ℚ)) (factor_eq n hn)
  push_cast at hh
  unfold bin
  rw [coeff_C_mul,hd,← hh]
  push_cast
  have h0 : (n.factorial:ℚ)≠0 := by positivity
  field_simp

lemma cap (j : ℕ) (hj : 14 ≤ j) : lim j = 19 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [hk,add_comm]
  rfl

lemma cert_all (n : ℕ) (hn : n ≤ 44) (j : ℕ) :
    (3:ℤ)^19 ∣ 3^(lim j)*factor n*digit j n := by
  rcases lt_or_ge j 14 with h|h
  · exact (cert ⟨n,by omega⟩).1 ⟨j,h⟩
  rw [cap _ h,mul_assoc]
  exact dvd_mul_right _ _

lemma bound (p : ℚ[X]) (hd : p.natDegree ≤ 44)
    (hv : ∀ i : ℕ, i ≤ 44 → ∃ x : ℤ, p.eval (i:ℚ)=(x:ℚ)) :
    (∀ j, AtLeast 1 (-(lim j:ℤ)-1) (p.coeff j) 0) ∧
    AtLeast 1 0 (3^9*p.coeff 4+3^11*p.coeff 6+3^13*p.coeff 8) 0 := by
  obtain ⟨b,hb⟩ := expand_int p 44 hd hv
  let S := fun j => ∑ n ∈ Finset.range 45, b n*(factor n * digit j n)
  have he (j : ℕ) : ((3:ℚ)^19*oddPart)*p.coeff j = (S j:ℚ) := by
    have h0 := congrArg (fun z : ℤ => (z:ℚ)) scale_fact
    simp only [Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h0
    rw [← h0,hb,finsetSum_coeff,Finset.mul_sum]
    unfold S
    push_cast
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [coeff_C_mul]
    have heq := bin_scale n j (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    push_cast at heq
    rw [← heq]
    ring
  have ho := AtLeast.unit_cast odd_ne
  constructor
  · intro j
    have hD : (3:ℤ)^19 ∣ 3^(lim j)*S j := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.dvd_sum (fun n hn => ?_)
      rw [show (3:ℤ)^lim j*(b n*(factor n*digit j n))=b n*(3^lim j*factor n*digit j n) by ring]
      exact dvd_mul_of_dvd_right (cert_all n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) j) _
    obtain ⟨c,hc⟩ := hD
    have h1 := congrArg (fun z : ℤ => (z:ℚ)) hc
    push_cast at h1
    rw [← he] at h1
    refine ⟨-(lim j:ℤ),c,oddPart,odd_ne,?_,by omega,if_neg (by omega) |>.symm⟩
    rw [zpow_neg,zpow_natCast]
    field_simp
    linear_combination h1 / 3^19
  · have hD : (3:ℤ)^20 ∣ 3^9*S 4+3^11*S 6+3^13*S 8 := by
      dsimp [S]
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.dvd_sum (fun n hn => ?_)
      convert dvd_mul_of_dvd_right (cert ⟨n,Finset.mem_range.mp hn⟩).2 (b n) using 1 <;> norm_num
      ring
    obtain ⟨c,hc⟩ := hD
    have h1 := congrArg (fun z : ℤ => (z:ℚ)) hc
    push_cast at h1
    rw [← he,← he,← he] at h1
    refine ⟨1,c,oddPart,odd_ne,?_,by omega,if_neg (by omega) |>.symm⟩
    rw [zpow_one]
    field_simp
    linear_combination h1 / 3^20

end WeightedThree

/-! ## The three candidate slopes through degree 44 -/

namespace WeightedThree

lemma AtLeast.ineq {d e : ℤ} {q : ℚ} {z : ZMod 3}
    (he : 0 < e) (h : AtLeast e d q z) (hq : q ≠ 0) :
    d ≤ e*padicValRat 3 q := by
  by_contra! ht
  exact ((h.weaken ht).nonzero_iff he).mpr ⟨hq,rfl⟩ rfl

lemma AtLeast.strong {d e : ℤ} {q : ℚ}
    (he : 0 < e) (h : AtLeast e d q 0) (hq : q ≠ 0) :
    d < e*padicValRat 3 q := by
  refine (h.ineq he hq).lt_of_ne ?_
  intro h0
  exact (h.nonzero_iff he).mpr ⟨hq,h0⟩ rfl

lemma lim_le (j : ℕ) : lim j ≤ 19 := by
  rcases lt_or_ge j 14 with h|h
  · interval_cases j <;> decide
  · rw [cap j h]

lemma bval {f : ℚ[X]} (hb : ∀ j, AtLeast 1 (-(lim j:ℤ)-1) (f.coeff j) 0)
    (j : ℕ) (hn : f.coeff j≠0) : -(lim j:ℤ) ≤ padicValRat 3 (f.coeff j) := by
  have h := (hb j).strong (by decide) hn
  omega

lemma range_rates {r : ℚ} (hr : 3/2 < r) (hd : (3:ℤ) ∣ (r.den:ℤ))
    {f : ℚ[X]} {j : ℕ} (hj : 0<j) (hn : f.coeff j≠0) (hrj : rate f j=r)
    (hb : ∀ k, AtLeast 1 (-(lim k:ℤ)-1) (f.coeff k) 0) :
    r = 7/3 ∨ r = 11/6 ∨ r = 5/3 := by
  have hdj := div_three_at_max hd hrj hj
  have hval := bval hb j hn
  have hmax := lim_le j
  rw [← hrj, rate,lt_div_iff₀ (by exact_mod_cast hj)] at hr
  have h' : 3*(j:ℤ) < -2*padicValRat 3 (f.coeff j) := by
    have := (show 3*(j:ℚ) < -2*(padicValRat 3 (f.coeff j):ℚ) by linarith)
    exact_mod_cast this
  have hsub : j=3 ∨ j=6 ∨ j=9 ∨ j=12 := by omega
  rcases hsub with h|h|h|h <;> subst j
  · rw [show lim 3 = 7 by decide] at hval
    have hl : padicValRat 3 (f.coeff 3) = -7 ∨ padicValRat 3 (f.coeff 3) = -6 ∨
        padicValRat 3 (f.coeff 3) = -5 := by omega
    rw [← hrj, rate] at hd ⊢
    rcases hl with h|h|h
    · rw [h]; norm_num
    · rw [h] at hd; norm_num at hd
    · rw [h]; norm_num
  · rw [show lim 6 = 11 by decide] at hval
    have hl : padicValRat 3 (f.coeff 6) = -11 ∨ padicValRat 3 (f.coeff 6) = -10 := by omega
    rw [← hrj, rate]
    rcases hl with h|h <;> rw [h] <;> norm_num
  · rw [show lim 9 = 13 by decide] at hval
    omega
  · rw [show lim 12 = 17 by decide] at hval
    omega

lemma eighth {f : ℚ[X]}
    (h : AtLeast 1 0 (3^9*f.coeff 4+3^11*f.coeff 6+3^13*f.coeff 8) 0)
    (h4 : f.coeff 4 ≠ 0 → -6 ≤ padicValRat 3 (f.coeff 4))
    (h6 : f.coeff 6 ≠ 0 → -10 ≤ padicValRat 3 (f.coeff 6)) :
    f.coeff 8 ≠ 0 → -12 ≤ padicValRat 3 (f.coeff 8) := by
  have elim (k : ℕ) (p : ℚ) (hv : p≠0 → -(k:ℤ) < padicValRat 3 p) :
      AtLeast 1 0 (3^k*p) 0 := by
    apply AtLeast.of_lt (by decide)
    intro h0
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h0
    have hm : padicValRat 3 3=1 := by simpa using padicValRat.self (p:=3) (by decide)
    rw [padicValRat.mul h1 h2,padicValRat.pow,hm]
    have := hv h2
    omega
  have h1 := elim 9 (f.coeff 4) (fun hn => by have := h4 hn;omega)
  have h2 := elim 11 (f.coeff 6) (fun hn => by have := h6 hn;omega)
  have h3 := h.add (by decide) (h1.add (by decide) h2).neg
  rw [add_right_comm,add_neg_cancel,zero_add,add_zero,neg_zero,add_zero] at h3
  intro h8
  have hval := h3.strong (by decide) (mul_ne_zero (by norm_num) h8)
  have hm : padicValRat 3 3=1 := by simpa using padicValRat.self (p:=3) (by decide)
  rw [padicValRat.mul (by norm_num : (3:ℚ)^13≠0) h8,padicValRat.pow,hm] at hval
  omega
end WeightedThree

/-! ## A sharper bound on the trace -/

namespace WeightedThree

lemma trace_line {s s₀ u v w : ℚ[X]} {D U V W : (ZMod 3)[X]} {p q : ZMod 3}
    (h₀ : Layer 1 2 0 s₀ 1) (hd : Layer 1 2 1 (s-s₀) D)
    (hu : Layer 1 2 1 u U) (hv : Layer 1 2 1 v V) (hw : Layer 1 2 1 w W)
    (hz : Layer 1 2 2 (s^3+3*(s*(u^2+v^2+w^2)+2*u*v*w)-s₀^3) (C q+C p*X)) :
    D=C q+C p*X := by
  have h : (0:ℤ)<1 := by norm_num
  have hs : Layer 1 2 0 s 1 := by
    simpa using (hd.weaken (by decide : (0:ℤ)<1)).add h h₀
  have hc : Layer 1 2 2 ((s-s₀)^3) 0 := (hd.cubed h).weaken (by decide)
  have hl : Layer 1 2 2 (3*(s₀*s*(s-s₀))) D := by
    simpa using (((h₀.mul h hs).mul h hd).shifted h)
  have hq := (hu.squared h).add h (hv.squared h)
  have hsq := hs.mul h (hq.add h (hw.squared h))
  have hpr := (((Layer.two (m:=2) h).mul h hu).mul h hv).mul h hw
  have hs1 : Layer 1 2 1 (s*(u^2+v^2+w^2)) 0 := hsq.weaken (by decide)
  have hp1 : Layer 1 2 1 (2*u*v*w) 0 := hpr.weaken (by decide)
  have ht := (hc.add h hl).add h ((hs1.add h hp1).shifted h)
  rw [show (s-s₀)^3+3*(s₀*s*(s-s₀))+3*(s*(u^2+v^2+w^2)+2*u*v*w) =
    s^3+3*(s*(u^2+v^2+w^2)+2*u*v*w)-s₀^3 by ring,zero_add,add_zero,add_zero] at ht
  exact ht.unique h hz

lemma small_trace {a u v w : ℚ[X]} {s p k : ℤ} {r : ℚ}
    (ht : (s:ZMod 3)=1) (hk : (k:ZMod 9)=0)
    (hc : ∀ f ∈ ({a,u,v,w} : Set ℚ[X]), ∃ n : ℤ, f.coeff 0=(n:ℚ) ∧ (n:ZMod 3)=0)
    (eq : (C (s:ℚ)+a)^3+3*((C (s:ℚ)+a)*(u^2+v^2+w^2)+2*u*v*w)-(C (s:ℚ))^3 =
      C (k:ℚ)+C (p:ℚ)*X)
    (hr : r<2)
    (hm : ∀ f ∈ ({a,u,v,w} : Set ℚ[X]), ∀ j : ℕ, 0 < j → f.coeff j≠0 → rate f j ≤ r) :
    ∀ j : ℕ, 2≤j → a.coeff j≠0 → 2-2*(j:ℤ) ≤ padicValRat 3 (a.coeff j) := by
  have h0 : (0:ℤ)<1 := by decide
  have prof (f : ℚ[X]) (hf : f ∈ ({a,u,v,w} : Set ℚ[X])) :
      ∃ F, Layer 1 2 1 f F := by
    apply Layer.of_val h0
    intro j hn
    rcases Nat.eq_zero_or_pos j with hz|hj
    · subst j
      obtain ⟨n,hen,hn'⟩ := hc f hf
      rw [hen] at hn ⊢
      have := int_positive _ hn' hn
      omega
    · have h1 := (hm f hf j hj hn).trans_lt hr
      rw [rate,div_lt_iff₀ (by positivity)] at h1
      have h2 : -(padicValRat 3 (f.coeff j)) < 2*(j:ℤ) := by exact_mod_cast h1
      omega
  obtain ⟨D,hD⟩ := prof a (by simp)
  obtain ⟨U,hU⟩ := prof u (by simp)
  obtain ⟨V,hV⟩ := prof v (by simp)
  obtain ⟨W,hW⟩ := prof w (by simp)
  obtain ⟨q,hq⟩ := AtLeast.of_val (p:=(k:ℚ)) (d:=2) h0
    (fun h => by simpa using int_two k hk h)
  have h₀ : Layer 1 2 0 (C (s:ℚ)) 1 := by
    simpa [ht] using Layer.const (m:=2) h0 (modint s 1)
  have hZ := (Layer.const (m:=2) h0 hq).add h0 (Layer.linear (m:=2) h0 (modint p 1))
  rw [← eq] at hZ
  have hD' := trace_line (s:=C (s:ℚ)+a) (D:=D) h₀ (by simpa using hD) hU hV hW hZ
  intro j hj hn
  have h := hD j
  rw [hD',coeff_add,coeff_C,coeff_C_mul_X,if_neg (by omega),if_neg (by omega),add_zero] at h
  have := h.strong h0 hn
  omega

end WeightedThree

/-! ## Exclusion of the slopes 11/6 and 7/3 -/

namespace WeightedThree

def Good (f : ℚ[X]) : Prop :=
    (∀ j, AtLeast 1 (-(lim j:ℤ)-1) (f.coeff j) 0) ∧
    AtLeast 1 0 (3^9*f.coeff 4+3^11*f.coeff 6+3^13*f.coeff 8) 0

lemma two_terms {F : (ZMod 3)[X]} {a b : ℕ} (hne : a ≠ b)
    (h : ∀ j, F.coeff j ≠ 0 → j=a ∨ j=b) :
    F=C (F.coeff a)*X^a+C (F.coeff b)*X^b := by
  ext j
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases ha : j=a
  · subst j; simp [hne]
  by_cases hb : j=b
  · subst j; simp [hne.symm]
  rw [if_neg ha,if_neg hb,zero_add]
  exact by_contra (fun hh => (h j hh).elim ha hb)

lemma one_term {F : (ZMod 3)[X]} {a : ℕ}
    (h : ∀ j, F.coeff j ≠ 0 → j=a) :
    F=C (F.coeff a)*X^a := by
  ext j
  rw [coeff_C_mul_X_pow]
  split
  · subst j;rfl
  · exact by_contra (fun hh => by have := h j hh; contradiction)

lemma low_degree {e m d : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]}
    (he : 0 < e) (h : Layer e m d f F) (hb : Good f)
    {j : ℕ} (hj : F.coeff j≠0) :
    f.coeff j≠0 ∧ d-m*(j:ℤ) = e*padicValRat 3 (f.coeff j) ∧
      -(lim j:ℤ) ≤ padicValRat 3 (f.coeff j) := by
  obtain ⟨hn,heq⟩ := ((h j).nonzero_iff he).mp hj
  exact ⟨hn,heq,bval hb.1 _ hn⟩

lemma eleven {f : ℚ[X]} {B : (ZMod 3)[X]}
    (hb : Good f) (h : Layer 6 11 2 f B)
    (hl : ∀ j : ℕ, 2≤j → f.coeff j≠0 → 2-2*(j:ℤ) ≤ padicValRat 3 (f.coeff j)) :
    B=0 := by
  ext j
  rw [coeff_zero]
  by_contra hn
  obtain ⟨hn',he,hv⟩ := low_degree (by decide) h hb hn
  have := lim_le j
  have : j=4 ∨ j=10 := by omega
  rcases this with rfl | rfl
  · have := hl 4 (by decide) hn'; omega
  · rw [show lim 10=15 by decide] at hv
    omega

lemma seven_u {f : ℚ[X]} {F : (ZMod 3)[X]}
    (hb : Good f) (h : Layer 3 7 0 f F) (h0 : eval 0 F=0) :
    F=C (F.coeff 3)*X^3 := by
  apply one_term
  intro j hj
  obtain ⟨_,he,hv⟩ := low_degree (by decide) h hb hj
  have := lim_le j
  have hj0 : j≠0 := by intro hz;subst j;rw [coeff_zero_eq_eval_zero,h0] at hj; contradiction
  have : j=3 ∨ j=6 := by omega
  rcases this with h3|rfl
  · exact h3
  · rw [show lim 6=11 by decide] at hv; omega

lemma seven_b {f : ℚ[X]} {B : (ZMod 3)[X]}
    (hb : Good f) (h : Layer 3 7 1 f B) :
    B=C (B.coeff 1)*X^1+C (B.coeff 4)*X^4 := by
  apply two_terms (by decide)
  intro j hj
  obtain ⟨_,he,hv⟩ := low_degree (by decide) h hb hj
  have := lim_le j
  by_contra hd
  have : j=7 := by omega
  subst j
  rw [show lim 7=12 by decide] at hv
  omega

lemma five_u {f : ℚ[X]} {F : (ZMod 3)[X]}
    (hb : Good f) (h : Layer 3 5 0 f F) (h0 : eval 0 F=0) :
    F=C (F.coeff 3)*X^3+C (F.coeff 6)*X^6 := by
  apply two_terms (by decide)
  intro j hj
  obtain ⟨_,he,hv⟩ := low_degree (by decide) h hb hj
  have := lim_le j
  have hj0 : j≠0 := by intro hz;subst j;rw [coeff_zero_eq_eval_zero,h0] at hj; contradiction
  by_contra hd
  have : j=9 := by omega
  subst j
  rw [show lim 9=13 by decide] at hv
  omega

lemma five_next {f : ℚ[X]} {D : (ZMod 3)[X]}
    (hb : Good f) (h : Layer 3 5 1 f D) :
    D=C (D.coeff 2)*X^2+C (D.coeff 5)*X^5 := by
  apply two_terms (by decide)
  intro j hj
  obtain ⟨hn,he,hv⟩ := low_degree (by decide) h hb hj
  have := lim_le j
  by_contra hd
  have : j=8 ∨ j=11 := by omega
  rcases this with rfl|rfl
  · have h4 : f.coeff 4≠0 → -6 ≤ padicValRat 3 (f.coeff 4) := by
      intro hf
      have := (h 4).ineq (by decide) hf
      omega
    have h6 : f.coeff 6≠0 → -10 ≤ padicValRat 3 (f.coeff 6) := by
      intro hf
      have := (h 6).ineq (by decide) hf
      omega
    have := eighth hb.2 h4 h6 hn
    omega
  · rw [show lim 11=16 by decide] at hv
    omega

lemma five_b {f : ℚ[X]} {B : (ZMod 3)[X]}
    (hb : Good f) (h : Layer 3 5 1 f B)
    (hl : ∀ j : ℕ, 2≤j → f.coeff j≠0 → 2-2*(j:ℤ) ≤ padicValRat 3 (f.coeff j)) :
    B=C (B.coeff 5)*X^5 := by
  have he : B.coeff 2=0 := by
    by_contra hn
    obtain ⟨hn',he,_⟩ := low_degree (by decide) h hb hn
    have := hl 2 (by decide) hn'
    omega
  simpa only [he,map_zero,zero_mul,zero_add] using five_next hb h

end WeightedThree

namespace WeightedThree

noncomputable def select (f : ℚ[X]) : ℚ[X] :=
  C (f.coeff 3)*X^3+C (f.coeff 6)*X^6

lemma layerMon {e m d : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]} (he : 0<e)
    (h : Layer e m d f F) (i : ℕ) :
    Layer e m d (C (f.coeff i)*X^i) (C (F.coeff i)*X^i) := by
  intro j
  rw [coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  split
  · subst j; exact h _
  · exact AtLeast.zero he _

lemma peel {f : ℚ[X]} {F : (ZMod 3)[X]} (hb : Good f)
    (h : Layer 3 5 0 f F) (h0 : eval 0 F=0) :
    Layer 3 5 0 (select f) F ∧
    ∃ D, Layer 3 5 1 (f-select f) D ∧ D=C (D.coeff 2)*X^2+C (D.coeff 5)*X^5 := by
  have hp : (0:ℤ)<3 := by decide
  have hsel : Layer 3 5 0 (select f) F := by
    have hh := (layerMon hp h 3).add hp (layerMon hp h 6)
    rwa [← five_u hb h h0] at hh
  have hr := h.sub hp hsel
  rw [sub_self] at hr
  obtain ⟨D,hD⟩ := hr.raise hp
  refine ⟨hsel,D,hD,?_⟩
  apply two_terms (by decide)
  intro j hj
  obtain ⟨hn,he⟩ := ((hD j).nonzero_iff hp).mp hj
  have hj3 : j≠3 := by intro heq;subst j;omega
  have hj6 : j≠6 := by intro heq;subst j;omega
  rw [coeff_sub,select,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg hj3,
    if_neg hj6,add_zero,sub_zero] at he hn
  have hv := bval hb.1 j hn
  have := lim_le j
  by_contra hd
  have : j=8 ∨ j=11 := by omega
  rcases this with rfl|rfl
  · have h4 : f.coeff 4≠0 → -6 ≤ padicValRat 3 (f.coeff 4) := by
      intro hf
      have := (h 4).ineq hp hf
      omega
    have h6 : f.coeff 6≠0 → -10 ≤ padicValRat 3 (f.coeff 6) := by
      intro hf
      have := (h 6).ineq hp hf
      omega
    have := eighth hb.2 h4 h6 hn
    omega
  · rw [show lim 11=16 by decide] at hv
    omega

lemma expanded (f : ℚ[X]) :
    ∃ q, select f=expand ℚ 3 q := by
  refine ⟨C (f.coeff 3)*X+C (f.coeff 6)*X^2,?_⟩
  simp only [select,_root_.map_add,_root_.map_mul,_root_.map_pow,expand_C,expand_X]
  ring

lemma nofour {f : ℚ[X]} {F : (ZMod 3)[X]}
    (hf : ∃ q, f=expand ℚ 3 q) (h : Layer 3 5 4 f F) : F=0 := by
  obtain ⟨q,rfl⟩ := hf
  ext j
  rw [coeff_zero]
  by_contra hn
  obtain ⟨hne,he⟩ := ((h j).nonzero_iff (by decide)).mp hn
  rw [coeff_expand (by decide : 0<3)] at hne
  split at hne
  · omega
  · contradiction

lemma seven_finish {a u v w : ℚ[X]} {B U V W : (ZMod 3)[X]}
    (ha : Good a) (hu : Good u) (hv : Good v) (hw : Good w)
    (hB : Layer 3 7 1 a B) (hU : Layer 3 7 0 u U) (hV : Layer 3 7 0 v V)
    (hW : Layer 3 7 0 w W) (eu : eval 0 U=0) (ev : eval 0 V=0) (ew : eval 0 W=0)
    (eq : U^2+V^2+W^2-U*V*W= -B^3) : B=0 := by
  rw [seven_u hu hU eu,seven_u hv hV ev,seven_u hw hW ew,seven_b ha hB,
    add_pow_char,_root_.mul_pow,_root_.mul_pow] at eq
  have hh : C ((U.coeff 3)^2+(V.coeff 3)^2+(W.coeff 3)^2)*X^6 -
      C (U.coeff 3*V.coeff 3*W.coeff 3)*X^9 =
      -(C ((B.coeff 1)^3)*X^3+C ((B.coeff 4)^3)*X^12) := by
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow]
    linear_combination eq
  have h1 := congrArg (fun p : (ZMod 3)[X] => p.coeff 3) hh
  have h4 := congrArg (fun p : (ZMod 3)[X] => p.coeff 12) hh
  simp only [coeff_sub,coeff_add,coeff_neg,coeff_C_mul_X_pow] at h1 h4
  have hc : ∀ b : ZMod 3, b^3=b := by decide
  norm_num [hc] at h1 h4
  rw [seven_b ha hB,h1,h4]
  simp

end WeightedThree

/-! ## The first variation at slope 5/3 -/

namespace WeightedThree

lemma diff_cube {a b : ℚ[X]} {B : (ZMod 3)[X]}
    (h : Layer 3 5 1 a B) (h' : Layer 3 5 1 b B) :
    Layer 3 5 4 (a^3-b^3) 0 := by
  have he : (0:ℤ) < 3 := by decide
  have hg := h.sub he h'
  rw [sub_self] at hg
  obtain ⟨D,hD⟩ := hg.raise he
  have h1 := (hD.cubed he).weaken (by decide : (4:ℤ)<3*(1+1))
  have h2 := (((h.mul he h').mul he hD).shifted he).weaken
    (by decide : (4:ℤ)<3+(1+1+(1+1)))
  have ht := h1.add he h2
  rwa [add_zero,show (a-b)^3+3*(a*b*(a-b))=a^3-b^3 by ring] at ht

lemma base_expanded {k t : ℚ} (a u v w : ℚ[X]) :
    ∃ q, (C (a.coeff 5)*X^5)^3+3*(C t*((select u)^2+(select v)^2+(select w)^2)
         +2*(select u)*(select v)*(select w))-C k=expand ℚ 3 q := by
  obtain ⟨p,hp⟩ := expanded u
  obtain ⟨r,hr⟩ := expanded v
  obtain ⟨s,hs⟩ := expanded w
  refine ⟨C (a.coeff 5)^3*X^5+3*(C t*(p^2+r^2+s^2)+2*p*r*s)-C k,?_⟩
  rw [hp,hr,hs]
  simp only [_root_.map_add,_root_.map_pow,_root_.map_mul,_root_.map_sub,
    _root_.map_ofNat,expand_C,expand_X]
  ring

lemma linearized {a u v w : ℚ[X]} {t k p : ℚ}
    {B U V W D E F : (ZMod 3)[X]} {p₀ : ZMod 3}
    (ht : AtLeast 3 0 t 1) (hp : AtLeast 3 0 p p₀)
    (hs : Layer 3 5 1 a B) (hb : B=C (B.coeff 5)*X^5)
    (hu : Layer 3 5 0 u U) (hv : Layer 3 5 0 v V) (hw : Layer 3 5 0 w W)
    (hu' : Layer 3 5 0 (select u) U) (hv' : Layer 3 5 0 (select v) V)
    (hw' : Layer 3 5 0 (select w) W)
    (hd : Layer 3 5 1 (u-select u) D) (he : Layer 3 5 1 (v-select v) E)
    (hf : Layer 3 5 1 (w-select w) F)
    (eq : (C t+a)^3+3*((C t+a)*(u^2+v^2+w^2)+2*u*v*w)-(C t)^3=C k+C p*X) :
    B*(1+U^2+V^2+W^2)+2*((U+V*W)*D+(V+U*W)*E+(W+U*V)*F)=0 := by
  have h : (0:ℤ)<3 := by decide
  have hT : Layer 3 5 0 (C t) 1 := by simpa using (Layer.const (m:=5) h ht)
  have ha : Layer 3 5 1 (C (a.coeff 5)*X^5) B := by
    have h' := layerMon h hs 5
    rwa [← hb] at h'
  have hS : Layer 3 5 0 (C t+a) 1 := by
    simpa using hT.add h (hs.weaken (by decide : (0:ℤ)<1))
  have h1 := (hT.mul h hS).mul h hs
  have h2 := hs.mul h (((hu.squared h).add h (hv.squared h)).add h (hw.squared h))
  have h3 := hT.mul h (((hd.mul h (hu.add h hu')).add h (he.mul h (hv.add h hv'))).add h
      (hf.mul h (hw.add h hw')))
  have hlast :=
    (hu'.mul h hv').mul h hf
  have h4 := (Layer.two (m:=5) h).mul h
    ((((hd.mul h hv).mul h hw).add h ((hu'.mul h he).mul h hw)).add h hlast)
  have h5 := ((((h1.add h h2).add h h3).add h h4).shifted h)
  have hL := (Layer.linear (m:=5) h hp).weaken (by decide : (4:ℤ)<5)
  have hbase := hL.sub h ((diff_cube hs ha).add h h5)
  have hbase' : Layer 3 5 4 ((C (a.coeff 5)*X^5)^3+
      3*(C t*((select u)^2+(select v)^2+(select w)^2)+2*(select u)*(select v)*(select w))-C k)
      (-(B*(1+U^2+V^2+W^2)+2*((U+V*W)*D+(V+U*W)*E+(W+U*V)*F))) := by
    convert hbase using 1
    · linear_combination eq
    · ring
  exact neg_eq_zero.mp (nofour (base_expanded a u v w) hbase')

end WeightedThree

/-! ## A certificate over the residue field -/

namespace WeightedThree

/- The three rows of indices 8, 11 and 17, with weights h, 1 and 1,
annihilate all unknowns in the first variation, but leave a nonzero constant. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma dual : ∀ a x b y c z h : ZMod 3, h ≠ 0 →
    a^2+b^2+c^2=0 →
    2*(a*x+b*y+c*z)-a*b*c=0 →
    x^2+y^2+z^2-a*b*z-a*y*c-x*b*c=0 →
    h^3-a*y*z-x*b*z-x*y*c=0 →
    -(x*y*z)=0 →
    h*(a^2+b^2+c^2+x^2+y^2+z^2) ≠ 0 ∧
    h*(x+b*c)+b*z+y*c=0 ∧ h*a+x+b*c+y*z=0 ∧
    h*(y+a*c)+a*z+x*c=0 ∧ h*b+y+a*c+x*z=0 ∧
    h*(z+a*b)+a*y+x*b=0 ∧ h*c+z+a*b+x*y=0 := by
  decide +kernel

end WeightedThree

namespace WeightedThree

set_option maxHeartbeats 1800000 in
lemma clash {U V W B D E F : (ZMod 3)[X]} {a x b y c z h d i e j f k : ZMod 3}
    (hu : U=C a*X^3+C x*X^6) (hv : V=C b*X^3+C y*X^6)
    (hw : W=C c*X^3+C z*X^6) (hb : B=C h*X^5)
    (hd : D=C d*X^2+C i*X^5) (he : E=C e*X^2+C j*X^5)
    (hf : F=C f*X^2+C k*X^5) (hn : B≠0)
    (eq : U^2+V^2+W^2-U*V*W= -B^3)
    (eq' : B*(1+U^2+V^2+W^2)+2*((U+V*W)*D+(V+U*W)*E+(W+U*V)*F)=0) : False := by
  have hn' : h ≠ 0 := fun hz => hn (by simp [hb,hz])
  have m : C (a^2+b^2+c^2)*X^6+C (2*(a*x+b*y+c*z)-a*b*c)*X^9+
      C (x^2+y^2+z^2-a*b*z-a*y*c-x*b*c)*X^12+
      C (h^3-a*y*z-x*b*z-x*y*c)*X^15+C (-(x*y*z))*X^18=0 := by
    rw [hu,hv,hw,hb] at eq
    simp only [_root_.map_add,_root_.map_sub,_root_.map_mul,_root_.map_pow,
      _root_.map_ofNat,_root_.map_neg]
    linear_combination eq
  have m' (l : ℕ) := congrArg (fun p : (ZMod 3)[X] => p.coeff l) m
  have h6 := m' 6
  have h9 := m' 9
  have h12 := m' 12
  have h15 := m' 15
  have h18 := m' 18
  norm_num only [coeff_zero,coeff_add,coeff_C_mul_X_pow] at h6 h9 h12 h15 h18
  simp only [if_true,if_false,zero_add,add_zero] at h6 h9 h12 h15 h18
  obtain ⟨h0,hd₁,hd₂,he₁,he₂,hf₁,hf₂⟩ := dual a x b y c z h hn' h6 h9 h12 h15 h18
  have q : C (h+2*(a*d+b*e+c*f))*X^5+
      C (2*((x+b*c)*d+a*i+(y+a*c)*e+b*j+(z+a*b)*f+c*k))*X^8+
      C (h*(a^2+b^2+c^2)+2*((b*z+y*c)*d+(x+b*c)*i+(a*z+x*c)*e+
        (y+a*c)*j+(a*y+x*b)*f+(z+a*b)*k))*X^11+
      C (2*h*(a*x+b*y+c*z)+2*(y*z*d+(b*z+y*c)*i+x*z*e+(a*z+x*c)*j+
        x*y*f+(a*y+x*b)*k))*X^14+
      C (h*(x^2+y^2+z^2)+2*(y*z*i+x*z*j+x*y*k))*X^17=0 := by
    rw [hu,hv,hw,hb,hd,he,hf] at eq'
    simp only [_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_ofNat]
    linear_combination eq'
  have q' (l : ℕ) := congrArg (fun p : (ZMod 3)[X] => p.coeff l) q
  have h8 := q' 8
  have h11 := q' 11
  have h17 := q' 17
  norm_num only [coeff_zero,coeff_add,coeff_C_mul_X_pow] at h8 h11 h17
  simp only [if_true,if_false,zero_add,add_zero] at h8 h11 h17
  apply h0
  linear_combination h*h8+h11+h17-2*d*hd₁-2*i*hd₂-2*e*he₁-2*j*he₂-2*f*hf₁-2*k*hf₂

end WeightedThree

/-! ## Conclusion for the transformed equation -/

namespace WeightedThree

lemma layer_eval {e m : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]} (he : 0<e)
    (h : Layer e m 0 f F) (hc : ∃ n : ℤ, f.coeff 0=(n:ℚ) ∧ (n:ZMod 3)=0) :
    eval 0 F=0 := by
  rw [← coeff_zero_eq_eval_zero]
  obtain ⟨n,hn,hn'⟩ := hc
  have h0 := h 0
  rw [hn,Nat.cast_zero,mul_zero,sub_zero] at h0
  exact (h0.unique he (modint n e)).trans hn'

set_option maxHeartbeats 800000 in
lemma no_good {a u v w : ℚ[X]} {s p k : ℤ}
    (ht : (s:ZMod 3)=1) (hp : (p:ZMod 3)≠0) (hk : (k:ZMod 9)=0)
    (ha : Good a) (hu : Good u) (hv : Good v) (hw : Good w)
    (hc : ∀ f ∈ ({a,u,v,w} : Set ℚ[X]), ∃ n : ℤ, f.coeff 0=(n:ℚ) ∧ (n:ZMod 3)=0)
    (eq : (C (s:ℚ)+a)^3+3*((C (s:ℚ)+a)*(u^2+v^2+w^2)+2*u*v*w)-(C (s:ℚ))^3 =
      C (k:ℚ)+C (p:ℚ)*X) : False := by
  obtain ⟨r,hr,hd,hm,⟨g,hg,j,hj,hne,hj'⟩,U,V,W,B,hn,hB,hU,hV,hW,heq⟩ :=
    integer_obstruction ht hp hk hc eq
  have hG : Good g := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with h|h|h|h <;> subst g <;> assumption
  have hd' : 0<(r.den:ℤ) := by exact_mod_cast r.den_pos
  have eu := layer_eval hd' hU (hc _ (by simp))
  have ev := layer_eval hd' hV (hc _ (by simp))
  have ew := layer_eval hd' hW (hc _ (by simp))
  rcases range_rates hr hd hj hne hj' hG.1 with h|h|h <;> rw [h] at hB hU hV hW hm
  · norm_num [show ((7:ℚ)/3).num = 7 by decide +kernel,
      show ((7:ℚ)/3).den = 3 by decide +kernel] at hB hU hV hW
    exact hn (seven_finish ha hu hv hw hB hU hV hW eu ev ew heq)
  · norm_num [show ((11:ℚ)/6).num = 11 by decide +kernel,
      show ((11:ℚ)/6).den = 6 by decide +kernel] at hB hU hV hW
    exact hn (eleven ha hB (small_trace ht hk hc eq (by norm_num) hm))
  · norm_num [show ((5:ℚ)/3).num = 5 by decide +kernel,
      show ((5:ℚ)/3).den = 3 by decide +kernel] at hB hU hV hW
    change Layer 3 5 0 u U at hU
    change Layer 3 5 0 v V at hV
    change Layer 3 5 0 w W at hW
    have hb := five_b ha hB (small_trace ht hk hc eq (by norm_num) hm)
    obtain ⟨hU',D,hD,hD'⟩ := peel hu hU eu
    obtain ⟨hV',E,hE,hE'⟩ := peel hv hV ev
    obtain ⟨hW',F,hF,hF'⟩ := peel hw hW ew
    have h1 : AtLeast 3 0 (s:ℚ) 1 := ht ▸ modint s 3
    have hlin := linearized h1 (modint p 3) hB hb hU hV hW hU' hV' hW' hD hE hF eq
    exact clash (five_u hu hU eu) (five_u hv hV ev) (five_u hw hW ew) hb hD' hE' hF' hn heq hlin

end WeightedThree

/-! ## Return to the original integer-valued polynomials -/

namespace WeightedThree

def Whole (f : ℚ[X]) : Prop :=
    f.natDegree ≤ 44 ∧ ∀ n : ℤ, ∃ x : ℤ, f.eval (n:ℚ)=(x:ℚ)

namespace Whole
variable {f g : ℚ[X]}

lemma good (h : Whole f) : Good f := by
  apply bound f h.1
  intro n _
  simpa only [Int.cast_natCast] using h.2 n

lemma plus (h : Whole f) (h' : Whole g) : Whole (f+g) := by
  refine ⟨(natDegree_add_le f g).trans (max_le h.1 h'.1),fun n => ?_⟩
  obtain ⟨x,hx⟩ := h.2 n
  obtain ⟨y,hy⟩ := h'.2 n
  exact ⟨x+y,by rw [eval_add,hx,hy,Int.cast_add]⟩

lemma minus (h : Whole f) (h' : Whole g) : Whole (f-g) := by
  refine ⟨(natDegree_sub_le f g).trans (max_le h.1 h'.1),fun n => ?_⟩
  obtain ⟨x,hx⟩ := h.2 n
  obtain ⟨y,hy⟩ := h'.2 n
  exact ⟨x-y,by rw [eval_sub,hx,hy,Int.cast_sub]⟩

lemma const (t : ℤ) : Whole (C (t:ℚ)) := ⟨by simp,fun _ => ⟨t,by simp⟩⟩

lemma translate (h : Whole f) (t : ℤ) : Whole (f.comp (X+C (t:ℚ))) := by
  refine ⟨?_,fun n => ?_⟩
  · simpa only [natDegree_comp,natDegree_X_add_C,mul_one] using h.1
  · simpa only [eval_comp,eval_add,eval_X,eval_C,Int.cast_add] using h.2 (n+t)
end Whole

end WeightedThree

/-! ## Stability of the coefficient estimates -/

namespace WeightedThree

namespace Good
variable {f g : ℚ[X]}

lemma plus (h : Good f) (hg : Good g) : Good (f+g) := by
  constructor
  · intro j
    simpa only [coeff_add,add_zero] using (h.1 j).add (by decide) (hg.1 j)
  · have he := h.2.add (by decide) hg.2
    rw [add_zero] at he
    simp only [coeff_add]
    convert he using 1
    ring

lemma minus (h : Good f) (hg : Good g) : Good (f-g) := by
  constructor
  · intro j
    simpa only [coeff_add,coeff_neg,neg_zero,add_zero,sub_eq_add_neg] using
      (h.1 j).add (by decide) (hg.1 j).neg
  · have he := h.2.add (by decide) hg.2.neg
    rw [neg_zero,add_zero] at he
    simp only [coeff_sub]
    convert he using 1
    ring

lemma times_integer (h : Good f) (n : ℤ) : Good (f*C (n:ℚ)) := by
  constructor
  · intro j
    simpa only [coeff_mul_C,add_zero,zero_mul] using (h.1 j).mul (modint n 1)
  · have he := h.2.mul (modint n 1)
    rw [zero_mul,add_zero] at he
    simp only [coeff_mul_C]
    convert he using 1
    ring

lemma positive {q : ℚ} {j : ℕ} (h : AtLeast 1 (-(lim j:ℤ)-1) q 0) (k : ℕ) (hk : lim j<k) :
    AtLeast 1 0 ((3:ℚ)^k*q) 0 := by
  obtain ⟨r,hr⟩ := h.raise (by decide)
  have he : AtLeast 1 (k:ℤ) ((3:ℚ)^k) 1 :=
    ⟨k,1,1,by simp,by simp,by simp,by simp⟩
  exact (he.mul hr).weaken (by omega)

lemma times_X (h : Good f) : Good (f*X) := by
  constructor
  · rintro (_|j)
    · rw [coeff_mul_X_zero]
      exact AtLeast.zero (by decide) _
    rw [coeff_mul_X]
    rcases lt_or_ge j 14 with hj|hj
    · obtain ⟨_,hr⟩ := (h.1 j).raise (by decide)
      apply hr.weaken
      interval_cases j <;> decide
    · simpa only [cap _ hj,cap (j+1) (by omega)] using h.1 j
  · rw [coeff_mul_X,coeff_mul_X,coeff_mul_X]
    simpa only [add_zero] using
      (((positive (h.1 3) 9 (by decide)).add (by decide) (positive (h.1 5) 11 (by decide))).add
        (by decide) (positive (h.1 7) 13 (by decide)))

lemma times_pow (h : Good f) (k : ℕ) : Good (f*X^k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ,← mul_assoc];exact ih.times_X

lemma times_poly (h : Good f) (q : ℤ[X]) : Good (f*q.map (Int.castRingHom ℚ)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add,mul_add];exact ha.plus hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,← mul_assoc]
    exact (h.times_integer a).times_pow n
end Good
end WeightedThree

/-! ## The falling factorial of order 45 -/

namespace WeightedThree

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
lemma tail_cert :
    (∀ j : Fin 14, (3:ℤ)^19 ∣ 3^(lim j) * digit j 45) ∧
    (3:ℤ)^20 ∣ (3^9*digit 4 45+3^11*digit 6 45+3^13*digit 8 45) := by
  decide +kernel

lemma tail_good (b : ℤ) (hb : (b:ZMod 3)≠0) :
    Good (C ((3^19*(b:ℚ))⁻¹) * descPochhammer ℚ 45) := by
  let p := C ((3^19*(b:ℚ))⁻¹)*descPochhammer ℚ 45
  have ho := AtLeast.unit_cast hb
  have he (j : ℕ) : (3^19*(b:ℚ))*p.coeff j=(digit j 45:ℚ) := by
    have hd : (descPochhammer ℚ 45).coeff j=((digit j 45):ℚ) := by
      rw [← descPochhammer_map (Int.castRingHom ℚ),coeff_map,stirling]
      rfl
    dsimp only [p]
    rw [coeff_C_mul,hd,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  change Good p
  constructor
  · intro j
    have hD : (3:ℤ)^19 ∣ 3^(lim j)*digit j 45 := by
      rcases lt_or_ge j 14 with h|h
      · exact tail_cert.1 ⟨j,h⟩
      rw [cap j h]
      exact dvd_mul_right _ _
    obtain ⟨c,hc⟩ := hD
    have h1 := congrArg (fun z : ℤ => (z:ℚ)) hc
    push_cast at h1
    rw [← he] at h1
    refine ⟨-(lim j:ℤ),c,b,hb,?_,by omega,if_neg (by omega) |>.symm⟩
    rw [zpow_neg,zpow_natCast]
    field_simp
    linear_combination h1 / 3^19
  · obtain ⟨c,hc⟩ := tail_cert.2
    have h1 := congrArg (fun z : ℤ => (z:ℚ)) hc
    push_cast at h1
    rw [← he,← he,← he] at h1
    refine ⟨1,c,b,hb,?_,by omega,if_neg (by omega) |>.symm⟩
    rw [zpow_one]
    field_simp
    linear_combination h1 / 3^20

end WeightedThree

/-! ## Passage to arbitrary degree -/

namespace WeightedThree

/-- Clearing the factors of 3 in the coefficients uses at most 3^19.
The cofactor may depend on the polynomial and be arbitrarily large. -/
def Depth (p : ℚ[X]) : Prop := ∃ b : ℤ, (b:ZMod 3)≠0 ∧
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = C (3^19*(b:ℚ))*p

lemma Depth.translated {p : ℚ[X]} (h : Depth p) (t : ℤ) :
    Depth (p.comp (X+C (t:ℚ))) := by
  obtain ⟨b,hb,q,hq⟩ := h
  refine ⟨b,hb,q.comp (X+C t),?_⟩
  rw [map_comp,hq,Polynomial.map_add,map_X,map_C,mul_comp,C_comp]
  rfl

lemma Depth.good {p : ℚ[X]} (h : Depth p)
    (hv : ∀ i : ℕ, i ≤ 44 → ∃ x : ℤ, p.eval (i:ℚ)=(x:ℚ)) : Good p := by
  obtain ⟨b,hb,q,hq⟩ := h
  let m := descPochhammer ℤ 45
  let c := (3^19*(b:ℚ))⁻¹
  let R := C c*(q %ₘ m).map (Int.castRingHom ℚ)
  let S := C c*descPochhammer ℚ 45
  let T := (q /ₘ m).map (Int.castRingHom ℚ)
  have eq : R+S*T=p := by
    have ho := AtLeast.unit_cast hb
    dsimp only [R,S,T,c,m]
    rw [← descPochhammer_map (Int.castRingHom ℚ),mul_assoc,← mul_add,
      ← Polynomial.map_mul,← Polynomial.map_add,modByMonic_add_div,hq,← mul_assoc,
      ← _root_.map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]
  have hd : R.natDegree ≤ 44 := by
    have dm : m.natDegree=45 := descPochhammer_natDegree ℤ 45
    have h1 : m ≠ 1 := by intro hm;rw [hm,natDegree_one] at dm;contradiction
    have hr := natDegree_modByMonic_lt q (monic_descPochhammer ℤ 45) h1
    change (q %ₘ m).natDegree < m.natDegree at hr
    rw [dm] at hr
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by omega))
  have hR : Good R := by
    apply bound R hd
    intro i hi
    have hz : (descPochhammer ℚ 45).eval (i:ℚ) = 0 := by
      have ht := bin_eval 45 i
      rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,bin,eval_mul,eval_C] at ht
      exact (mul_eq_zero.mp ht).resolve_left (by positivity)
    have hi' := hv i hi
    rw [← eq,eval_add,show (S*T).eval (i:ℚ)=0 by simp [S,hz],add_zero] at hi'
    exact hi'
  rw [← eq]
  exact hR.plus ((tail_good b hb).times_poly _)
end WeightedThree

/-! ## The mixed bound -/

namespace WeightedThree

lemma use_good {a b c d : ℚ[X]} {a₀ b₀ c₀ d₀ P Q : ℤ}
    (ha : a.coeff 0=(a₀:ℚ)) (hb : b.coeff 0=(b₀:ℚ))
    (hc : c.coeff 0=(c₀:ℚ)) (hd : d.coeff 0=(d₀:ℚ))
    (ha₀ : (a₀:ZMod 3)=1) (hb₀ : (b₀:ZMod 3)=1)
    (hc₀ : (c₀:ZMod 3)=1) (hd₀ : (d₀:ZMod 3)=1)
    (hp : ¬ (3:ℤ) ∣ P) (hq : (Q:ZMod 9)=4)
    (wa : Good a) (wb : Good b) (wc : Good c) (wd : Good d)
    (eq : a^3+b^3+c^3+d^3=C (P:ℚ)*X+C (Q:ℚ)) :
False := by
  let s := a₀+b₀+c₀+d₀
  have ht : (s:ZMod 3)=1 := by
    dsimp [s]; push_cast; rw [ha₀,hb₀,hc₀,hd₀]; decide
  have hx : ((16*P:ℤ):ZMod 3)≠0 := by
    push_cast
    exact mul_ne_zero (by decide) (fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  have hk : ((16*Q-s^3:ℤ):ZMod 9)=0 := by
    push_cast
    rw [hq,first_cubes s ht]; decide
  let g := a+b+c+d-C ((a₀+b₀+c₀+d₀:ℤ):ℚ)
  let u := a+b-c-d
  let v := a-b+c-d
  let w := a-b-c+d
  have wg : Good g := (((wa.plus wb).plus wc).plus wd).minus (Whole.const _).good
  have wu : Good u := ((wa.plus wb).minus wc).minus wd
  have wv : Good v := ((wa.minus wb).plus wc).minus wd
  have ww : Good w := ((wa.minus wb).minus wc).plus wd
  apply no_good ht hx hk wg wu wv ww
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with h|h|h|h <;> subst f
    · refine ⟨0,?_,by simp⟩
      simp [g,ha,hb,hc,hd]
    · refine ⟨a₀+b₀-c₀-d₀,?_,?_⟩
      · simp [u,ha,hb,hc,hd]
      · push_cast;rw [ha₀,hb₀,hc₀,hd₀];decide
    · refine ⟨a₀-b₀+c₀-d₀,?_,?_⟩
      · simp [v,ha,hb,hc,hd]
      · push_cast;rw [ha₀,hb₀,hc₀,hd₀];decide
    · refine ⟨a₀-b₀-c₀+d₀,?_,?_⟩
      · simp [w,ha,hb,hc,hd]
      · push_cast;rw [ha₀,hb₀,hc₀,hd₀];decide
  · dsimp [s,g,u,v,w]
    push_cast
    simp only [_root_.map_add,_root_.map_sub,_root_.map_pow,_root_.map_mul,C_ofNat]
    linear_combination 16*eq

/-- Each summand may independently have bounded degree or bounded 3-adic denominator. -/
theorem broad (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ x : ℤ, ∃ w : ℤ, (α i).eval (x:ℚ)=(w:ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (hd : ∀ i, (α i).natDegree ≤ 44 ∨ Depth (α i)) : (3:ℤ) ∣ P := by
  by_contra hp
  obtain ⟨t,ht,x,hx,hx'⟩ := initial α hv hs hp
  let f := fun i => (α i).comp (X+C (t:ℚ))
  have hf (i : Fin 4) : (f i).coeff 0=(x i:ℚ) := by
    simp [f,coeff_zero_eq_eval_zero,eval_comp,hx]
  have eq : f 0^3+f 1^3+f 2^3+f 3^3 = C (P:ℚ)*X+C ((P*t+Q:ℤ):ℚ) := by
    rw [Fin.sum_univ_four] at hs
    have h := congrArg (fun p : ℚ[X] => p.comp (X+C (t:ℚ))) hs
    simp only [add_comp,pow_comp,mul_comp,C_comp,X_comp] at h
    dsimp [f]
    push_cast
    rw [_root_.map_add,_root_.map_mul]
    linear_combination h
  have hq : ((P*t+Q:ℤ):ZMod 9)=4 := by push_cast;exact ht
  have hw (i : Fin 4) : Good (f i) := by
    rcases hd i with hi|hi
    · exact (Whole.translate ⟨hi,hv i⟩ t).good
    · apply (hi.translated t).good
      intro n _
      simpa only [eval_comp,eval_add,eval_X,eval_C,Int.cast_add,Int.cast_natCast] using
        hv i ((n:ℤ)+t)
  exact use_good (hf 0) (hf 1) (hf 2) (hf 3) (hx' 0) (hx' 1) (hx' 2) (hx' 3) hp hq
    (hw 0) (hw 1) (hw 2) (hw 3) eq

end WeightedThree

/-! ## A denominator condition on individual coefficients -/

namespace WeightedThree

lemma depth_of_den {p : ℚ[X]}
    (h : ∀ j, ¬ 3 ∣ ((3:ℚ)^19*p.coeff j).den) : Depth p := by
  let q : ℕ → ℚ := fun j => (3:ℚ)^19*p.coeff j
  let b := ∏ j ∈ p.support, (q j).den
  refine ⟨b,?_,?_⟩
  · rw [Int.cast_natCast]
    dsimp only [b]
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ hz => h j ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro j
  rw [coeff_C_mul]
  by_cases hj : j ∈ p.support
  · obtain ⟨k,hk⟩ : (q j).den ∣ b := Finset.dvd_prod_of_mem _ hj
    refine ⟨(k:ℤ)*(q j).num,?_⟩
    change (((k:ℤ)*(q j).num:ℤ):ℚ)=_
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,hk,Nat.cast_mul,
      ← Rat.den_mul_eq_num]
    change (k:ℚ)*((q j).den*(3^19*p.coeff j))=_
    ring
  · exact ⟨0,by simp [notMem_support_iff.mp hj]⟩

/-- Four integer-valued cubes with affine sum. The restriction may be checked
separately for each summand, with no degree bound on the denominator branch. -/
theorem four_cubes (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ x : ℤ, ∃ w : ℤ, (α i).eval (x:ℚ)=(w:ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (hd : ∀ i, (α i).natDegree ≤ 44 ∨ ∀ j, ¬ 3 ∣ ((3:ℚ)^19*(α i).coeff j).den) :
    (3:ℤ) ∣ P :=
  broad α P Q hv hs fun i => (hd i).imp_right depth_of_den

end WeightedThree

namespace WeightedThree

theorem degree44 (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ x : ℤ, ∃ w : ℤ, (α i).eval (x:ℚ)=(w:ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (hd : ∀ i, (α i).natDegree ≤ 44) : (3:ℤ) ∣ P :=
  four_cubes α P Q hv hs fun i => Or.inl (hd i)

end WeightedThree

theorem OMA.solution : OMA.R_mo_446494_R2_H2_R1.H1 := by
  intro α P Q hv _ hd _ hs
  exact WeightedThree.degree44 α P Q hv hs fun i => (hd i).trans (by decide)
