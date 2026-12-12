import OMAStatements.S_arxiv_2610_32789
import Mathlib

/-!
# Five symbols at distance four

Reduction arxiv-2610.32789.R2, credit @wtho704.

We prove q^n ≤ 62500 n² T(q,n,4) for q ≤ 5 and n ≥ 1. The upper
bound is already proved in R1.H1. See the source paper arXiv:2610.32789,
Conjecture 1.7, for the target and the ternary result. The norm-one circle
also occurs in the quaternary construction discussed in LTS note 792732.
Here a checksum fiber may have edges. We separate triangles in two steps.

Take Q = 5^m with m odd. Use distinct labels u_i in the subgroup of order
(Q+1)/2 in the field of order Q². Fix the sum of entries and the sum of
entries weighted by the labels. The Q-power map gives a further relation
with reciprocal weights for free. In a weight-four difference, the four
nonzero entries must be distinct. Indeed, two equal pairs would violate
uniqueness of a chord, and three equal entries force a quotient of two
normalized squared chords to be 2, a nonsquare in the field of order Q.

Two prescribed nonzero entries determine a weight-four difference.
Its support admits a pairing with equal products of labels. A noncollinear
triangle would give a five-set on which every four-set admits such a
pairing. This forces closure under taking multiplicative midpoints. The
product over the five midpoints at any vertex then shows that all labels
have equal fifth powers, an impossibility.

To handle collinear triangles we choose a quadratic form nonvanishing on
all weight-four differences. Each coordinate pair can impose at most four
forbidden values on its coefficient, one for each possible nonzero ratio.
A greedy construction therefore suffices. Its value costs five colors.

We also give the elementary distance-two bound for all alphabets.
The remaining lower bounds are H2 (distance four, q ≥ 6) and H3
(all distances 2h with h ≥ 3).
-/

namespace OMA.R_arxiv_2610_32789_R2
open Finset OMA.S_arxiv_2610_32789 Asymptotics Filter

/-! ## Normalized chords -/

section
variable {E : Type} [Field E] {m : ℕ}

lemma five_zero [CharP E 5] : (5 : E) = 0 := by
  exact_mod_cast CharP.cast_eq_zero E 5

lemma two_power [CharP E 5] (k : ℕ) : (2 : E) ^ ((5 ^ (2*k+1) - 1) / 2) = -1 := by
  have p : ∃ d : ℕ, 5 ^ (2*k+1) = 8*d + 5 := by
    induction k with
    | zero => exact ⟨0, by decide⟩
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨25*d + 15, by rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add, hd]; ring⟩
  obtain ⟨d, hd⟩ := p
  have ht : (2:E)^2 = -1 := by linear_combination five_zero (E := E)
  have hf : (2:E)^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, ht]; ring
  rw [hd, show (8*d+5-1)/2 = 4*d+2 by omega, pow_add, pow_mul, hf, one_pow, one_mul, ht]

lemma circle_inv {u : E} (hq : 5 ^ m = 2 * ((5^m - 1)/2) + 1)
    (hu : u ^ ((5^m - 1)/2+1) = 1) : u ^ (5^m) = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show 5^m + 1 = ((5^m-1)/2+1)*2 by omega, pow_mul, hu, one_pow]

lemma chord_sign [CharP E 5] {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hq : 5 ^ m = 2 * ((5^m - 1)/2) + 1)
    (ua : a ^ ((5^m-1)/2+1) = 1) (ub : b ^ ((5^m-1)/2+1) = 1) :
    ((a-b)^2/(a*b)) ^ ((5^m-1)/2) = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : (a-b)^(5^m) = a⁻¹ - b⁻¹ := by
    rw [← iterateFrobenius_def, map_sub, iterateFrobenius_def, iterateFrobenius_def,
      circle_inv hq ua, circle_inv hq ub]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
  rw [div_pow, ← pow_mul, div_mul_eq_mul_div,
    ← pow_succ, show 2*((5^m-1)/2)+1 = 5^m by omega, h]
  have hp : (a*b)^((5^m-1)/2) * (a*b) = 1 := by
    rw [← pow_succ, mul_pow, ua, ub, one_mul]
  rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero ha hb))]
  rw [show a⁻¹ - b⁻¹ = -(a-b)/(a*b) by field_simp; ring, div_eq_iff (mul_ne_zero ha hb)]
  linear_combination (a-b) * hp

lemma triple_excluded [CharP E 5] {a b c d : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a ≠ b) (hcd : c ≠ d)
    (hq : 5 ^ m = 2 * ((5^m - 1)/2) + 1) (ht : (2:E)^((5^m-1)/2) = -1)
    (ua : a ^ ((5^m-1)/2+1) = 1) (ub : b ^ ((5^m-1)/2+1) = 1)
    (uc : c ^ ((5^m-1)/2+1) = 1) (ud : d ^ ((5^m-1)/2+1) = 1)
    (h : a + b = -(c + 2*d)) (h' : a⁻¹ + b⁻¹ = -(c⁻¹ + 2*d⁻¹)) : False := by
  have e : (a-b)^2/(a*b) = 2 * ((c-d)^2/(c*d)) := by
    calc
      _ = (a+b)*(a⁻¹+b⁻¹)-4 := by field_simp; ring
      _ = _ := by
        rw [h,h']
        field_simp
        linear_combination c*d * five_zero (E := E)
  have t := congrArg (fun x : E => x^((5^m-1)/2)) e
  rw [chord_sign ha hb hab hq ua ub, mul_pow, ht, chord_sign hc hd hcd hq uc ud] at t
  have ho : (1:E) = 0 := by linear_combination 2*t + five_zero (E := E)
  exact one_ne_zero ho

lemma double_excluded {a b c d : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a+b ≠ 0) (hac : a ≠ c) (had : a ≠ d)
    (h : a+b = c+d) (h' : a⁻¹+b⁻¹ = c⁻¹+d⁻¹) : False := by
  have hprod : a*b = c*d := by
    apply mul_left_cancel₀ hab
    field_simp at h'
    linear_combination a*b*h - h'
  have e : (a-c)*(a-d) = 0 := by linear_combination a*h - hprod
  exact mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr had) e

end

/-! ## Uniqueness for fixed coefficients -/

section
variable {E : Type} [Field E]

lemma inv_difference {a b c d α β : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a ≠ b) (hα : α ≠ 0)
    (h : α * (a-b) + β * (c-d) = 0)
    (h' : α * (a⁻¹-b⁻¹) + β * (c⁻¹-d⁻¹) = 0) : a*b = c*d := by
  apply mul_left_cancel₀ (mul_ne_zero hα (sub_ne_zero.mpr hab))
  field_simp at h'
  linear_combination a*b*h + h'

lemma two_eq {a b c d e f α β γ δ : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hef : e ≠ f) (hac : a ≠ c) (hae : a ≠ e) (hcf : c+f ≠ 0) (hsq : a^2 ≠ b^2)
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (kind : (β = -α ∧ δ = -γ) ∨ (γ = -α ∧ δ = -β))
    (h₁ : α*a + β*b + γ*c + δ*d = 0) (h₂ : α*a⁻¹ + β*b⁻¹ + γ*c⁻¹ + δ*d⁻¹ = 0)
    (h₃ : α*a + β*b + γ*e + δ*f = 0) (h₄ : α*a⁻¹ + β*b⁻¹ + γ*e⁻¹ + δ*f⁻¹ = 0) :
    c = e ∧ d = f := by
  have h : γ*(c-e)+δ*(d-f) = 0 := by linear_combination h₁ - h₃
  have h' : γ*(c⁻¹-e⁻¹)+δ*(d⁻¹-f⁻¹) = 0 := by linear_combination h₂ - h₄
  suffices ce : c = e by
    rw [ce, sub_self, mul_zero, zero_add] at h
    exact ⟨ce, sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hδ)⟩
  by_contra hce
  have prod := inv_difference hc he hd hf hce hγ h h'
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have rel : c-e-(d-f) = 0 := by
      apply mul_left_cancel₀ hγ
      linear_combination h
    exact mul_ne_zero hcf (sub_ne_zero.mpr hef) (by linear_combination prod - f * rel)
  · have p := inv_difference ha hc hb hd hac hα (β := β)
      (by linear_combination h₁) (by linear_combination h₂)
    have q := inv_difference ha he hb hf hae hα (β := β)
      (by linear_combination h₃) (by linear_combination h₄)
    apply hsq
    apply mul_right_cancel₀ (mul_ne_zero hc he)
    linear_combination a*e*p + b*d*q - b^2*prod

lemma same_coeff : ∀ x y z : ZMod 5, x ≠ 0 → y ≠ 0 → z ≠ 0 → x+x+y+z = 0 →
    (y = -x ∧ z = -x) ∨ (y = x ∧ z = x+x) ∨ (y = x+x ∧ z = x) := by
  decide

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma match_coeff : ∀ x y z w : ZMod 5, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 →
    x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    (y = -x ∧ w = -z) ∨ (z = -x ∧ w = -y) ∨ (w = -x ∧ z = -y) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma complete_coeff : ∀ x z p : ZMod 5,
    x ≠ 0 → z ≠ 0 → p ≠ 0 → z ≠ x → z ≠ -x → p ≠ x → p ≠ -x →
    z = p ∨ z = -p := by
  decide +kernel

end

/-! ## The four entries are distinct -/

section
variable {E : Type} [Field E] {I : Type} [DecidableEq I]

lemma other_two {s : Finset I} (hs : #s = 4) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) :
    ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ s = {i,j,k,l} := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨ij.symm,hj⟩
  obtain ⟨k,l,kl,he⟩ := card_eq_two.mp (show #((s.erase i).erase j) = 2 by
    rw [card_erase_of_mem hj', card_erase_of_mem hi, hs])
  have h (a : I) (ha : a ∈ ({k,l} : Finset I)) : i ≠ a ∧ j ≠ a := by
    rw [← he] at ha
    exact ⟨(mem_erase.mp (mem_erase.mp ha).2).1.symm, (mem_erase.mp ha).1.symm⟩
  obtain ⟨ik,jk⟩ := h k (by simp)
  obtain ⟨il,jl⟩ := h l (by simp)
  exact ⟨k,l,ik,il,jk,jl,kl,by rw [← he,insert_erase hj',insert_erase hi]⟩

lemma sum_four {A : Type} [AddCommMonoid A] (f : I → A) {s : Finset I} {i j k l : I}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (he : s = {i,j,k,l}) : ∑ x ∈ s, f x = f i + f j + f k + f l := by
  simp [he,ij,ik,il,jk,jl,kl,add_assoc]

lemma no_repeat [CharP E 5] [Fact (Nat.Prime 5)] (φ : ZMod 5 →+* E)
    {a b c d : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (hp : a+b ≠ 0)
    {m : ℕ} (hq : 5^m = 2*((5^m-1)/2)+1) (ht : (2:E)^((5^m-1)/2) = -1)
    (ua : a ^ ((5^m-1)/2+1) = 1) (ub : b ^ ((5^m-1)/2+1) = 1)
    (uc : c ^ ((5^m-1)/2+1) = 1) (ud : d ^ ((5^m-1)/2+1) = 1)
    {x y z : ZMod 5} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hs : x+x+y+z=0)
    (h₁ : φ x*a + φ x*b + φ y*c + φ z*d = 0)
    (h₂ : φ x*a⁻¹ + φ x*b⁻¹ + φ y*c⁻¹ + φ z*d⁻¹ = 0) : False := by
  have nx : φ x ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hx
  rcases same_coeff x y z hx hy hz hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [map_neg] at h₁ h₂
    apply double_excluded ha hb hc hd hp hac had
    · apply mul_left_cancel₀ nx
      linear_combination h₁
    · apply mul_left_cancel₀ nx
      linear_combination h₂
  · rw [map_add] at h₁ h₂
    apply triple_excluded ha hb hc hd hab hcd hq ht ua ub uc ud
    · apply mul_left_cancel₀ nx
      linear_combination h₁
    · apply mul_left_cancel₀ nx
      linear_combination h₂
  · rw [map_add] at h₁ h₂
    apply triple_excluded ha hb hd hc hab hcd.symm hq ht ua ub ud uc
    · apply mul_left_cancel₀ nx
      linear_combination h₁
    · apply mul_left_cancel₀ nx
      linear_combination h₂

lemma distinct_four [CharP E 5] [Fact (Nat.Prime 5)] (φ : ZMod 5 →+* E) (u : I → E)
    (nu : ∀ i, u i ≠ 0) (inj : Function.Injective u) (plus : ∀ i j, u i + u j ≠ 0)
    {m : ℕ} (hq : 5^m = 2*((5^m-1)/2)+1) (ht : (2:E)^((5^m-1)/2) = -1)
    (hu : ∀ i, u i ^ ((5^m-1)/2+1) = 1)
    {s : Finset I} (v : I → ZMod 5) (hs : #s = 4) (hv : ∀ i ∈ s, v i ≠ 0)
    (h₀ : ∑ i ∈ s, v i = 0) (h₁ : ∑ i ∈ s, φ (v i)*u i = 0)
    (h₂ : ∑ i ∈ s, φ (v i)*(u i)⁻¹ = 0) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ v j := by
  intro i hi j hj ij eq
  obtain ⟨k,l,ik,il,jk,jl,kl,he⟩ := other_two hs hi hj ij
  rw [sum_four _ ij ik il jk jl kl he, ← eq] at h₀ h₁ h₂
  exact no_repeat φ (nu i) (nu j) (nu k) (nu l) (inj.ne ij) (inj.ne ik) (inj.ne il)
    (inj.ne kl) (plus i j) hq ht (hu i) (hu j) (hu k) (hu l) (hv i hi)
    (hv k (by simp [he])) (hv l (by simp [he])) h₀ h₁ h₂

end

/-! ## Two prescribed entries determine the difference -/

section
variable {E : Type} [Field E] {I : Type} [DecidableEq I]

lemma frame {s : Finset I} (v : I → ZMod 5) (hs : #s = 4)
    (nz : ∀ i ∈ s, v i ≠ 0) (dist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ v j)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) :
    ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ s = {i,j,k,l} ∧
    ((v j = -v i ∧ v l = -v k) ∨ (v k = -v i ∧ v l = -v j)) := by
  obtain ⟨k,l,ik,il,jk,jl,kl,he⟩ := other_two hs hi hj ij
  have hk : k ∈ s := by simp [he]
  have hl : l ∈ s := by simp [he]
  rcases match_coeff _ _ _ _ (nz i hi) (nz j hj) (nz k hk) (nz l hl) (dist i hi j hj ij)
    (dist i hi k hk ik) (dist i hi l hl il) (dist j hj k hk jk) (dist j hj l hl jl)
    (dist k hk l hl kl) with h|h|h
  · exact ⟨k,l,ik,il,jk,jl,kl,he,.inl h⟩
  · exact ⟨k,l,ik,il,jk,jl,kl,he,.inr h⟩
  · exact ⟨l,k,il,ik,jl,jk,kl.symm,by rw [he,pair_comm k l],.inr h⟩

lemma align {s : Finset I} (v : I → ZMod 5) (hs : #s = 4)
    (nz : ∀ i ∈ s, v i ≠ 0) (dist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ v j)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j)
    {z w : ZMod 5} (hz : z ≠ 0) (hzx : z ≠ v i) (hzy : z ≠ v j)
    (kind : (v j = -v i ∧ w = -z) ∨ (z = -v i ∧ w = -v j)) :
    ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ s = {i,j,k,l} ∧ v k = z ∧ v l = w := by
  obtain ⟨k,l,ik,il,jk,jl,kl,he,t⟩ := frame v hs nz dist hi hj ij
  have hk : k ∈ s := by simp [he]
  by_cases h : v j = -v i
  · have w' := kind.resolve_right fun e => hzy (e.1.trans h.symm)
    have t' := t.resolve_right fun e => dist k hk j hj jk.symm (e.1.trans h.symm)
    rcases complete_coeff _ _ _ (nz i hi) (nz k hk) hz (dist k hk i hi ik.symm)
      (h ▸ dist k hk j hj jk.symm) hzx (h ▸ hzy) with e|e
    · exact ⟨k,l,ik,il,jk,jl,kl,he,e,by rw [t'.2,w'.2,e]⟩
    · exact ⟨l,k,il,ik,jl,jk,kl.symm,by rw [he,pair_comm k l],by rw [t'.2,e,neg_neg],
        by rw [w'.2,e]⟩
  · have p := kind.resolve_left fun e => h e.1
    have q := t.resolve_left fun e => h e.1
    exact ⟨k,l,ik,il,jk,jl,kl,he,q.1.trans p.1.symm,q.2.trans p.2.symm⟩

set_option maxHeartbeats 800000 in
lemma rigid [Fact (Nat.Prime 5)] (φ : ZMod 5 →+* E) (u : I → E)
    (nu : ∀ i, u i ≠ 0) (inj : Function.Injective u) (plus : ∀ i j, u i + u j ≠ 0)
    (sq : Function.Injective fun i => u i ^ 2)
    {s t : Finset I} (v w : I → ZMod 5) (hs : #s = 4) (ht : #t = 4)
    (sv : ∀ i, i ∈ s ↔ v i ≠ 0) (tw : ∀ i, i ∈ t ↔ w i ≠ 0)
    (dv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ v j)
    (dw : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → w i ≠ w j)
    (v₁ : ∑ i ∈ s, φ (v i)*u i = 0) (v₂ : ∑ i ∈ s, φ (v i)*(u i)⁻¹ = 0)
    (w₁ : ∑ i ∈ t, φ (w i)*u i = 0) (w₂ : ∑ i ∈ t, φ (w i)*(u i)⁻¹ = 0)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j)
    (ei : w i = v i) (ej : w j = v j) : v = w := by
  obtain ⟨k,l,ik,il,jk,jl,kl,he,p⟩ := frame v hs (fun a => (sv a).mp) dv hi hj ij
  have hk : k ∈ s := by simp [he]
  have hl : l ∈ s := by simp [he]
  have hi' : i ∈ t := (tw i).mpr (ei ▸ (sv i).mp hi)
  have hj' : j ∈ t := (tw j).mpr (ej ▸ (sv j).mp hj)
  obtain ⟨c,d,ic,id',jc,jd,cd,he',ec,ed⟩ := align w ht (fun a => (tw a).mp) dw hi' hj' ij
    ((sv k).mp hk) (by rw [ei]; exact dv k hk i hi ik.symm)
    (by rw [ej]; exact dv k hk j hj jk.symm) (w := v l)
    (by rw [ei,ej]; exact p)
  rw [sum_four _ ij ik il jk jl kl he] at v₁ v₂
  rw [sum_four _ ij ic id' jc jd cd he',ei,ej,ec,ed] at w₁ w₂
  have nn (a : I) (ha : a ∈ s) : φ (v a) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr ((sv a).mp ha)
  have h := two_eq (nu i) (nu j) (nu k) (nu l) (nu c) (nu d) (inj.ne cd) (inj.ne ik)
    (inj.ne ic) (plus k d) (sq.ne ij) (nn i hi) (nn k hk) (nn l hl)
    (β := φ (v j)) (by simpa only [← map_neg, φ.injective.eq_iff] using p) v₁ v₂ w₁ w₂
  obtain rfl := inj h.1
  obtain rfl := inj h.2
  funext a
  by_cases ha : a ∈ s
  · simp only [he,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> symm <;> assumption
  · have ha' : a ∉ t := by rwa [he',← he]
    exact (not_ne_iff.mp (mt (sv a).mpr ha)).trans (not_ne_iff.mp (mt (tw a).mpr ha')).symm

end

/-! ## A five-set obstruction -/

section
variable {E : Type} [Field E] {I : Type} [DecidableEq I]

lemma balanced [Fact (Nat.Prime 5)] (φ : ZMod 5 →+* E) (u : I → E)
    (nu : ∀ i, u i ≠ 0) (inj : Function.Injective u)
    {s : Finset I} (v : I → ZMod 5)
    (nz : ∀ i ∈ s, v i ≠ 0) (dist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ v j)
    (v₁ : ∑ i ∈ s, φ (v i)*u i = 0) (v₂ : ∑ i ∈ s, φ (v i)*(u i)⁻¹ = 0)
    {i j k l : I} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (he : s = {i,j,k,l}) :
    u i*u j = u k*u l ∨ u i*u k = u j*u l ∨ u i*u l = u j*u k := by
  have hi : i ∈ s := by simp [he]
  have hj : j ∈ s := by simp [he]
  have hk : k ∈ s := by simp [he]
  have hl : l ∈ s := by simp [he]
  have nn (a : I) (ha : a ∈ s) : φ (v a) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (nz a ha)
  rw [sum_four _ ij ik il jk jl kl he] at v₁ v₂
  rcases match_coeff _ _ _ _ (nz i hi) (nz j hj) (nz k hk) (nz l hl) (dist i hi j hj ij)
    (dist i hi k hk ik) (dist i hi l hl il) (dist j hj k hk jk) (dist j hj l hl jl)
    (dist k hk l hl kl) with h|h|h
  · rw [h.1,h.2,map_neg,map_neg] at v₁ v₂
    exact .inl (inv_difference (nu i) (nu j) (nu k) (nu l) (inj.ne ij) (nn i hi)
      (β := φ (v k)) (by linear_combination v₁) (by linear_combination v₂))
  · rw [h.1,h.2,map_neg,map_neg] at v₁ v₂
    exact .inr (.inl (inv_difference (nu i) (nu k) (nu j) (nu l) (inj.ne ik) (nn i hi)
      (β := φ (v j)) (by linear_combination v₁) (by linear_combination v₂)))
  · rw [h.1,h.2,map_neg,map_neg] at v₁ v₂
    exact .inr (.inr (inv_difference (nu i) (nu l) (nu j) (nu k) (inj.ne il) (nn i hi)
      (β := φ (v j)) (by linear_combination v₁) (by linear_combination v₂)))

lemma middle {a b c i j : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ij : i ≠ j)
    (h : i*a=b*c ∨ i*b=a*c ∨ i*c=a*b) (g : j*a=b*c ∨ j*b=a*c ∨ j*c=a*b) :
    i*j=a^2 ∨ i*j=b^2 ∨ i*j=c^2 := by
  have aux {x y z : E} (hx : x ≠ 0) (hy : y ≠ 0) (p : i*x=y*z) (q : j*y=x*z) :
      i*j=z^2 := by
    apply mul_right_cancel₀ (mul_ne_zero hx hy)
    linear_combination j*y*p + y*z*q
  rcases h with h|h|h <;> rcases g with g|g|g
  · exact (ij (mul_right_cancel₀ ha (h.trans g.symm))).elim
  · exact .inr (.inr (aux ha hb h g))
  · exact .inr (.inl (aux ha hc (by rw [h,mul_comm b c]) (by rw [g])))
  · exact .inr (.inr (aux hb ha h g))
  · exact (ij (mul_right_cancel₀ hb (h.trans g.symm))).elim
  · exact .inl (aux hb hc (by rw [h,mul_comm a c]) (by rw [g,mul_comm a b]))
  · exact .inr (.inl (aux hc ha h (by rw [g,mul_comm b c])))
  · exact .inl (aux hc hb (by rw [h,mul_comm a b]) (by rw [g,mul_comm a c]))
  · exact (ij (mul_right_cancel₀ hc (h.trans g.symm))).elim

lemma no_five [CharP E 5] [Fact (Nat.Prime 5)] (u : I → E) (nu : ∀ i, u i ≠ 0)
    (inj : Function.Injective u) (sq : Function.Injective fun i => u i ^ 2)
    {s : Finset I} (hs : #s = 5)
    (h : ∀ x ∈ s, ∀ i j k l : I, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      s.erase x = {i,j,k,l} → u i*u j = u k*u l ∨ u i*u k = u j*u l ∨ u i*u l = u j*u k) :
    False := by
  classical
  have mid (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) : ∃ k ∈ s, u i*u j = u k^2 := by
    by_cases ij : i = j
    · exact ⟨i,hi,by rw [ij,pow_two]⟩
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm ij,hj⟩
    obtain ⟨a,b,c,ab,ac,bc,he⟩ := card_eq_three.mp (show #((s.erase i).erase j) = 3 by
      rw [card_erase_of_mem hj',card_erase_of_mem hi,hs])
    have rest (d : I) (hd : d ∈ ({a,b,c} : Finset I)) : i ≠ d ∧ j ≠ d ∧ d ∈ s := by
      rw [← he] at hd
      obtain ⟨dj,hd⟩ := mem_erase.mp hd
      obtain ⟨di,hd⟩ := mem_erase.mp hd
      exact ⟨di.symm,dj.symm,hd⟩
    obtain ⟨ia,ja,ha⟩ := rest a (by simp)
    obtain ⟨ib,jb,hb⟩ := rest b (by simp)
    obtain ⟨ic,jc,hc⟩ := rest c (by simp)
    have one := h j hj i a b c ia ib ic ab ac bc (by
      rw [← he,erase_right_comm,insert_erase (mem_erase.mpr ⟨ij,hi⟩)])
    have two := h i hi j a b c ja jb jc ab ac bc (by rw [← he,insert_erase hj'])
    rcases middle (nu a) (nu b) (nu c) (inj.ne ij) one two with p|p|p
    · exact ⟨a,ha,p⟩
    · exact ⟨b,hb,p⟩
    · exact ⟨c,hc,p⟩
  have all (i : I) (hi : i ∈ s) : u i ^ 5 = ∏ j ∈ s, u j := by
    have mono : Function.Injective (fun j => u i*u j) := fun a b e =>
      inj (mul_left_cancel₀ (nu i) e)
    have equal : s.image (fun j => u i*u j) = s.image (fun j => u j^2) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        obtain ⟨k,hk,hk'⟩ := mid i hi j hj
        exact mem_image.mpr ⟨k,hk,hk'.symm⟩
      · rw [card_image_of_injective _ mono,card_image_of_injective _ sq]
    have p := congrArg (fun t : Finset E => ∏ z ∈ t, z) equal
    simp only [prod_image mono.injOn, prod_image sq.injOn] at p
    simp only [prod_mul_distrib, prod_const,
      hs,pow_two] at p
    apply mul_right_cancel₀ (show ∏ j ∈ s, u j ≠ 0 from prod_ne_zero_iff.mpr (fun j _ => nu j))
    exact p
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < #s by omega)
  apply ij
  apply inj
  apply (frobenius E 5).injective
  exact (all i hi).trans (all j hj).symm

end

/-! ## Every triangle is collinear -/

section
variable {I : Type}
variable [Fact (Nat.Prime 5)]

lemma proportional (V : Submodule (ZMod 5) (I → ZMod 5))
    (D : (I → ZMod 5) → Finset I) (hd : ∀ v i, i ∈ D v ↔ v i ≠ 0)
    (uniquePair : ∀ v ∈ V, #(D v) = 4 → ∀ w ∈ V, #(D w) = 4 →
      ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → w i = v i → w j = v j → v = w)
    {v w : I → ZMod 5} (hv : v ∈ V) (cv : #(D v) = 4)
    (hw : w ∈ V) (cw : #(D w) = 4) {x : ZMod 5} (hx : x ≠ 0)
    {i j : I} (ij : i ≠ j) (vi : v i ≠ 0) (vj : v j ≠ 0)
    (hi : w i = x*v i) (hj : w j = x*v j) : w = x • v := by
  have he : D (x • v) = D v := by ext a; simp [hd,hx]
  exact (uniquePair _ (V.smul_mem x hv) (he.symm ▸ cv) w hw cw i j ij
    (mul_ne_zero hx vi) (mul_ne_zero hx vj) hi hj).symm

set_option maxHeartbeats 1000000 in
lemma triangle_line [DecidableEq I] (V : Submodule (ZMod 5) (I → ZMod 5))
    (D : (I → ZMod 5) → Finset I) (hd : ∀ v i, i ∈ D v ↔ v i ≠ 0)
    (uniquePair : ∀ v ∈ V, #(D v) = 4 → ∀ w ∈ V, #(D w) = 4 →
      ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → w i = v i → w j = v j → v = w)
    (nofive : ∀ s : Finset I, #s = 5 →
    (∀ i ∈ s, ∃ v ∈ V, D v = s.erase i) → False)
    {v w : I → ZMod 5} (hv : v ∈ V) (cv : #(D v) = 4)
    (hw : w ∈ V) (cw : #(D w) = 4) (cd : #(D (w-v)) = 4) :
    ∃ x : ZMod 5, w = x • v := by
  by_contra! hn
  let s := D v ∪ D w
  have mem (i : I) : i ∈ s ↔ v i ≠ 0 ∨ w i ≠ 0 := by simp only [s,mem_union,hd]
  have sv : D v ⊆ s := subset_union_left
  have sw : D w ⊆ s := subset_union_right
  have sd : D (w-v) ⊆ s := by
    intro i hi
    rw [hd,Pi.sub_apply] at hi
    rw [mem]
    by_contra! h
    exact hi (by rw [h.1,h.2,sub_self])
  have cancel (x : ZMod 5) (hx : x ≠ 0) {i j : I} (hi : i ∈ s) (hj : j ∈ s)
      (ei : w i = x*v i) (ej : w j = x*v j) : i = j := by
    by_contra ij
    have nz (a : I) (ha : a ∈ s) (ea : w a = x*v a) : v a ≠ 0 := by
      rcases (mem a).mp ha with h|h
      · exact h
      · exact fun e => h (by rw [ea,e,mul_zero])
    exact hn x (proportional V D hd uniquePair hv cv hw cw hx ij (nz i hi ei) (nz j hj ej) ei ej)
  have le : #s ≤ 5 := by
    have b : #(s \ D (w-v)) ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      rw [Finset.mem_sdiff,hd,Pi.sub_apply,not_ne_iff,sub_eq_zero] at hi hj
      exact cancel 1 one_ne_zero hi.1 hj.1 (by rw [hi.2,one_mul]) (by rw [hj.2,one_mul])
    rw [card_sdiff_of_subset sd,cd] at b
    omega
  have size : #s = 5 := by
    by_contra h
    have ve := eq_of_subset_of_card_le sv (by omega)
    have we := eq_of_subset_of_card_le sw (by omega)
    have de := eq_of_subset_of_card_le sd (by omega)
    have nz (i : I) (hi : i ∈ s) : v i ≠ 0 ∧ w i / v i ≠ 0 ∧ w i / v i ≠ 1 := by
      have nv := (hd v i).mp (ve.symm ▸ hi)
      have nw := (hd w i).mp (we.symm ▸ hi)
      have diff := (hd (w-v) i).mp (de.symm ▸ hi)
      exact ⟨nv,div_ne_zero nw nv,fun e => diff (sub_eq_zero.mpr ((div_eq_one_iff_eq nv).mp e))⟩
    let r := fun i => w i / v i
    have ri : Set.InjOn r (s : Set I) := by
      intro i hi j hj eq
      exact cancel (r i) (nz i hi).2.1 hi hj (div_mul_cancel₀ _ (nz i hi).1).symm
        (by rw [eq]; exact (div_mul_cancel₀ _ (nz j hj).1).symm)
    have b : s.image r ⊆ ((univ.erase 0).erase 1 : Finset (ZMod 5)) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨(nz i hi).2.2,mem_erase.mpr ⟨(nz i hi).2.1,mem_univ _⟩⟩
    have hc := card_le_card b
    rw [card_image_of_injOn ri, ← ve,cv] at hc
    rw [card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hc
    omega
  apply nofive s size
  intro i hi
  by_cases vi : v i = 0
  · exact ⟨v,hv,eq_of_subset_of_card_le
      (fun j hj => mem_erase.mpr ⟨fun e => (hd v j).mp hj (e.symm ▸ vi),sv hj⟩)
      (by rw [card_erase_of_mem hi,size,cv])⟩
  by_cases wi : w i = 0
  · exact ⟨w,hw,eq_of_subset_of_card_le
      (fun j hj => mem_erase.mpr ⟨fun e => (hd w j).mp hj (e.symm ▸ wi),sw hj⟩)
      (by rw [card_erase_of_mem hi,size,cw])⟩
  let x := w i / v i
  have ei : w i = x*v i := (div_mul_cancel₀ _ vi).symm
  refine ⟨w-x • v,V.sub_mem hw (V.smul_mem x hv),?_⟩
  ext j
  rw [hd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_ne_zero,mem_erase]
  constructor
  · intro e
    refine ⟨fun h => e (h.symm ▸ ei),?_⟩
    rw [mem]
    by_contra! h
    exact e (by rw [h.1,h.2,mul_zero])
  · exact fun h e => h.1 (cancel x (div_ne_zero wi vi) h.2 hi e ei)

end

/-! ## Quadratic separation -/

section
variable {I : Type}
variable [Fact (Nat.Prime 5)]

lemma avoid (V : Submodule (ZMod 5) (I → ZMod 5))
    (D : (I → ZMod 5) → Finset I) (hd : ∀ v i, i ∈ D v ↔ v i ≠ 0)
    (uniquePair : ∀ v ∈ V, #(D v) = 4 → ∀ w ∈ V, #(D w) = 4 →
      ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → w i = v i → w j = v j → v = w)
    (Q : (I → ZMod 5) → ZMod 5)
    (hQ : ∀ (x : ZMod 5) v, Q (x • v) = x^2 * Q v)
    {i j : I} (ij : i ≠ j) :
    ∃ x : ZMod 5, ∀ v ∈ V, #(D v) = 4 → v i ≠ 0 → v j ≠ 0 →
      x*(v i*v j) + Q v ≠ 0 := by
  by_contra! bad
  choose v hv cv vi vj eq using bad
  let r := fun x => v x j / v x i
  have inj : Function.Injective r := by
    intro x y e
    let t := v y i / v x i
    have nt : t ≠ 0 := div_ne_zero (vi y) (vi x)
    have a : v y i = t * v x i := (div_mul_cancel₀ _ (vi x)).symm
    have b : v y j = t * v x j := by
      have h := (div_eq_div_iff (vi x) (vi y)).mp e
      dsimp [t]
      rw [div_mul_eq_mul_div,eq_div_iff (vi x),← h,mul_comm]
    have p := proportional V D hd uniquePair (hv x) (cv x) (hv y) (cv y) nt ij (vi x) (vj x) a b
    have g := eq y
    rw [a,b,p,hQ] at g
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 nt) (mul_ne_zero (vi x) (vj x)))
    linear_combination t^2 * eq x - g
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj 0
  exact div_ne_zero (vj x) (vi x) hx

lemma choose_quad [DecidableEq I] (V : Submodule (ZMod 5) (I → ZMod 5))
    (D : (I → ZMod 5) → Finset I) (hd : ∀ v i, i ∈ D v ↔ v i ≠ 0)
    (uniquePair : ∀ v ∈ V, #(D v) = 4 → ∀ w ∈ V, #(D w) = 4 →
      ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → w i = v i → w j = v j → v = w)
    [Fintype I] :
    ∃ (s : Finset (I × I)) (c : I × I → ZMod 5), ∀ v ∈ V, #(D v) = 4 →
      ∑ p ∈ s, c p * (v p.1 * v p.2) ≠ 0 := by
  let R := univ.filter (fun p : I × I => p.1 ≠ p.2)
  suffices aux : ∀ s : Finset (I × I), s ⊆ R → ∃ c : I × I → ZMod 5,
      ∀ v ∈ V, #(D v) = 4 → (∀ p ∈ R, v p.1 ≠ 0 → v p.2 ≠ 0 → p ∈ s) →
      ∑ p ∈ s, c p * (v p.1 * v p.2) ≠ 0 by
    obtain ⟨c,hc⟩ := aux R Subset.rfl
    exact ⟨R,c,fun v hv cv => hc v hv cv (fun _ h _ _ => h)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0,fun v _ cv hs => ?_⟩
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < #(D v) by omega)
    exact (notMem_empty (i,j) (hs (i,j) (mem_filter.mpr ⟨mem_univ _,ij⟩)
      ((hd v i).mp hi) ((hd v j).mp hj))).elim
  | @insert p s hp ih =>
    intro hsub
    obtain ⟨c,hc⟩ := ih (Subset.trans (subset_insert _ _) hsub)
    let Q := fun v : I → ZMod 5 => ∑ q ∈ s, c q * (v q.1 * v q.2)
    have hom (x : ZMod 5) (v : I → ZMod 5) : Q (x • v) = x^2 * Q v := by
      simp only [Q,mul_sum,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro q _
      ring
    have ij : p.1 ≠ p.2 := (mem_filter.mp (hsub (mem_insert_self _ _))).2
    obtain ⟨x,hx⟩ := avoid V D hd uniquePair Q hom ij
    refine ⟨Function.update c p x,fun v hv cv hs => ?_⟩
    have e : (∑ q ∈ s, Function.update c p x q * (v q.1*v q.2)) = Q v := by
      apply sum_congr rfl
      intro q hq
      rw [Function.update_of_ne (show q ≠ p from fun h => hp (h ▸ hq))]
    rw [sum_insert hp,Function.update_self,e]
    by_cases hm : v p.1*v p.2 = 0
    · rw [hm,mul_zero,zero_add]
      apply hc v hv cv
      intro q hq ha hb
      apply (mem_insert.mp (hs q hq ha hb)).resolve_left
      rintro rfl
      exact mul_ne_zero ha hb hm
    · exact hx v hv cv (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)

lemma three_quad (s : Finset (I × I)) (c : I × I → ZMod 5)
    (b v : I → ZMod 5) (t : ZMod 5) (t0 : t ≠ 0) (t1 : t ≠ 1)
    (qv : ∑ p ∈ s, c p * (v p.1*v p.2) ≠ 0)
    (h₁ : ∑ p ∈ s, c p * ((b+v) p.1*(b+v) p.2) = ∑ p ∈ s, c p * (b p.1*b p.2))
    (h₂ : ∑ p ∈ s, c p * ((b+t • v) p.1*(b+t • v) p.2) = ∑ p ∈ s, c p * (b p.1*b p.2)) :
    False := by
  apply mul_ne_zero (mul_ne_zero t0 (sub_ne_zero.mpr t1)) qv
  calc
    _ = (∑ p ∈ s, c p * ((b+t • v) p.1*(b+t • v) p.2)) -
        (∑ p ∈ s, c p * (b p.1*b p.2)) -
        t * ((∑ p ∈ s, c p * ((b+v) p.1*(b+v) p.2)) - ∑ p ∈ s, c p * (b p.1*b p.2)) := by
      simp only [← sum_sub_distrib,mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro p _
      ring
    _ = 0 := by rw [h₁,h₂,sub_self,mul_zero,sub_self]

end

/-! ## The coloring -/

section
variable {E : Type} [Field E] {I : Type} [DecidableEq I]

lemma combine [Fact (Nat.Prime 5)] [Fintype I] (V : Submodule (ZMod 5) (I → ZMod 5))
    (D : (I → ZMod 5) → Finset I) (hd : ∀ v i, i ∈ D v ↔ v i ≠ 0)
    (uniquePair : ∀ v ∈ V, #(D v) = 4 → ∀ w ∈ V, #(D w) = 4 →
      ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → w i = v i → w j = v j → v = w)
    (nofive : ∀ s : Finset I, #s = 5 → (∀ i ∈ s, ∃ v ∈ V, D v = s.erase i) → False) :
    ∃ Q : (I → ZMod 5) → ZMod 5, ∀ b x y, x-b ∈ V → y-b ∈ V →
      #(D (x-b)) = 4 → #(D (y-b)) = 4 → #(D (y-x)) = 4 →
      Q x = Q b → Q y = Q b → False := by
  obtain ⟨s,c,hc⟩ := choose_quad V D hd uniquePair
  refine ⟨fun v => ∑ p ∈ s, c p * (v p.1 * v p.2),?_⟩
  intro b x y hv hw cv cw cd a d
  obtain ⟨t,ht⟩ := triangle_line V D hd uniquePair nofive hv cv hw cw (by simpa using cd)
  have d0 : D 0 = ∅ := by ext i; simp [hd]
  have t0 : t ≠ 0 := by
    rintro rfl
    rw [ht, zero_smul,d0,card_empty] at cw
    contradiction
  have t1 : t ≠ 1 := by
    rintro rfl
    rw [one_smul] at ht
    rw [sub_left_inj.mp ht,sub_self,d0,card_empty] at cd
    contradiction
  apply three_quad s c b (x-b) t t0 t1 (hc _ hv cv)
  · rw [add_sub_cancel]
    exact a
  · rw [← ht,add_sub_cancel]
    exact d

set_option maxHeartbeats 1200000 in
lemma coloring [CharP E 5] [Fact (Nat.Prime 5)] [Fintype I] (u : I → E)
    (nu : ∀ i, u i ≠ 0) (inj : Function.Injective u) (plus : ∀ i j, u i + u j ≠ 0)
    (sq : Function.Injective fun i => u i ^ 2) {m : ℕ} (hq : 5^m = 2*((5^m-1)/2)+1)
    (ht : (2:E)^((5^m-1)/2) = -1) (hu : ∀ i, u i ^ ((5^m-1)/2+1) = 1) :
    ∃ f : (I → ZMod 5) → ZMod 5 × E × ZMod 5, ∀ b x y, f x = f b → f y = f b →
      hammingDist x b = 4 → hammingDist y b = 4 → hammingDist y x = 4 → False := by
  let φ := ZMod.castHom (dvd_refl 5) E
  let L := fun v : I → ZMod 5 => ∑ i, φ (v i) * u i
  let V : Submodule (ZMod 5) (I → ZMod 5) :=
    { carrier := {v | ∑ i, v i = 0 ∧ L v = 0}
      zero_mem' := by simp [L]
      add_mem' := by
        rintro v w ⟨a,b⟩ ⟨c,d⟩
        simp only [Set.mem_ofPred_eq,Pi.add_apply,sum_add_distrib,a,c,add_zero,true_and]
        simp only [L,Pi.add_apply,map_add,add_mul,sum_add_distrib] at b d ⊢
        rw [b,d,add_zero]
      smul_mem' := by
        rintro x v ⟨a,b⟩
        simp only [Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,← mul_sum,a,mul_zero,true_and]
        simp only [L,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← mul_sum] at b ⊢
        rw [b,mul_zero] }
  let D := fun v : I → ZMod 5 => univ.filter (fun i => v i ≠ 0)
  have hd (v : I → ZMod 5) (i : I) : i ∈ D v ↔ v i ≠ 0 := by simp [D]
  have hv (v : I → ZMod 5) (hv : v ∈ V) :
      (∑ i ∈ D v, v i = 0) ∧ (∑ i ∈ D v, φ (v i)*u i = 0) ∧
      (∑ i ∈ D v, φ (v i)*(u i)⁻¹ = 0) := by
    have a : ∑ i ∈ D v, v i = 0 := by
      refine Eq.trans (sum_subset (subset_univ _) ?_) hv.1
      intro i _ hn
      exact not_ne_iff.mp (mt (hd v i).mpr hn)
    have b : ∑ i ∈ D v, φ (v i)*u i = 0 := by
      refine Eq.trans (sum_subset (subset_univ _) ?_) hv.2
      intro i _ hn
      rw [not_ne_iff.mp (mt (hd v i).mpr hn),map_zero,zero_mul]
    refine ⟨a,b,?_⟩
    have fix (x : ZMod 5) : iterateFrobenius E 5 m (φ x) = φ x := by
      rw [iterateFrobenius_def,← map_pow]
      suffices ∀ r : ℕ, x ^ (5^r) = x by rw [this]
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have e := congrArg (iterateFrobenius E 5 m) b
    rw [map_sum,map_zero] at e
    simpa only [map_mul,fix,iterateFrobenius_def,circle_inv hq (hu _)] using e
  have dist (v : I → ZMod 5) (a : v ∈ V) (c : #(D v) = 4) :=
    distinct_four φ u nu inj plus hq ht hu v c (fun i => (hd v i).mp)
      (hv v a).1 (hv v a).2.1 (hv v a).2.2
  obtain ⟨Q,hQ⟩ := combine V D hd (by
    intro v av cv w aw cw i j ij vi vj ei ej
    exact rigid φ u nu inj plus sq v w cv cw (hd v) (hd w) (dist v av cv) (dist w aw cw)
      (hv v av).2.1 (hv v av).2.2 (hv w aw).2.1 (hv w aw).2.2
      ((hd v i).mpr vi) ((hd v j).mpr vj) ij ei ej) (by
    intro s cs h
    apply no_five u nu inj sq cs
    intro x hx i j k l ij ik il jk jl kl he
    obtain ⟨v,av,ev⟩ := h x hx
    have cv : #(D v) = 4 := by rw [ev,card_erase_of_mem hx,cs]
    exact balanced φ u nu inj v (fun a => (hd v a).mp) (dist v av cv)
      (hv v av).2.1 (hv v av).2.2 ij ik il jk jl kl (ev.trans he))
  let f := fun v : I → ZMod 5 => (∑ i, v i,L v,Q v)
  have diff {x b : I → ZMod 5} (h : f x = f b) : x-b ∈ V ∧ Q x = Q b := by
    simp only [f,Prod.mk.injEq] at h
    refine ⟨⟨?_,?_⟩,h.2.2⟩
    · simp only [Pi.sub_apply,sum_sub_distrib,h.1,sub_self]
    · have e := h.2.1
      simp only [L,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib] at e ⊢
      exact sub_eq_zero.mpr e
  have weight (x b : I → ZMod 5) : #(D (x-b)) = hammingDist x b := by
    simp only [D,Pi.sub_apply,sub_ne_zero,hammingDist]
  refine ⟨f,fun b x y e g a d c => hQ b x y (diff e).1 (diff g).1
    ((weight x b).trans a) ((weight y b).trans d) ((weight y x).trans c) (diff e).2 (diff g).2⟩

end

/-! ## Choosing the labels and counting colors -/

section
variable {E : Type} [Field E]

lemma power_window {n p a : ℕ} (hn : 1 ≤ n) (hp : 1 < p) (ha : 1 ≤ a) (hap : a ≤ p) :
    ∃ k : ℕ, n ≤ p^k*a ∧ p^k*a ≤ p*n := by
  have ex : ∃ k : ℕ, n ≤ p^k*a := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n hp
    exact ⟨k, hk.le.trans (Nat.le_mul_of_pos_right _ ha)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => simpa using hap.trans (Nat.le_mul_of_pos_right p hn)
  | succ k =>
    have h := not_le.mp (Nat.find_min ex (show k < Nat.find ex by omega))
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ h.le

lemma root_order [Finite E] {b M : ℕ} (hb : b ≠ 0) (h : Nat.card E - 1 = b*M) :
    ∃ g : E, IsPrimitiveRoot g M := by
  obtain ⟨ζ,hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  rw [Nat.card_units,h] at hζ
  have prim : IsPrimitiveRoot (ζ:E) (b*M) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hζ)
  have e := prim.pow_of_dvd hb (dvd_mul_right b M)
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb)] at e
  exact ⟨_,e⟩

lemma label_set [Finite E] [CharP E 5] {n m : ℕ} (hm : m ≠ 0)
    (large : 2*n ≤ 5^m) (cardE : Nat.card E = (5^m)^2) :
    5^m = 2*((5^m-1)/2)+1 ∧
    ∃ u : Fin n → E, (∀ i, u i ≠ 0) ∧ Function.Injective u ∧ (∀ i j, u i+u j ≠ 0) ∧
      Function.Injective (fun i => u i ^ 2) ∧ ∀ i, u i ^ ((5^m-1)/2+1) = 1 := by
  have e : ∃ d, 5^m = 4*d + 1 := by
    clear * - m
    induction m with
    | zero => exact ⟨0,by decide⟩
    | succ m ih =>
      obtain ⟨d,hd⟩ := ih
      exact ⟨5*d+1,by rw [pow_succ,hd]; ring⟩
  obtain ⟨d,hd⟩ := e
  have hpos : 1 < 5^m := one_lt_pow₀ (by decide) hm
  have fact : Nat.card E - 1 = (8*d)*(2*d+1) := by
    rw [cardE,hd]
    apply Nat.sub_eq_of_eq_add
    ring
  obtain ⟨g,hg⟩ := root_order (by omega : 8*d ≠ 0) fact
  let u := fun i : Fin n => g^i.val
  have inj : Function.Injective u := by
    intro i j h
    exact Fin.ext (hg.pow_inj (by omega : i.val < 2*d+1) (by omega : j.val < 2*d+1) h)
  have exp (i : Fin n) : u i ^ (2*d+1) = 1 := by
    dsimp [u]
    rw [← pow_mul,mul_comm,pow_mul,hg.pow_eq_one,one_pow]
  have plus (i j : Fin n) : u i + u j ≠ 0 := by
    intro h
    have t := exp i
    rw [eq_neg_of_add_eq_zero_left h, (odd_two_mul_add_one d).neg_pow,exp] at t
    have one : (1:E) = 0 := by linear_combination 2*t + five_zero (E := E)
    exact one_ne_zero one
  refine ⟨by omega,u,(fun i => pow_ne_zero _ (hg.ne_zero (by omega))),inj,plus,?_,?_⟩
  · intro i j h
    apply inj
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (fun e => plus i j (by rw [e,neg_add_cancel]))
  · intro i
    rw [show (5^m-1)/2+1 = 2*d+1 by omega]
    exact exp i

lemma five_colors [Fact (Nat.Prime 5)] (n : ℕ) (hn : 1 ≤ n) :
    ∃ (C : Type) (inst : Fintype C), @Fintype.card C inst ≤ 62500 * n^2 ∧
      ∃ f : (Fin n → ZMod 5) → C, ∀ b x y, f x = f b → f y = f b →
        hammingDist x b = 4 → hammingDist y b = 4 → hammingDist y x = 4 → False := by
  obtain ⟨k,hk,ub⟩ := power_window (p := 25) (a := 5) (n := 2*n) (by omega)
    (by decide) (by decide) (by decide)
  let m := 2*k+1
  have eq : 5^m = 25^k*5 := by dsimp [m]; rw [pow_succ,pow_mul]; rfl
  rw [← eq] at hk ub
  let K := GaloisField 5 (m*2)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have cardK : Nat.card K = (5^m)^2 := by rw [GaloisField.card _ _ (by omega),pow_mul]
  obtain ⟨hq,u,nu,inj,plus,sq,hu⟩ := label_set hm hk cardK
  let _ : Fintype K := Fintype.ofFinite _
  refine ⟨ZMod 5 × K × ZMod 5,inferInstance,?_,coloring u nu inj plus sq hq (two_power k) hu⟩
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,← Nat.card_eq_fintype_card,cardK]
  calc
    _ ≤ 5 * ((25*(2*n))^2 * 5) := by gcongr
    _ = _ := by ring

end

/-! ## From colors to the extremal quantity -/

lemma fiber_bound {q n r : ℕ} {A C : Type} [Fintype A] [Fintype C] [DecidableEq A]
    (ha : q ≤ Fintype.card A)
    (f : (Fin n → A) → C) (hf : ∀ b x y, f x = f b → f y = f b →
      hammingDist x b = r → hammingDist y b = r → hammingDist y x = r → False) :
    q^n ≤ Fintype.card C * T q n r := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin q) ≤ Fintype.card A by simpa)
  let g := fun x : Fin n → Fin q => f (e ∘ x)
  by_contra! small
  obtain ⟨c,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ) (f := g) (n := T q n r) (fun x _ => mem_univ _) (by simpa)
  let B := univ.filter (fun x => g x = c)
  apply (not_le_of_gt big)
  apply le_csSup
  · refine ⟨Fintype.card (Fin n → Fin q),?_⟩
    rintro _ ⟨a,rfl,_⟩
    exact card_le_univ _
  refine ⟨B,rfl,?_⟩
  intro S triangle
  obtain ⟨b,x,y,bx,by',xy,he⟩ := card_eq_three.mp triangle.card_eq
  have bc (z : (B : Set (Fin n → Fin q))) : f (e ∘ z.val) = c := (mem_filter.mp z.property).2
  have edge (z w : (B : Set (Fin n → Fin q))) (hz : z ∈ S) (hw : w ∈ S) (ne : z ≠ w) :
      hammingDist (e ∘ z.val) (e ∘ w.val) = r := by
    have a : (hammingGraph q n r).Adj z.val w.val := triangle.isClique hz hw ne
    have d : hammingDist z.val w.val = r :=
      a.2.elim id (fun h => (hammingDist_comm _ _).trans h)
    simpa only [hammingDist,Function.comp_apply,ne_eq,e.injective.eq_iff] using d
  exact hf _ _ _ ((bc x).trans (bc b).symm) ((bc y).trans (bc b).symm)
    (edge x b (by simp [he]) (by simp [he]) bx.symm)
    (edge y b (by simp [he]) (by simp [he]) by'.symm)
    (edge y x (by simp [he]) (by simp [he]) xy.symm)

/-- A quantitative instance of the conjectured lower bound through alphabet size five. -/
theorem distance_four {q n : ℕ} (hq : q ≤ 5) (hn : 1 ≤ n) :
    q^n ≤ 62500 * n^2 * T q n 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨C,inst,cap,f,hf⟩ := five_colors n hn
  let _ := inst
  exact (fiber_bound (q := q) (by rwa [ZMod.card]) f hf).trans (Nat.mul_le_mul_right _ cap)

lemma two_check {p : ℕ} [Fact (Nat.Prime p)] {K : Type} [Field K] [CharP K p] {n : ℕ}
    (u : Fin n ↪ K) :
    ∃ f : (Fin n → ZMod p) → ZMod p × K, ∀ b x, f x = f b → hammingDist x b = 2 → False := by
  let φ := ZMod.castHom (dvd_refl p) K
  refine ⟨fun x => (∑ i, x i, ∑ i, φ (x i)*u i),?_⟩
  intro b x e h
  simp only [Prod.mk.injEq] at e
  let s := univ.filter (fun i => x i ≠ b i)
  obtain ⟨i,j,ij,he⟩ := card_eq_two.mp (show #s = 2 from h)
  have a : ∑ k ∈ s, (x k-b k) = 0 := by
    trans ∑ k, (x k - b k)
    · apply sum_subset (subset_univ _)
      intro k _ hk
      simpa [s,sub_eq_zero] using hk
    rw [sum_sub_distrib,e.1,sub_self]
  have d : ∑ k ∈ s, φ (x k-b k)*u k = 0 := by
    trans ∑ k, φ (x k - b k)*u k
    · apply sum_subset (subset_univ _)
      intro k _ hk
      have ek : x k = b k := by simpa [s] using hk
      rw [ek,sub_self,map_zero,zero_mul]
    simp only [map_sub,sub_mul,sum_sub_distrib,e.2,sub_self]
  simp only [he,sum_pair ij] at a d
  have t := congrArg φ a
  rw [map_add,map_zero] at t
  have vi : x i ≠ b i := (mem_filter.mp (show i ∈ s by simp [he])).2
  exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr (sub_ne_zero.mpr vi))
    (sub_ne_zero.mpr (u.injective.ne ij)) (by linear_combination d - u j*t)

lemma distance_two {q p n : ℕ} [Fact (Nat.Prime p)] (hp : q ≤ p) (hn : 1 ≤ n) :
    q^n ≤ p^2 * n * T q n 2 := by
  have h : 1 < p := (Fact.out : Nat.Prime p).one_lt
  obtain ⟨k,lo,hi⟩ := power_window hn h (show 1 ≤ p by omega) le_rfl
  let K := GaloisField p (k+1)
  let _ : Fintype K := Fintype.ofFinite _
  have cardK : Fintype.card K = p^k*p := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by omega),pow_succ]
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card K by simpa only [Fintype.card_fin,cardK])
  obtain ⟨f,hf⟩ := two_check u
  apply (fiber_bound (q := q) (r := 2) (by rwa [ZMod.card]) f
    (fun b x _ e _ d _ _ => hf b x e d)).trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_prod,ZMod.card,cardK,pow_two,mul_assoc]
  exact Nat.mul_le_mul_left p hi

/-! ## Asymptotic bounds -/

lemma lower_bound {q h c : ℕ} (hfin : ∀ n : ℕ, 1 ≤ n → q^n ≤ c * n^h * T q n (2*h)) :
    (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^h) =O[atTop] (fun n : ℕ => (T q n (2*h) : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨c,eventually_atTop.mpr ⟨1,fun n hn => ?_⟩⟩
  have e : (q : ℝ)^n ≤ (c : ℝ) * (n : ℝ)^h * T q n (2*h) := by exact_mod_cast hfin n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^h)).mpr
  exact e.trans_eq (by ring)

theorem lower_four {q : ℕ} (hq : q ≤ 5) :
    (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^2) =O[atTop] (fun n : ℕ => (T q n 4 : ℝ)) :=
  lower_bound (c := 62500) (h := 2) fun _ hn => distance_four hq hn

theorem lower_two (q : ℕ) :
    (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^1) =O[atTop] (fun n : ℕ => (T q n 2 : ℝ)) := by
  obtain ⟨p,hp,pprime⟩ := Nat.exists_infinite_primes q
  have : Fact (Nat.Prime p) := ⟨pprime⟩
  apply lower_bound (h := 1) (c := p^2)
  intro n hn
  rw [pow_one]
  exact distance_two hp hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/arxiv-2610.32789.R1.lean#L169-L171 (via LTS Wiki)
def H1 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ h : ℕ, 1 ≤ h →
    (fun n : ℕ => (T q n (2 * h) : ℝ)) =O[atTop] (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ) ^ h)

def H2 : Prop := ∀ q : ℕ, 6 ≤ q →
  (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^2) =O[atTop] (fun n : ℕ => (T q n 4 : ℝ))

def H3 : Prop := ∀ q : ℕ, 2 ≤ q → ∀ h : ℕ, 3 ≤ h →
  (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^h) =O[atTop] (fun n : ℕ => (T q n (2*h) : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_32789.main := by
  intro up four high q hq h hh
  refine ⟨up q hq h hh,?_⟩
  rcases (show h = 1 ∨ h = 2 ∨ 3 ≤ h by omega) with rfl|rfl|large
  · exact lower_two q
  · by_cases small : q ≤ 5
    · exact lower_four small
    · exact four q (by omega)
  · exact high q hq h large

end OMA.R_arxiv_2610_32789_R2
