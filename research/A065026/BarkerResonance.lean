import BarkerRoots

namespace Barker065026
open Polynomial

noncomputable def numerP : ℤ[X] := 53932*X^2+57968*X-35792
noncomputable def unitP : ℤ[X] := X^2-3*X+1

theorem eval_numer {K : Type*} [CommRing K] (z : K) : aeval z numerP=numer z := by
  simp [numerP,numer,map_ofNat]
theorem eval_unit {K : Type*} [CommRing K] (z : K) : aeval z unitP=unitAt z := by
  simp [unitP,unitAt,map_ofNat]

/-- Reduction at -1 modulo 3 separates every higher product amplitude. -/
theorem many_nonresonance {L : ℝ} (hL : poly L=0) (B k j e m n : ℕ) (hk : 0<k) :
    (B:ℝ)*(numer L)^k*(unitAt L)^j*L^m ≠ (47:ℝ)^k*(unitAt L)^e*L^n := by
  intro h
  let f : ℤ[X] := C (B:ℤ)*numerP^k*unitP^j*X^m-(47:ℤ[X])^k*unitP^e*X^n
  have eq : aeval L f=0 := by simpa [f,eval_numer,eval_unit,map_ofNat,sub_eq_zero] using h
  have bad := transfer_root hL eq (-1 : ZMod 3) (by decide : poly (-1 : ZMod 3)=0)
  have zero : numer (-1 : ZMod 3)=0 := by decide
  have un : unitAt (-1 : ZMod 3)≠0 := by decide
  have ff : (47 : ZMod 3)≠0 := by decide
  have one : (-1 : ZMod 3)≠0 := by decide
  simp only [f,map_sub,map_mul,map_pow,eval_numer,eval_unit,aeval_X,map_ofNat,zero,
    zero_pow (by omega : k≠0),mul_zero,zero_mul,zero_sub,neg_eq_zero] at bad
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ff) (pow_ne_zero _ un)) (pow_ne_zero _ one)) bad

theorem single_nonresonance {L N : ℝ} (hL : poly L=0) (hN : poly N=0)
    (large : 1<L) (small : 0<N ∧ N<1) (uL : 0<unitAt L) (uN : unitAt N<0)
    (B j e m n : ℕ) (hB : 2 ≤ B) (hj : j ≤ 1) (he : e ≤ 1) :
    (B:ℝ)*(unitAt L)^j*L^m ≠ (unitAt L)^e*L^n := by
  intro h
  let f : ℤ[X] := C (B:ℤ)*unitP^j*X^m-unitP^e*X^n
  have eq : aeval L f=0 := by simpa [f,eval_unit,sub_eq_zero] using h
  have t := transfer_root hL eq N hN
  have hsmall : (B:ℝ)*(unitAt N)^j*N^m=(unitAt N)^e*N^n := by
    simpa [f,eval_unit,sub_eq_zero] using t
  have bpos : (1:ℝ)<B := by exact_mod_cast (show 1<B by omega)
  have npos (k : ℕ) : 0<N^k := pow_pos small.1 _
  have same : j=e := by
    by_contra different
    rcases (show j=0 ∧ e=1 ∨ j=1 ∧ e=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals simp only [pow_zero,pow_one,mul_one,one_mul] at hsmall
    · exact (ne_of_gt (lt_trans (mul_neg_of_neg_of_pos uN (npos _))
        (mul_pos (by linarith : 0<(B:ℝ)) (npos _)))) hsmall
    · exact (ne_of_lt (lt_trans (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) uN) (npos _)) (npos _))) hsmall
  subst e
  have cancel (s t : ℝ) (ht : t≠0) (h : (B:ℝ)*t*s^m=t*s^n) : (B:ℝ)*s^m=s^n := by
    apply mul_left_cancel₀ ht
    linear_combination h
  have a := cancel L _ (pow_ne_zero _ uL.ne') h
  have b := cancel N _ (pow_ne_zero _ uN.ne) hsmall
  have lt : L^m<L^n := by rw [← a]; simpa using (lt_mul_of_one_lt_left (pow_pos (by linarith : 0<L) m) bpos)
  have mn : m<n := by_contra fun hh => (not_lt_of_ge (pow_le_pow_right₀ large.le (by omega))) lt
  have sm := pow_lt_pow_right_of_lt_one₀ small.1 small.2 mn
  have gt : N^m<(B:ℝ)*N^m := lt_mul_of_one_lt_left (npos m) bpos
  linarith

end Barker065026
