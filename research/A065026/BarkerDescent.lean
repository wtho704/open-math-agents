import BarkerSeparation

namespace Barker065026
open Polynomial
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- At least one still-varying index is bounded by the binary size of the
fixed factor and the number of factors. This makes the finiteness effective. -/
theorem small_coordinate (g : Roots) (l : Factors) (B ell d : ℕ) (o : Bool) (t : ℕ)
    (nonempty : 0<l.length) (rle : l.length ≤ d) (fixed : l.length=1 → 2 ≤ B)
    (bp : 0<B) (bb : B ≤ 2^ell) (eq : B*termsProduct l=value o t) :
    ∃ a∈l,a.2<64*(ell+32*(d+1)) := by
  generalize height : ell+32*(d+1)=H
  let m := levels l-t
  let n := t-levels l
  have hsize : 32*(l.length+1) ≤ H := by omega
  have hpos : 32 ≤ H := by omega
  have bbound : (B:ℝ) ≤ 2^H := (show (B:ℝ) ≤ 2^ell by exact_mod_cast bb).trans (two_bound (by omega))
  obtain ⟨bal,ml,nl⟩ := collision_shift g l B ell o t bp bb eq
  change (B:ℝ)*scaledProduct g l*g.L^m=normalized g o t*g.L^n at bal
  have hm : m ≤ H := by dsimp [m]; omega
  have hn : n ≤ H := by dsimp [n]; omega
  change ∃ a∈l,a.2<64*H
  by_contra! all
  have tall : ∀ a∈l,2*(30*H) ≤ a.2 := fun a ha => by have := all a ha; change 64*H ≤ a.2 at this; omega
  have big : 64*H ≤ levels l := by
    cases l with
    | nil => simp at nonempty
    | cons a l => have := all a (List.mem_cons_self ..); change 64*H ≤ a.2 at this
                  change 64*H ≤ a.2+levels l; omega
  have tout : 2*(30*H) ≤ t := by omega
  let Q := relationPolynomial B l o m n
  have neq : aeval g.L Q≠0 := by
    rw [show aeval g.L Q=_ from eval_relation g.L B l o m n]
    apply mul_ne_zero (by positivity)
    rw [sub_ne_zero,amp_product_form,amp_factor]
    have parity : o.toNat ≤ 1 := by cases o <;> decide
    simpa only [ampl,mul_assoc] using no_amplitude_identity g (B:=B) (m:=m) (n:=n) nonempty (second_count l) parity fixed
  have pos := integer_gap g Q neq
  have lb : (2:ℝ)^(30*H) ≤ (|aeval g.L Q| * 2^(30*H))*|aeval g.M Q| * |aeval g.N Q| := by
    calc
      _ ≤ (|aeval g.L Q| * |aeval g.M Q| * |aeval g.N Q|)*2^(30*H) :=
        le_mul_of_one_le_left (by positivity) pos
      _ = _ := by ac_rfl
  have l1 := principal_estimate g B H l o t m n bbound hsize hm hn tall tout bal
  have m1 : |aeval g.M Q| ≤ (2:ℝ)^(5*H) := conjugate_estimate _ (by rw [abs_le]; constructor <;> linarith [g.negative.1,g.negative.2])
    (fun e => (coeff_bounds g e).2.1) B H l o m n bbound hsize hm hn
  have n1 : |aeval g.N Q| ≤ (2:ℝ)^(5*H) := conjugate_estimate _ (by rw [abs_le]; constructor <;> linarith [g.small.1,g.small.2])
    (fun e => (coeff_bounds g e).2.2) B H l o m n bbound hsize hm hn
  have contradiction := lb.trans (multiply_bounds (multiply_bounds l1 m1 (abs_nonneg _) (le_refl (6*H+5*H)))
    n1 (abs_nonneg _) (show 6*H+5*H+5*H ≤ 16*H by omega))
  have bound := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp contradiction
  omega

theorem term_height (g : Roots) (e : Bool) (k : ℕ) : value e k ≤ 2^(16+2*k) := by
  have gp := g.large
  have eq := normalized_value g e k
  have b := (ratio_bounds g e k).2
  have p : g.L^k ≤ (2:ℝ)^(2*k) := lift_power (a:=2) (by linarith) (by linarith) le_rfl
  have high : (value e k:ℝ) ≤ 2^(16+2*k) := by
    rw [← eq]
    apply multiply_bounds (a:=16) (b:=2*k) _ p (by positivity [gp.1]) le_rfl
    norm_num; exact b
  exact_mod_cast high

theorem term_min (g : Roots) (e : Bool) (k : ℕ) : 2^k ≤ value e k := by
  have gp := g.large
  have eq := normalized_value g e k
  have h : (2:ℝ)^k ≤ value e k := by
    rw [← eq]
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ g.L) k).trans
      (le_mul_of_one_le_left (pow_nonneg (by linarith) _) (ratio_bounds g e k).1)
  exact_mod_cast h

theorem value_nonunit (e : Bool) (k : ℕ) : 2 ≤ value e k := by
  cases e
  · change 2 ≤ x k; rw [← bx]; exact (show 2 ≤ 17+2*k by omega).trans strict_b.le_apply
  · change 2 ≤ y k; rw [← byval]; exact (show 2 ≤ 18+2*k by omega).trans strict_b.le_apply

theorem effective_tail (g : Roots) (l : Factors) (B ell d : ℕ) (o : Bool) (t : ℕ)
    (rle : l.length ≤ d) (fixed : l.length=1 → 2 ≤ B)
    (bp : 0<B) (bb : B ≤ 2^ell) (eq : B*termsProduct l=value o t) :
    t ≤ (ell+32*(d+1))*130^l.length := by
  generalize count : l.length=r at *
  induction r using Nat.strong_induction_on generalizing l B ell with
  | h r ih =>
    by_cases empty : r=0
    · have ee : l=[] := List.length_eq_zero_iff.mp (count.trans empty)
      subst l; simp [termsProduct] at eq
      have q := (term_min g o t).trans (eq ▸ bb)
      have ord := (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp q
      rw [empty]; simp; omega
    have rp : 0<l.length := by omega
    obtain ⟨a,mem,short⟩ := small_coordinate g l B ell d o t rp (by omega) (fun h => fixed (by omega)) bp bb eq
    obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
    let rest := before++after
    let B' := B*value a.1 a.2
    let ell' := ell+16+2*a.2
    have len : rest.length+1=r := by simp [rest] at count ⊢; omega
    have vb := value_nonunit a.1 a.2
    have two : 2 ≤ B' := vb.trans (Nat.le_mul_of_pos_left _ bp)
    have bb' : B' ≤ 2^ell' := by
      dsimp [B',ell']; rw [show ell+16+2*a.2=ell+(16+2*a.2) by omega,pow_add]
      exact Nat.mul_le_mul bb (term_height g _ _)
    have eq' : B'*termsProduct rest=value o t := by
      simpa [B',termsProduct,rest,mul_assoc,mul_left_comm,mul_comm] using eq
    have smaller : t ≤ (ell'+32*(d+1))*130^rest.length := by
      apply ih rest.length (by omega) (l:=rest) (B:=B') (ell:=ell')
      all_goals first | exact bb' | exact eq' | exact fun _ => two | rfl | omega
    have step : ell'+32*(d+1) ≤ (ell+32*(d+1))*130 := by dsimp [ell']; omega
    calc
      t ≤ _ := smaller
      _ ≤ (ell+32*(d+1))*130*130^rest.length := Nat.mul_le_mul_right _ step
      _ = (ell+32*(d+1))*130^r := by rw [← len,pow_succ]; ring

end Barker065026
