import CoverDisproof
import FolkChargeGrowth

/-! A power-law obstruction for the first arithmetic Folkman coefficient.
The seed and the basic dyadic bootstrap are from @yhay81, following
@cristian-frunze. We retain the exact expansion 7/2 of the dyadic scale. -/
namespace FolkExponent
open Filter Real Erdos142CoverBootstrap

theorem power_defect (D : ℕ → ℝ) {v : ℝ} (hv : 1 < v) (gap : 7/2 < v^2)
    (unbounded : ∀ B : ℝ, ∀ K : ℕ, ∃ j ≥ K, B < D j)
    (upper : ∀ j, D j ≤ 4 * √((j:ℝ)*log 2))
    (cost : ℝ) (K : ℕ) : ∃ j ≥ K, cost < v*D j-D (next j) := by
  by_contra! bad
  let B := max (cost/(v-1)) 0
  have hB : 0 ≤ B := le_max_right _ _
  have cb : cost ≤ B*(v-1) := (div_le_iff₀ (by linarith)).mp (le_max_left ..)
  obtain ⟨j,hj,hD⟩ := unbounded (B+1) K
  let a : ℕ → ℕ := fun n => next^[n] j
  have start : a 0 = j := rfl
  have step (n : ℕ) : a (n+1) = next (a n) := Function.iterate_succ_apply' ..
  have grow (n : ℕ) : j ≤ a n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [step]; unfold next; omega
  have cap (n : ℕ) : (a n : ℝ)+1 ≤ (7/2:ℝ)^n*(j+1) := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have he : 2*(a (n+1)+1) ≤ 7*(a n+1) := by rw [step]; unfold next; omega
      have he' : (2:ℝ)*(a (n+1)+1) ≤ 7*(a n+1) := by exact_mod_cast he
      rw [pow_succ]; linarith
  have gain (n : ℕ) : v^n ≤ D (a n)-B := by
    induction n with
    | zero => rw [start,pow_zero]; linarith
    | succ n ih =>
      have bd := bad _ (hj.trans (grow n))
      have im := mul_le_mul_of_nonneg_left ih (by linarith : 0≤v)
      rw [step,pow_succ]; nlinarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (16*((j:ℝ)+1)*log 2)
    (show 1 < v^2/(7/2:ℝ) by rw [lt_div_iff₀ (by norm_num)]; linarith)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hn
  have zpos : 0 ≤ v := by linarith
  have power : v^n ≤ 4*√((a n:ℝ)*log 2) := (gain n).trans (by linarith [upper (a n)])
  have hs := pow_le_pow_left₀ (pow_nonneg zpos n) power 2
  rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul,Nat.mul_comm,pow_mul] at hs
  have c := mul_le_mul_of_nonneg_right (cap n) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem power_gain {v : ℝ} (hv : 1 < v) (gap : 7/2 < v^2) (C : ℝ) (hC : 0<C) (K : ℕ) :
    ∃ j ≥ K, C*(rho j)^v < rho (next j) := by
  let p (j : ℕ) : ℝ := (2:ℝ)^j
  let v' (j : ℕ) : ℝ := rothNumberNat (2^j)
  let D (j : ℕ) := log (p j)-log (v' j)
  have hp (j : ℕ) : 0<p j := by dsimp [p]; positivity
  have hb (j : ℕ) : p j * exp (-4 * √(log (p j))) ≤ v' j := by
    simpa [p,v'] using Behrend.roth_lower_bound (N := 2^j)
  have hv' (j : ℕ) := (mul_pos (hp j) (exp_pos _)).trans_le (hb j)
  have hD (j : ℕ) : D j ≤ 4 * √((j:ℝ)*log 2) := by
    have h := log_le_log (mul_pos (hp j) (exp_pos _)) (hb j)
    rw [log_mul (hp j).ne' (exp_pos _).ne',log_exp] at h
    have he : log (p j) = j * log 2 := log_pow _ _
    dsimp only [D]
    rw [he] at h ⊢
    linarith
  have hun (B : ℝ) (M : ℕ) : ∃ j ≥ M, B < D j := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (rothNumberNat_isLittleO_id.def (exp_pos (-(B+1))))
    let j := max M N
    have hj : N ≤ 2^j := (le_max_right M N).trans Nat.lt_two_pow_self.le
    have hle : v' j ≤ exp (-(B+1))*p j := by simpa [p,v',Real.norm_eq_abs] using hN _ hj
    have h := log_le_log (hv' j) hle
    rw [log_mul (exp_pos _).ne' (hp j).ne',log_exp] at h
    exact ⟨j,le_max_left _ _, by dsimp [D]; linarith⟩
  obtain ⟨j,hj,h⟩ := power_defect D hv gap hun hD (log C) K
  have pos (i : ℕ) : 0 < rho i := div_pos (hv' i) (hp i)
  have hl (i : ℕ) : log (rho i) = -D i := by
    change log (v' i / p i) = -(log (p i)-log (v' i))
    rw [log_div (hv' i).ne' (hp i).ne']; ring
  refine ⟨j,hj,(log_lt_log_iff (mul_pos hC (Real.rpow_pos_of_pos (pos j) _)) (pos _)).mp ?_⟩
  rw [log_mul hC.ne' (Real.rpow_pos_of_pos (pos j) _).ne',Real.log_rpow (pos j),hl,hl]
  linarith
end FolkExponent
#print axioms FolkExponent.power_defect
#print axioms FolkExponent.power_gain
