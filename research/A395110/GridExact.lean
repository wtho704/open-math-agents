import GridBound
import GridCard

/-! The unconditional lower bound for the project's set cardinality, and the
integral formula for all entries on an interpolated central half-row. -/
namespace GridProfile
open OMA.S_oeis_a395110

theorem count_lower (n : ℕ) : 2^(n/2) ≤ count {0,1,2} n := by
  letI := finite_valid n
  change 2^(n/2) ≤ Nat.card {u : ℕ × ℕ → ℤ // valid n u}
  rcases actual_lower n with proof | impossible
  · exact proof
  · exact (not_finite_iff_infinite.mpr impossible (finite_valid n)).elim

theorem row_sum (m : ℕ) (b : Fin m → Bool) (i : ℕ) : profile m b i m =
    ∑ j : Fin m, if b j then ((min i (j.val+1) : ℕ):ℤ) else 0 := by
  induction m with
  | zero => simp [profile]
  | succ m ih =>
    rw [profile_row,ih,Fin.sum_univ_castSucc]
    rfl

theorem realized_row_sum (n : ℕ) (b : Fin (n/2) → Bool) (i : ℕ) (h : i≤n/2) :
    realize n b (i,n/2) =
      ∑ j : Fin (n/2), if b j then ((min i (j.val+1):ℕ):ℤ) else 0 := by
  have small (s : ℕ) (hs:s≤n/2) : depth n s=s := by dsimp [depth]; omega
  unfold realize
  rw [small i h,small _ le_rfl,row_sum]

theorem realized_center (n : ℕ) (b : Fin (n/2) → Bool) :
    realize n b (n/2,n/2) = ∑ j : Fin (n/2), if b j then ((j.val+1:ℕ):ℤ) else (0:ℤ) := by
  rw [realized_row_sum _ _ _ le_rfl]
  apply Finset.sum_congr rfl
  intro j _
  rw [min_eq_right (by have := j.isLt; omega)]

end GridProfile
#print axioms GridProfile.count_lower
#print axioms GridProfile.realized_row_sum
#print axioms GridProfile.realized_center
