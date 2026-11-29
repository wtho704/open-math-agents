import BarkerCapped

namespace BarkerBinary
open Finset Barker065026 OMA.R_oeis_a065026_R1

/-- The first k powers of two, starting at one. -/
def binaryPrefix (k : ℕ) : Finset ℕ := (range k).image (fun i => 2^i)

theorem binary_sums (k z : ℕ) : z∈(binaryPrefix k).subsetSum ↔ z<2^k := by
  induction k generalizing z with
  | zero => simp [binaryPrefix,Finset.subsetSum]
  | succ k ih =>
    have fr : 2^k ∉ binaryPrefix k := fun h => (Nat.lt_irrefl _ ((ih _).mp (subset_subsetSum h)))
    rw [show binaryPrefix (k+1)=insert (2^k) (binaryPrefix k) by simp [binaryPrefix,range_add_one],insert_sums fr,ih,ih,pow_succ]
    omega

theorem small_cap_reach (d : ℕ) (small : d ≤ 1) (F : Finset ℕ) (z : ℕ) :
    CappedReach d F z ↔ z∈F.subsetSum := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨T,ht,ne,card,pr⟩)
  · exact h
  · have pos := Finset.card_pos.mpr ne
    obtain ⟨u,eq⟩ := Finset.card_eq_one.mp (by omega : T.card=1)
    subst T
    simp only [prod_singleton] at pr
    subst z
    exact subset_subsetSum (ht (mem_singleton_self _))

theorem greedy_powers (d : ℕ) (small : d ≤ 1) (k : ℕ) :
    0<2^k ∧ ¬CappedReach d (binaryPrefix k) (2^k) ∧
      ∀ z,0<z → z<2^k → CappedReach d (binaryPrefix k) z := by
  simp only [small_cap_reach d small,binary_sums,lt_self_iff_false,not_false_eq_true,true_and]
  exact ⟨by positivity,fun _ _ h => h⟩

end BarkerBinary
