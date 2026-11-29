import BarkerCapped
import BarkerArity5

namespace Barker065026

theorem exclusion_five : ExclusionThrough 5 := by
  intro l lo hi good n hn
  by_cases h : l.length ≤ 4
  · exact exclusion_four l lo h good n hn
  · exact no_arity_5 l (by omega) good n hn

theorem greedy_for_caps_three_to_five (d : ℕ) (low : 3 ≤ d) (upper : d ≤ 5) (n : ℕ) (hn : 2 ≤ n) :
    0<b n ∧ ¬CappedReach d (past n) (b n) ∧ ∀ z,0<z → z<b n → CappedReach d (past n) z :=
  capped_greedy low (fun l lo hi good j hj => exclusion_five l lo (hi.trans upper) good j hj) n hn

theorem first_failure_needs_six {n : ℕ} (p : ∀ i<n,OMA.S_oeis_a065026.a i=b i)
    (h : OMA.S_oeis_a065026.a n≠b n) :
    b n<OMA.S_oeis_a065026.a n ∧ ∃ l : List ℕ,l.Nodup ∧ 6 ≤ l.length ∧
      (∀ i∈l,2 ≤ i ∧ i<n) ∧ (l.map b).prod=b n ∧ n ≤ 2^(9*l.length+7) :=
  discrepancy_witness exclusion_five p h

end Barker065026
