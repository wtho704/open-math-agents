import PairQuick
namespace BarkerPairs
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem pair_groups_checked : ∀ g∈descriptors 20 2, testGroup g=true := by decide +kernel

theorem no_pair {l : List ℕ} (good : ∀ i∈l,2 ≤ i) (len : l.length=2) {n : ℕ} (hn : 11 ≤ n) :
    (l.map b).prod ≠ b n :=
  bounded_exclusion (by decide : 10 ≤ 20) pair_groups_checked len good hn
end BarkerPairs
