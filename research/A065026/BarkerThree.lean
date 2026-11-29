import BarkerCheck00
import BarkerCheck01
import BarkerCheck02
import BarkerCheck03
import BarkerCheck04
import BarkerCheck05
import BarkerCheck06
import BarkerCheck07
import BarkerCheck08
import BarkerCheck09
import BarkerCheck10
import BarkerCheck11
import BarkerCheck12
import BarkerCheck13
import BarkerCheck14
import BarkerCheck15
import BarkerCheck16
namespace Barker065026
theorem all_two : deep 2 (1,[])=true := by
  change ([(2,[]),(4,[]),(9,[]),(17,[]),(25,[]),(59,[]),(67,[]),(176,[]),(226,[]),(578,[]),(628,[]),(1340,[]),(1876,[]),(4472,[]),(5728,[]),(1,[17]),(1,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,two0,two1,two2,two3,two4,two5,two6,two7,two8,two9,two10,two11,two12,two13,two14,two15,two16,Bool.and_self]
theorem all_cert : deep 3 (1,[])=true := by
  change ([(2,[]),(4,[]),(9,[]),(17,[]),(25,[]),(59,[]),(67,[]),(176,[]),(226,[]),(578,[]),(628,[]),(1340,[]),(1876,[]),(4472,[]),(5728,[]),(1,[17]),(1,[18])]).all (deep 2)=true
  simp only [List.all_cons,List.all_nil,cert0,cert1,cert2,cert3,cert4,cert5,cert6,cert7,cert8,cert9,cert10,cert11,cert12,cert13,cert14,cert15,cert16,Bool.and_self]
theorem no_two_or_three {is : List ℕ} (hi : ∀ i ∈ is, 2 ≤ i)
    (hlen : is.length=2 ∨ is.length=3) {n : ℕ} (hn : 17 ≤ n) : (is.map b).prod ≠ b n := by
  rcases hlen with d|d
  · exact bounded_exclusion (cut:=16) (by decide) (deep_sound _ all_two) d hi hn
  · exact bounded_exclusion (cut:=16) (by decide) (deep_sound _ all_cert) d hi hn
end Barker065026
