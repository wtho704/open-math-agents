import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert15_0 : deep 1 (2,[17])=true := by decide +kernel
theorem cert15_1 : deep 1 (4,[17])=true := by decide +kernel
theorem cert15_2 : deep 1 (9,[17])=true := by decide +kernel
theorem cert15_3 : deep 1 (17,[17])=true := by decide +kernel
theorem cert15_4 : deep 1 (25,[17])=true := by decide +kernel
theorem cert15_5 : deep 1 (59,[17])=true := by decide +kernel
theorem cert15_6 : deep 1 (67,[17])=true := by decide +kernel
theorem cert15_7 : deep 1 (176,[17])=true := by decide +kernel
theorem cert15_8 : deep 1 (226,[17])=true := by decide +kernel
theorem cert15_9 : deep 1 (578,[17])=true := by decide +kernel
theorem cert15_10 : deep 1 (628,[17])=true := by decide +kernel
theorem cert15_11 : deep 1 (1340,[17])=true := by decide +kernel
theorem cert15_12 : deep 1 (1876,[17])=true := by decide +kernel
theorem cert15_13 : deep 1 (4472,[17])=true := by decide +kernel
theorem cert15_14 : deep 1 (5728,[17])=true := by decide +kernel
theorem cert15_15 : deep 1 (1,[17,17])=true := by decide +kernel
theorem cert15_16 : deep 1 (1,[18,17])=true := by decide +kernel
theorem cert15 : deep 2 (1,[17])=true := by
  change ([(2,[17]),(4,[17]),(9,[17]),(17,[17]),(25,[17]),(59,[17]),(67,[17]),(176,[17]),(226,[17]),(578,[17]),(628,[17]),(1340,[17]),(1876,[17]),(4472,[17]),(5728,[17]),(1,[17,17]),(1,[18,17])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert15_0,cert15_1,cert15_2,cert15_3,cert15_4,cert15_5,cert15_6,cert15_7,cert15_8,cert15_9,cert15_10,cert15_11,cert15_12,cert15_13,cert15_14,cert15_15,cert15_16,Bool.and_self]
theorem two15 : deep 1 (1,[17])=true := by decide +kernel
end Barker065026
