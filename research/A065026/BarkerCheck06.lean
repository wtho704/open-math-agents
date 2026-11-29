import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert6_0 : deep 1 (134,[])=true := by decide +kernel
theorem cert6_1 : deep 1 (268,[])=true := by decide +kernel
theorem cert6_2 : deep 1 (603,[])=true := by decide +kernel
theorem cert6_3 : deep 1 (1139,[])=true := by decide +kernel
theorem cert6_4 : deep 1 (1675,[])=true := by decide +kernel
theorem cert6_5 : deep 1 (3953,[])=true := by decide +kernel
theorem cert6_6 : deep 1 (4489,[])=true := by decide +kernel
theorem cert6_7 : deep 1 (11792,[])=true := by decide +kernel
theorem cert6_8 : deep 1 (15142,[])=true := by decide +kernel
theorem cert6_9 : deep 1 (38726,[])=true := by decide +kernel
theorem cert6_10 : deep 1 (42076,[])=true := by decide +kernel
theorem cert6_11 : deep 1 (89780,[])=true := by decide +kernel
theorem cert6_12 : deep 1 (125692,[])=true := by decide +kernel
theorem cert6_13 : deep 1 (299624,[])=true := by decide +kernel
theorem cert6_14 : deep 1 (383776,[])=true := by decide +kernel
theorem cert6_15 : deep 1 (67,[17])=true := by decide +kernel
theorem cert6_16 : deep 1 (67,[18])=true := by decide +kernel
theorem cert6 : deep 2 (67,[])=true := by
  change ([(134,[]),(268,[]),(603,[]),(1139,[]),(1675,[]),(3953,[]),(4489,[]),(11792,[]),(15142,[]),(38726,[]),(42076,[]),(89780,[]),(125692,[]),(299624,[]),(383776,[]),(67,[17]),(67,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert6_0,cert6_1,cert6_2,cert6_3,cert6_4,cert6_5,cert6_6,cert6_7,cert6_8,cert6_9,cert6_10,cert6_11,cert6_12,cert6_13,cert6_14,cert6_15,cert6_16,Bool.and_self]
theorem two6 : deep 1 (67,[])=true := by decide +kernel
end Barker065026
