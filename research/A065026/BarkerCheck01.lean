import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert1_0 : deep 1 (8,[])=true := by decide +kernel
theorem cert1_1 : deep 1 (16,[])=true := by decide +kernel
theorem cert1_2 : deep 1 (36,[])=true := by decide +kernel
theorem cert1_3 : deep 1 (68,[])=true := by decide +kernel
theorem cert1_4 : deep 1 (100,[])=true := by decide +kernel
theorem cert1_5 : deep 1 (236,[])=true := by decide +kernel
theorem cert1_6 : deep 1 (268,[])=true := by decide +kernel
theorem cert1_7 : deep 1 (704,[])=true := by decide +kernel
theorem cert1_8 : deep 1 (904,[])=true := by decide +kernel
theorem cert1_9 : deep 1 (2312,[])=true := by decide +kernel
theorem cert1_10 : deep 1 (2512,[])=true := by decide +kernel
theorem cert1_11 : deep 1 (5360,[])=true := by decide +kernel
theorem cert1_12 : deep 1 (7504,[])=true := by decide +kernel
theorem cert1_13 : deep 1 (17888,[])=true := by decide +kernel
theorem cert1_14 : deep 1 (22912,[])=true := by decide +kernel
theorem cert1_15 : deep 1 (4,[17])=true := by decide +kernel
theorem cert1_16 : deep 1 (4,[18])=true := by decide +kernel
theorem cert1 : deep 2 (4,[])=true := by
  change ([(8,[]),(16,[]),(36,[]),(68,[]),(100,[]),(236,[]),(268,[]),(704,[]),(904,[]),(2312,[]),(2512,[]),(5360,[]),(7504,[]),(17888,[]),(22912,[]),(4,[17]),(4,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert1_0,cert1_1,cert1_2,cert1_3,cert1_4,cert1_5,cert1_6,cert1_7,cert1_8,cert1_9,cert1_10,cert1_11,cert1_12,cert1_13,cert1_14,cert1_15,cert1_16,Bool.and_self]
theorem two1 : deep 1 (4,[])=true := by decide +kernel
end Barker065026
