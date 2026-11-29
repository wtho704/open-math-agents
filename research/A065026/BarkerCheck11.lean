import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert11_0 : deep 1 (2680,[])=true := by decide +kernel
theorem cert11_1 : deep 1 (5360,[])=true := by decide +kernel
theorem cert11_2 : deep 1 (12060,[])=true := by decide +kernel
theorem cert11_3 : deep 1 (22780,[])=true := by decide +kernel
theorem cert11_4 : deep 1 (33500,[])=true := by decide +kernel
theorem cert11_5 : deep 1 (79060,[])=true := by decide +kernel
theorem cert11_6 : deep 1 (89780,[])=true := by decide +kernel
theorem cert11_7 : deep 1 (235840,[])=true := by decide +kernel
theorem cert11_8 : deep 1 (302840,[])=true := by decide +kernel
theorem cert11_9 : deep 1 (774520,[])=true := by decide +kernel
theorem cert11_10 : deep 1 (841520,[])=true := by decide +kernel
theorem cert11_11 : deep 1 (1795600,[])=true := by decide +kernel
theorem cert11_12 : deep 1 (2513840,[])=true := by decide +kernel
theorem cert11_13 : deep 1 (5992480,[])=true := by decide +kernel
theorem cert11_14 : deep 1 (7675520,[])=true := by decide +kernel
theorem cert11_15 : deep 1 (1340,[17])=true := by decide +kernel
theorem cert11_16 : deep 1 (1340,[18])=true := by decide +kernel
theorem cert11 : deep 2 (1340,[])=true := by
  change ([(2680,[]),(5360,[]),(12060,[]),(22780,[]),(33500,[]),(79060,[]),(89780,[]),(235840,[]),(302840,[]),(774520,[]),(841520,[]),(1795600,[]),(2513840,[]),(5992480,[]),(7675520,[]),(1340,[17]),(1340,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert11_0,cert11_1,cert11_2,cert11_3,cert11_4,cert11_5,cert11_6,cert11_7,cert11_8,cert11_9,cert11_10,cert11_11,cert11_12,cert11_13,cert11_14,cert11_15,cert11_16,Bool.and_self]
theorem two11 : deep 1 (1340,[])=true := by decide +kernel
end Barker065026
