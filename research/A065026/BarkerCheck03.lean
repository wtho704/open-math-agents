import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert3_0 : deep 1 (34,[])=true := by decide +kernel
theorem cert3_1 : deep 1 (68,[])=true := by decide +kernel
theorem cert3_2 : deep 1 (153,[])=true := by decide +kernel
theorem cert3_3 : deep 1 (289,[])=true := by decide +kernel
theorem cert3_4 : deep 1 (425,[])=true := by decide +kernel
theorem cert3_5 : deep 1 (1003,[])=true := by decide +kernel
theorem cert3_6 : deep 1 (1139,[])=true := by decide +kernel
theorem cert3_7 : deep 1 (2992,[])=true := by decide +kernel
theorem cert3_8 : deep 1 (3842,[])=true := by decide +kernel
theorem cert3_9 : deep 1 (9826,[])=true := by decide +kernel
theorem cert3_10 : deep 1 (10676,[])=true := by decide +kernel
theorem cert3_11 : deep 1 (22780,[])=true := by decide +kernel
theorem cert3_12 : deep 1 (31892,[])=true := by decide +kernel
theorem cert3_13 : deep 1 (76024,[])=true := by decide +kernel
theorem cert3_14 : deep 1 (97376,[])=true := by decide +kernel
theorem cert3_15 : deep 1 (17,[17])=true := by decide +kernel
theorem cert3_16 : deep 1 (17,[18])=true := by decide +kernel
theorem cert3 : deep 2 (17,[])=true := by
  change ([(34,[]),(68,[]),(153,[]),(289,[]),(425,[]),(1003,[]),(1139,[]),(2992,[]),(3842,[]),(9826,[]),(10676,[]),(22780,[]),(31892,[]),(76024,[]),(97376,[]),(17,[17]),(17,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert3_0,cert3_1,cert3_2,cert3_3,cert3_4,cert3_5,cert3_6,cert3_7,cert3_8,cert3_9,cert3_10,cert3_11,cert3_12,cert3_13,cert3_14,cert3_15,cert3_16,Bool.and_self]
theorem two3 : deep 1 (17,[])=true := by decide +kernel
end Barker065026
