import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert5_0 : deep 1 (118,[])=true := by decide +kernel
theorem cert5_1 : deep 1 (236,[])=true := by decide +kernel
theorem cert5_2 : deep 1 (531,[])=true := by decide +kernel
theorem cert5_3 : deep 1 (1003,[])=true := by decide +kernel
theorem cert5_4 : deep 1 (1475,[])=true := by decide +kernel
theorem cert5_5 : deep 1 (3481,[])=true := by decide +kernel
theorem cert5_6 : deep 1 (3953,[])=true := by decide +kernel
theorem cert5_7 : deep 1 (10384,[])=true := by decide +kernel
theorem cert5_8 : deep 1 (13334,[])=true := by decide +kernel
theorem cert5_9 : deep 1 (34102,[])=true := by decide +kernel
theorem cert5_10 : deep 1 (37052,[])=true := by decide +kernel
theorem cert5_11 : deep 1 (79060,[])=true := by decide +kernel
theorem cert5_12 : deep 1 (110684,[])=true := by decide +kernel
theorem cert5_13 : deep 1 (263848,[])=true := by decide +kernel
theorem cert5_14 : deep 1 (337952,[])=true := by decide +kernel
theorem cert5_15 : deep 1 (59,[17])=true := by decide +kernel
theorem cert5_16 : deep 1 (59,[18])=true := by decide +kernel
theorem cert5 : deep 2 (59,[])=true := by
  change ([(118,[]),(236,[]),(531,[]),(1003,[]),(1475,[]),(3481,[]),(3953,[]),(10384,[]),(13334,[]),(34102,[]),(37052,[]),(79060,[]),(110684,[]),(263848,[]),(337952,[]),(59,[17]),(59,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert5_0,cert5_1,cert5_2,cert5_3,cert5_4,cert5_5,cert5_6,cert5_7,cert5_8,cert5_9,cert5_10,cert5_11,cert5_12,cert5_13,cert5_14,cert5_15,cert5_16,Bool.and_self]
theorem two5 : deep 1 (59,[])=true := by decide +kernel
end Barker065026
