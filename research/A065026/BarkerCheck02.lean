import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert2_0 : deep 1 (18,[])=true := by decide +kernel
theorem cert2_1 : deep 1 (36,[])=true := by decide +kernel
theorem cert2_2 : deep 1 (81,[])=true := by decide +kernel
theorem cert2_3 : deep 1 (153,[])=true := by decide +kernel
theorem cert2_4 : deep 1 (225,[])=true := by decide +kernel
theorem cert2_5 : deep 1 (531,[])=true := by decide +kernel
theorem cert2_6 : deep 1 (603,[])=true := by decide +kernel
theorem cert2_7 : deep 1 (1584,[])=true := by decide +kernel
theorem cert2_8 : deep 1 (2034,[])=true := by decide +kernel
theorem cert2_9 : deep 1 (5202,[])=true := by decide +kernel
theorem cert2_10 : deep 1 (5652,[])=true := by decide +kernel
theorem cert2_11 : deep 1 (12060,[])=true := by decide +kernel
theorem cert2_12 : deep 1 (16884,[])=true := by decide +kernel
theorem cert2_13 : deep 1 (40248,[])=true := by decide +kernel
theorem cert2_14 : deep 1 (51552,[])=true := by decide +kernel
theorem cert2_15 : deep 1 (9,[17])=true := by decide +kernel
theorem cert2_16 : deep 1 (9,[18])=true := by decide +kernel
theorem cert2 : deep 2 (9,[])=true := by
  change ([(18,[]),(36,[]),(81,[]),(153,[]),(225,[]),(531,[]),(603,[]),(1584,[]),(2034,[]),(5202,[]),(5652,[]),(12060,[]),(16884,[]),(40248,[]),(51552,[]),(9,[17]),(9,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert2_0,cert2_1,cert2_2,cert2_3,cert2_4,cert2_5,cert2_6,cert2_7,cert2_8,cert2_9,cert2_10,cert2_11,cert2_12,cert2_13,cert2_14,cert2_15,cert2_16,Bool.and_self]
theorem two2 : deep 1 (9,[])=true := by decide +kernel
end Barker065026
