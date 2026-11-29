import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert13_0 : deep 1 (8944,[])=true := by decide +kernel
theorem cert13_1 : deep 1 (17888,[])=true := by decide +kernel
theorem cert13_2 : deep 1 (40248,[])=true := by decide +kernel
theorem cert13_3 : deep 1 (76024,[])=true := by decide +kernel
theorem cert13_4 : deep 1 (111800,[])=true := by decide +kernel
theorem cert13_5 : deep 1 (263848,[])=true := by decide +kernel
theorem cert13_6 : deep 1 (299624,[])=true := by decide +kernel
theorem cert13_7 : deep 1 (787072,[])=true := by decide +kernel
theorem cert13_8 : deep 1 (1010672,[])=true := by decide +kernel
theorem cert13_9 : deep 1 (2584816,[])=true := by decide +kernel
theorem cert13_10 : deep 1 (2808416,[])=true := by decide +kernel
theorem cert13_11 : deep 1 (5992480,[])=true := by decide +kernel
theorem cert13_12 : deep 1 (8389472,[])=true := by decide +kernel
theorem cert13_13 : deep 1 (19998784,[])=true := by decide +kernel
theorem cert13_14 : deep 1 (25615616,[])=true := by decide +kernel
theorem cert13_15 : deep 1 (4472,[17])=true := by decide +kernel
theorem cert13_16 : deep 1 (4472,[18])=true := by decide +kernel
theorem cert13 : deep 2 (4472,[])=true := by
  change ([(8944,[]),(17888,[]),(40248,[]),(76024,[]),(111800,[]),(263848,[]),(299624,[]),(787072,[]),(1010672,[]),(2584816,[]),(2808416,[]),(5992480,[]),(8389472,[]),(19998784,[]),(25615616,[]),(4472,[17]),(4472,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert13_0,cert13_1,cert13_2,cert13_3,cert13_4,cert13_5,cert13_6,cert13_7,cert13_8,cert13_9,cert13_10,cert13_11,cert13_12,cert13_13,cert13_14,cert13_15,cert13_16,Bool.and_self]
theorem two13 : deep 1 (4472,[])=true := by decide +kernel
end Barker065026
