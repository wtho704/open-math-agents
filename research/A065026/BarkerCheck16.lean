import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert16_0 : deep 1 (2,[18])=true := by decide +kernel
theorem cert16_1 : deep 1 (4,[18])=true := by decide +kernel
theorem cert16_2 : deep 1 (9,[18])=true := by decide +kernel
theorem cert16_3 : deep 1 (17,[18])=true := by decide +kernel
theorem cert16_4 : deep 1 (25,[18])=true := by decide +kernel
theorem cert16_5 : deep 1 (59,[18])=true := by decide +kernel
theorem cert16_6 : deep 1 (67,[18])=true := by decide +kernel
theorem cert16_7 : deep 1 (176,[18])=true := by decide +kernel
theorem cert16_8 : deep 1 (226,[18])=true := by decide +kernel
theorem cert16_9 : deep 1 (578,[18])=true := by decide +kernel
theorem cert16_10 : deep 1 (628,[18])=true := by decide +kernel
theorem cert16_11 : deep 1 (1340,[18])=true := by decide +kernel
theorem cert16_12 : deep 1 (1876,[18])=true := by decide +kernel
theorem cert16_13 : deep 1 (4472,[18])=true := by decide +kernel
theorem cert16_14 : deep 1 (5728,[18])=true := by decide +kernel
theorem cert16_15 : deep 1 (1,[17,18])=true := by decide +kernel
theorem cert16_16 : deep 1 (1,[18,18])=true := by decide +kernel
theorem cert16 : deep 2 (1,[18])=true := by
  change ([(2,[18]),(4,[18]),(9,[18]),(17,[18]),(25,[18]),(59,[18]),(67,[18]),(176,[18]),(226,[18]),(578,[18]),(628,[18]),(1340,[18]),(1876,[18]),(4472,[18]),(5728,[18]),(1,[17,18]),(1,[18,18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert16_0,cert16_1,cert16_2,cert16_3,cert16_4,cert16_5,cert16_6,cert16_7,cert16_8,cert16_9,cert16_10,cert16_11,cert16_12,cert16_13,cert16_14,cert16_15,cert16_16,Bool.and_self]
theorem two16 : deep 1 (1,[18])=true := by decide +kernel
end Barker065026
