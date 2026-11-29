import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert0_0 : deep 1 (4,[])=true := by decide +kernel
theorem cert0_1 : deep 1 (8,[])=true := by decide +kernel
theorem cert0_2 : deep 1 (18,[])=true := by decide +kernel
theorem cert0_3 : deep 1 (34,[])=true := by decide +kernel
theorem cert0_4 : deep 1 (50,[])=true := by decide +kernel
theorem cert0_5 : deep 1 (118,[])=true := by decide +kernel
theorem cert0_6 : deep 1 (134,[])=true := by decide +kernel
theorem cert0_7 : deep 1 (352,[])=true := by decide +kernel
theorem cert0_8 : deep 1 (452,[])=true := by decide +kernel
theorem cert0_9 : deep 1 (1156,[])=true := by decide +kernel
theorem cert0_10 : deep 1 (1256,[])=true := by decide +kernel
theorem cert0_11 : deep 1 (2680,[])=true := by decide +kernel
theorem cert0_12 : deep 1 (3752,[])=true := by decide +kernel
theorem cert0_13 : deep 1 (8944,[])=true := by decide +kernel
theorem cert0_14 : deep 1 (11456,[])=true := by decide +kernel
theorem cert0_15 : deep 1 (2,[17])=true := by decide +kernel
theorem cert0_16 : deep 1 (2,[18])=true := by decide +kernel
theorem cert0 : deep 2 (2,[])=true := by
  change ([(4,[]),(8,[]),(18,[]),(34,[]),(50,[]),(118,[]),(134,[]),(352,[]),(452,[]),(1156,[]),(1256,[]),(2680,[]),(3752,[]),(8944,[]),(11456,[]),(2,[17]),(2,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert0_0,cert0_1,cert0_2,cert0_3,cert0_4,cert0_5,cert0_6,cert0_7,cert0_8,cert0_9,cert0_10,cert0_11,cert0_12,cert0_13,cert0_14,cert0_15,cert0_16,Bool.and_self]
theorem two0 : deep 1 (2,[])=true := by decide +kernel
end Barker065026
