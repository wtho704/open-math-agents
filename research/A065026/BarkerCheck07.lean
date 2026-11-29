import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert7_0 : deep 1 (352,[])=true := by decide +kernel
theorem cert7_1 : deep 1 (704,[])=true := by decide +kernel
theorem cert7_2 : deep 1 (1584,[])=true := by decide +kernel
theorem cert7_3 : deep 1 (2992,[])=true := by decide +kernel
theorem cert7_4 : deep 1 (4400,[])=true := by decide +kernel
theorem cert7_5 : deep 1 (10384,[])=true := by decide +kernel
theorem cert7_6 : deep 1 (11792,[])=true := by decide +kernel
theorem cert7_7 : deep 1 (30976,[])=true := by decide +kernel
theorem cert7_8 : deep 1 (39776,[])=true := by decide +kernel
theorem cert7_9 : deep 1 (101728,[])=true := by decide +kernel
theorem cert7_10 : deep 1 (110528,[])=true := by decide +kernel
theorem cert7_11 : deep 1 (235840,[])=true := by decide +kernel
theorem cert7_12 : deep 1 (330176,[])=true := by decide +kernel
theorem cert7_13 : deep 1 (787072,[])=true := by decide +kernel
theorem cert7_14 : deep 1 (1008128,[])=true := by decide +kernel
theorem cert7_15 : deep 1 (176,[17])=true := by decide +kernel
theorem cert7_16 : deep 1 (176,[18])=true := by decide +kernel
theorem cert7 : deep 2 (176,[])=true := by
  change ([(352,[]),(704,[]),(1584,[]),(2992,[]),(4400,[]),(10384,[]),(11792,[]),(30976,[]),(39776,[]),(101728,[]),(110528,[]),(235840,[]),(330176,[]),(787072,[]),(1008128,[]),(176,[17]),(176,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert7_0,cert7_1,cert7_2,cert7_3,cert7_4,cert7_5,cert7_6,cert7_7,cert7_8,cert7_9,cert7_10,cert7_11,cert7_12,cert7_13,cert7_14,cert7_15,cert7_16,Bool.and_self]
theorem two7 : deep 1 (176,[])=true := by decide +kernel
end Barker065026
