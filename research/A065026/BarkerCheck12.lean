import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert12_0 : deep 1 (3752,[])=true := by decide +kernel
theorem cert12_1 : deep 1 (7504,[])=true := by decide +kernel
theorem cert12_2 : deep 1 (16884,[])=true := by decide +kernel
theorem cert12_3 : deep 1 (31892,[])=true := by decide +kernel
theorem cert12_4 : deep 1 (46900,[])=true := by decide +kernel
theorem cert12_5 : deep 1 (110684,[])=true := by decide +kernel
theorem cert12_6 : deep 1 (125692,[])=true := by decide +kernel
theorem cert12_7 : deep 1 (330176,[])=true := by decide +kernel
theorem cert12_8 : deep 1 (423976,[])=true := by decide +kernel
theorem cert12_9 : deep 1 (1084328,[])=true := by decide +kernel
theorem cert12_10 : deep 1 (1178128,[])=true := by decide +kernel
theorem cert12_11 : deep 1 (2513840,[])=true := by decide +kernel
theorem cert12_12 : deep 1 (3519376,[])=true := by decide +kernel
theorem cert12_13 : deep 1 (8389472,[])=true := by decide +kernel
theorem cert12_14 : deep 1 (10745728,[])=true := by decide +kernel
theorem cert12_15 : deep 1 (1876,[17])=true := by decide +kernel
theorem cert12_16 : deep 1 (1876,[18])=true := by decide +kernel
theorem cert12 : deep 2 (1876,[])=true := by
  change ([(3752,[]),(7504,[]),(16884,[]),(31892,[]),(46900,[]),(110684,[]),(125692,[]),(330176,[]),(423976,[]),(1084328,[]),(1178128,[]),(2513840,[]),(3519376,[]),(8389472,[]),(10745728,[]),(1876,[17]),(1876,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert12_0,cert12_1,cert12_2,cert12_3,cert12_4,cert12_5,cert12_6,cert12_7,cert12_8,cert12_9,cert12_10,cert12_11,cert12_12,cert12_13,cert12_14,cert12_15,cert12_16,Bool.and_self]
theorem two12 : deep 1 (1876,[])=true := by decide +kernel
end Barker065026
