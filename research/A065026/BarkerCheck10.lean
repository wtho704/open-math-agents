import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert10_0 : deep 1 (1256,[])=true := by decide +kernel
theorem cert10_1 : deep 1 (2512,[])=true := by decide +kernel
theorem cert10_2 : deep 1 (5652,[])=true := by decide +kernel
theorem cert10_3 : deep 1 (10676,[])=true := by decide +kernel
theorem cert10_4 : deep 1 (15700,[])=true := by decide +kernel
theorem cert10_5 : deep 1 (37052,[])=true := by decide +kernel
theorem cert10_6 : deep 1 (42076,[])=true := by decide +kernel
theorem cert10_7 : deep 1 (110528,[])=true := by decide +kernel
theorem cert10_8 : deep 1 (141928,[])=true := by decide +kernel
theorem cert10_9 : deep 1 (362984,[])=true := by decide +kernel
theorem cert10_10 : deep 1 (394384,[])=true := by decide +kernel
theorem cert10_11 : deep 1 (841520,[])=true := by decide +kernel
theorem cert10_12 : deep 1 (1178128,[])=true := by decide +kernel
theorem cert10_13 : deep 1 (2808416,[])=true := by decide +kernel
theorem cert10_14 : deep 1 (3597184,[])=true := by decide +kernel
theorem cert10_15 : deep 1 (628,[17])=true := by decide +kernel
theorem cert10_16 : deep 1 (628,[18])=true := by decide +kernel
theorem cert10 : deep 2 (628,[])=true := by
  change ([(1256,[]),(2512,[]),(5652,[]),(10676,[]),(15700,[]),(37052,[]),(42076,[]),(110528,[]),(141928,[]),(362984,[]),(394384,[]),(841520,[]),(1178128,[]),(2808416,[]),(3597184,[]),(628,[17]),(628,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert10_0,cert10_1,cert10_2,cert10_3,cert10_4,cert10_5,cert10_6,cert10_7,cert10_8,cert10_9,cert10_10,cert10_11,cert10_12,cert10_13,cert10_14,cert10_15,cert10_16,Bool.and_self]
theorem two10 : deep 1 (628,[])=true := by decide +kernel
end Barker065026
