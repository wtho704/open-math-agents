import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert4_0 : deep 1 (50,[])=true := by decide +kernel
theorem cert4_1 : deep 1 (100,[])=true := by decide +kernel
theorem cert4_2 : deep 1 (225,[])=true := by decide +kernel
theorem cert4_3 : deep 1 (425,[])=true := by decide +kernel
theorem cert4_4 : deep 1 (625,[])=true := by decide +kernel
theorem cert4_5 : deep 1 (1475,[])=true := by decide +kernel
theorem cert4_6 : deep 1 (1675,[])=true := by decide +kernel
theorem cert4_7 : deep 1 (4400,[])=true := by decide +kernel
theorem cert4_8 : deep 1 (5650,[])=true := by decide +kernel
theorem cert4_9 : deep 1 (14450,[])=true := by decide +kernel
theorem cert4_10 : deep 1 (15700,[])=true := by decide +kernel
theorem cert4_11 : deep 1 (33500,[])=true := by decide +kernel
theorem cert4_12 : deep 1 (46900,[])=true := by decide +kernel
theorem cert4_13 : deep 1 (111800,[])=true := by decide +kernel
theorem cert4_14 : deep 1 (143200,[])=true := by decide +kernel
theorem cert4_15 : deep 1 (25,[17])=true := by decide +kernel
theorem cert4_16 : deep 1 (25,[18])=true := by decide +kernel
theorem cert4 : deep 2 (25,[])=true := by
  change ([(50,[]),(100,[]),(225,[]),(425,[]),(625,[]),(1475,[]),(1675,[]),(4400,[]),(5650,[]),(14450,[]),(15700,[]),(33500,[]),(46900,[]),(111800,[]),(143200,[]),(25,[17]),(25,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert4_0,cert4_1,cert4_2,cert4_3,cert4_4,cert4_5,cert4_6,cert4_7,cert4_8,cert4_9,cert4_10,cert4_11,cert4_12,cert4_13,cert4_14,cert4_15,cert4_16,Bool.and_self]
theorem two4 : deep 1 (25,[])=true := by decide +kernel
end Barker065026
