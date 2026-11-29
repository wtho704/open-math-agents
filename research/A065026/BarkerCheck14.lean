import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert14_0 : deep 1 (11456,[])=true := by decide +kernel
theorem cert14_1 : deep 1 (22912,[])=true := by decide +kernel
theorem cert14_2 : deep 1 (51552,[])=true := by decide +kernel
theorem cert14_3 : deep 1 (97376,[])=true := by decide +kernel
theorem cert14_4 : deep 1 (143200,[])=true := by decide +kernel
theorem cert14_5 : deep 1 (337952,[])=true := by decide +kernel
theorem cert14_6 : deep 1 (383776,[])=true := by decide +kernel
theorem cert14_7 : deep 1 (1008128,[])=true := by decide +kernel
theorem cert14_8 : deep 1 (1294528,[])=true := by decide +kernel
theorem cert14_9 : deep 1 (3310784,[])=true := by decide +kernel
theorem cert14_10 : deep 1 (3597184,[])=true := by decide +kernel
theorem cert14_11 : deep 1 (7675520,[])=true := by decide +kernel
theorem cert14_12 : deep 1 (10745728,[])=true := by decide +kernel
theorem cert14_13 : deep 1 (25615616,[])=true := by decide +kernel
theorem cert14_14 : deep 1 (32809984,[])=true := by decide +kernel
theorem cert14_15 : deep 1 (5728,[17])=true := by decide +kernel
theorem cert14_16 : deep 1 (5728,[18])=true := by decide +kernel
theorem cert14 : deep 2 (5728,[])=true := by
  change ([(11456,[]),(22912,[]),(51552,[]),(97376,[]),(143200,[]),(337952,[]),(383776,[]),(1008128,[]),(1294528,[]),(3310784,[]),(3597184,[]),(7675520,[]),(10745728,[]),(25615616,[]),(32809984,[]),(5728,[17]),(5728,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert14_0,cert14_1,cert14_2,cert14_3,cert14_4,cert14_5,cert14_6,cert14_7,cert14_8,cert14_9,cert14_10,cert14_11,cert14_12,cert14_13,cert14_14,cert14_15,cert14_16,Bool.and_self]
theorem two14 : deep 1 (5728,[])=true := by decide +kernel
end Barker065026
