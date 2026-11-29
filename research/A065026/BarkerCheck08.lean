import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert8_0 : deep 1 (452,[])=true := by decide +kernel
theorem cert8_1 : deep 1 (904,[])=true := by decide +kernel
theorem cert8_2 : deep 1 (2034,[])=true := by decide +kernel
theorem cert8_3 : deep 1 (3842,[])=true := by decide +kernel
theorem cert8_4 : deep 1 (5650,[])=true := by decide +kernel
theorem cert8_5 : deep 1 (13334,[])=true := by decide +kernel
theorem cert8_6 : deep 1 (15142,[])=true := by decide +kernel
theorem cert8_7 : deep 1 (39776,[])=true := by decide +kernel
theorem cert8_8 : deep 1 (51076,[])=true := by decide +kernel
theorem cert8_9 : deep 1 (130628,[])=true := by decide +kernel
theorem cert8_10 : deep 1 (141928,[])=true := by decide +kernel
theorem cert8_11 : deep 1 (302840,[])=true := by decide +kernel
theorem cert8_12 : deep 1 (423976,[])=true := by decide +kernel
theorem cert8_13 : deep 1 (1010672,[])=true := by decide +kernel
theorem cert8_14 : deep 1 (1294528,[])=true := by decide +kernel
theorem cert8_15 : deep 1 (226,[17])=true := by decide +kernel
theorem cert8_16 : deep 1 (226,[18])=true := by decide +kernel
theorem cert8 : deep 2 (226,[])=true := by
  change ([(452,[]),(904,[]),(2034,[]),(3842,[]),(5650,[]),(13334,[]),(15142,[]),(39776,[]),(51076,[]),(130628,[]),(141928,[]),(302840,[]),(423976,[]),(1010672,[]),(1294528,[]),(226,[17]),(226,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert8_0,cert8_1,cert8_2,cert8_3,cert8_4,cert8_5,cert8_6,cert8_7,cert8_8,cert8_9,cert8_10,cert8_11,cert8_12,cert8_13,cert8_14,cert8_15,cert8_16,Bool.and_self]
theorem two8 : deep 1 (226,[])=true := by decide +kernel
end Barker065026
