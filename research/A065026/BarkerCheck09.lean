import BarkerDeep
namespace Barker065026
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
theorem cert9_0 : deep 1 (1156,[])=true := by decide +kernel
theorem cert9_1 : deep 1 (2312,[])=true := by decide +kernel
theorem cert9_2 : deep 1 (5202,[])=true := by decide +kernel
theorem cert9_3 : deep 1 (9826,[])=true := by decide +kernel
theorem cert9_4 : deep 1 (14450,[])=true := by decide +kernel
theorem cert9_5 : deep 1 (34102,[])=true := by decide +kernel
theorem cert9_6 : deep 1 (38726,[])=true := by decide +kernel
theorem cert9_7 : deep 1 (101728,[])=true := by decide +kernel
theorem cert9_8 : deep 1 (130628,[])=true := by decide +kernel
theorem cert9_9 : deep 1 (334084,[])=true := by decide +kernel
theorem cert9_10 : deep 1 (362984,[])=true := by decide +kernel
theorem cert9_11 : deep 1 (774520,[])=true := by decide +kernel
theorem cert9_12 : deep 1 (1084328,[])=true := by decide +kernel
theorem cert9_13 : deep 1 (2584816,[])=true := by decide +kernel
theorem cert9_14 : deep 1 (3310784,[])=true := by decide +kernel
theorem cert9_15 : deep 1 (578,[17])=true := by decide +kernel
theorem cert9_16 : deep 1 (578,[18])=true := by decide +kernel
theorem cert9 : deep 2 (578,[])=true := by
  change ([(1156,[]),(2312,[]),(5202,[]),(9826,[]),(14450,[]),(34102,[]),(38726,[]),(101728,[]),(130628,[]),(334084,[]),(362984,[]),(774520,[]),(1084328,[]),(2584816,[]),(3310784,[]),(578,[17]),(578,[18])]).all (deep 1)=true
  simp only [List.all_cons,List.all_nil,cert9_0,cert9_1,cert9_2,cert9_3,cert9_4,cert9_5,cert9_6,cert9_7,cert9_8,cert9_9,cert9_10,cert9_11,cert9_12,cert9_13,cert9_14,cert9_15,cert9_16,Bool.and_self]
theorem two9 : deep 1 (578,[])=true := by decide +kernel
end Barker065026
