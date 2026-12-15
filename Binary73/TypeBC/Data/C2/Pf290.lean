import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR1
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR2
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR3
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR4
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut290
def start0 : List Nat := ents.getD 290 []
def cert0 : Tree d := (.s [SharedR1.p32, SharedR2.p13, SharedR3.p3, SharedR3.p22, SharedR4.p3, SharedR4.p22, AllArcs.a1_15, AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_26, AllArcs.a15_2, AllArcs.a15_4, AllArcs.a15_7, AllArcs.a15_8, AllArcs.a15_10, AllArcs.a15_12, AllArcs.a15_13, AllArcs.a15_14, AllArcs.a21_2, AllArcs.a2_18, AllArcs.a2_22, AllArcs.a2_25, AllArcs.a2_26] 1 0x8000010000000000000000000000000000000000000000000000 (.e [AllArcs.a1_16, AllArcs.a1_17, AllArcs.a1_20, AllArcs.a1_24, AllArcs.a16_2, AllArcs.a17_2, AllArcs.a20_2, AllArcs.a24_2] 2) (.h [] 291))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 290 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 290 start0 tree0 = true := Prepared.sound d ents 290 cert0 _ fast0

end RestCut290

def pf290 : Pf := (.s [(1, 1, 3), (1, 1, 4), (1, 1, 7), (1, 1, 8), (1, 1, 9), (1, 1, 11), (0, 1, 15), (0, 1, 21), (0, 1, 23), (0, 1, 26), (0, 15, 2), (0, 15, 4), (0, 15, 7), (0, 15, 8), (0, 15, 10), (0, 15, 12), (0, 15, 13), (0, 15, 14), (0, 21, 2), (0, 2, 18), (0, 2, 22), (0, 2, 25), (0, 2, 26)] 1 205688094185079409123592881553221247527788921104023437856210944 (.e [(0, 1, 16), (0, 1, 17), (0, 1, 20), (0, 1, 24), (0, 16, 2), (0, 17, 2), (0, 20, 2), (0, 24, 2)] 2) (.h [] 291))
theorem run290 : run d ents 290 (ents.getD 290 []) pf290 = true := RestCut290.ok0
#print axioms run290
end Binary73.TypeBC.Data.C2
