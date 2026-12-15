import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR2
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut375
def start0 : List Nat := ents.getD 375 []
def cert0 : Tree d := (.s [SharedR2.p21, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_26, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a23_2, AllArcs.a2_19, AllArcs.a19_1, AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_25, AllArcs.a1_27] 2 0x200000000000200000000000000 (.h [] 376) (.h [] 379))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 375 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 375 start0 tree0 = true := Prepared.sound d ents 375 cert0 _ fast0

end RestCut375

def pf375 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 26), (0, 1, 28), (0, 21, 2), (0, 23, 2), (0, 2, 19), (0, 19, 1), (0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27)] 2 40564819207303484963082578427904 (.h [] 376) (.h [] 379))
theorem run375 : run d ents 375 (ents.getD 375 []) pf375 = true := RestCut375.ok0
#print axioms run375
end Binary73.TypeBC.Data.C2
