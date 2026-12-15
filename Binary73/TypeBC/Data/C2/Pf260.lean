import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR2
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut260
def start0 : List Nat := ents.getD 260 []
def cert0 : Tree d := (.s [AllArcs.a1_22, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a1_26, AllArcs.a1_27, AllArcs.a22_2, AllArcs.a26_2, AllArcs.a2_19, AllArcs.a2_21, AllArcs.a2_25, AllArcs.a2_26, AllArcs.a19_1, AllArcs.a26_1, SharedR2.p16, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_25, AllArcs.a1_27, AllArcs.a1_28, AllArcs.a23_2] 2 0x8000000000008000008000008 (.h [] 261) (.h [] 263))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 260 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 260 start0 tree0 = true := Prepared.sound d ents 260 cert0 _ fast0

end RestCut260

def pf260 : Pf := (.s [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 26), (0, 1, 27), (0, 22, 2), (0, 26, 2), (0, 2, 19), (0, 2, 21), (0, 2, 25), (0, 2, 26), (0, 19, 1), (0, 26, 1), (1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 25), (0, 1, 27), (0, 1, 28), (0, 23, 2)] 2 633825300114116952548299505672 (.h [] 261) (.h [] 263))
theorem run260 : run d ents 260 (ents.getD 260 []) pf260 = true := RestCut260.ok0
#print axioms run260
end Binary73.TypeBC.Data.C2
