import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared0
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut142
def start0 : List Nat := ents.getD 142 []
def cert0 : Tree d := (.s [Shared0.p10, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_26, AllArcs.a17_2, SharedR6.p5, AllArcs.a2_15] 1 0x4000000 (.e [AllArcs.a1_21, AllArcs.a1_23, AllArcs.a21_2, AllArcs.a23_2] 2) (.h [] 143))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 142 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 142 start0 tree0 = true := Prepared.sound d ents 142 cert0 _ fast0

end RestCut142

def pf142 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 17, 2), (1, 2, 4), (0, 2, 15)] 1 67108864 (.e [(0, 1, 21), (0, 1, 23), (0, 21, 2), (0, 23, 2)] 2) (.h [] 143))
theorem run142 : run d ents 142 (ents.getD 142 []) pf142 = true := RestCut142.ok0
#print axioms run142
end Binary73.TypeBC.Data.C2
