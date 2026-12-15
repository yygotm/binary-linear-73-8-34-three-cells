import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared0
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut135
def start0 : List Nat := ents.getD 135 []
def cert0 : Tree d := (.s [Shared0.p9, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_26, AllArcs.a17_2] 1 0x1 (.e [AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_24, AllArcs.a21_2, AllArcs.a23_2, AllArcs.a24_2] 2) (.h [] 136))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 135 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 135 start0 tree0 = true := Prepared.sound d ents 135 cert0 _ fast0

end RestCut135

def pf135 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 17, 2)] 1 1 (.e [(0, 1, 21), (0, 1, 23), (0, 1, 24), (0, 21, 2), (0, 23, 2), (0, 24, 2)] 2) (.h [] 136))
theorem run135 : run d ents 135 (ents.getD 135 []) pf135 = true := RestCut135.ok0
#print axioms run135
end Binary73.TypeBC.Data.C2
