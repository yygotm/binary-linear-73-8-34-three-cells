import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared0
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut382
def start0 : List Nat := ents.getD 382 []
def cert0 : Tree d := (.s [Shared0.p9, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_26, AllArcs.a19_2] 1 0x1 (.h [] 383) (.h [] 388))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 382 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 382 start0 tree0 = true := Prepared.sound d ents 382 cert0 _ fast0

end RestCut382

def pf382 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 19, 2)] 1 1 (.h [] 383) (.h [] 388))
theorem run382 : run d ents 382 (ents.getD 382 []) pf382 = true := RestCut382.ok0
#print axioms run382
end Binary73.TypeBC.Data.C2
