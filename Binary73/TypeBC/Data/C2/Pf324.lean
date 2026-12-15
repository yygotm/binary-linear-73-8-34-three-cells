import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut324
def start0 : List Nat := ents.getD 324 []
def cert0 : Tree d := (.s [SharedR5.p27, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_23, AllArcs.a2_27] 2 0x400 (.h [] 325) (.h [] 327))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 324 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 324 start0 tree0 = true := Prepared.sound d ents 324 cert0 _ fast0

end RestCut324

def pf324 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18), (0, 2, 23), (0, 2, 27)] 2 1024 (.h [] 325) (.h [] 327))
theorem run324 : run d ents 324 (ents.getD 324 []) pf324 = true := RestCut324.ok0
#print axioms run324
end Binary73.TypeBC.Data.C2
