import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut332
def start0 : List Nat := ents.getD 332 []
def cert0 : Tree d := (.s [SharedR5.p9, SharedR6.p21, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_21, AllArcs.a2_23, AllArcs.a2_25, AllArcs.a2_27, AllArcs.a15_3] 2 0x200 (.h [] 333) (.h [] 334))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 332 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 332 start0 tree0 = true := Prepared.sound d ents 332 cert0 _ fast0

end RestCut332

def pf332 : Pf := (.s [(1, 2, 4), (1, 2, 5), (0, 2, 15), (0, 2, 18), (0, 2, 21), (0, 2, 23), (0, 2, 25), (0, 2, 27), (0, 15, 3)] 2 512 (.h [] 333) (.h [] 334))
theorem run332 : run d ents 332 (ents.getD 332 []) pf332 = true := RestCut332.ok0
#print axioms run332
end Binary73.TypeBC.Data.C2
