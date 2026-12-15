import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut384
def start0 : List Nat := ents.getD 384 []
def cert0 : Tree d := (.s [SharedR5.p22, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_23, AllArcs.a2_27] 2 0x2000400 (.h [] 385) (.h [] 386))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 384 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 384 start0 tree0 = true := Prepared.sound d ents 384 cert0 _ fast0

end RestCut384

def pf384 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18), (0, 2, 23), (0, 2, 27)] 2 33555456 (.h [] 385) (.h [] 386))
theorem run384 : run d ents 384 (ents.getD 384 []) pf384 = true := RestCut384.ok0
#print axioms run384
end Binary73.TypeBC.Data.C2
