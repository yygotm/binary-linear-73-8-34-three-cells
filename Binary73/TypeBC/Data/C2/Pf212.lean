import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut212
def start0 : List Nat := ents.getD 212 []
def cert0 : Tree d := (.s [SharedR5.p22, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_23, AllArcs.a2_27] 2 0x2000400 (.h [] 213) (.h [] 214))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 212 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 212 start0 tree0 = true := Prepared.sound d ents 212 cert0 _ fast0

end RestCut212

def pf212 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18), (0, 2, 23), (0, 2, 27)] 2 33555456 (.h [] 213) (.h [] 214))
theorem run212 : run d ents 212 (ents.getD 212 []) pf212 = true := RestCut212.ok0
#print axioms run212
end Binary73.TypeBC.Data.C2
