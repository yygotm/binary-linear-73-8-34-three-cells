import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut437
def start0 : List Nat := ents.getD 437 []
def cert0 : Tree d := (.s [SharedR5.p14, AllArcs.a2_15, AllArcs.a2_17, AllArcs.a2_18, AllArcs.a2_20] 2 0x100 (.h [] 438) (.h [] 440))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 437 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 437 start0 tree0 = true := Prepared.sound d ents 437 cert0 _ fast0

end RestCut437

def pf437 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 17), (0, 2, 18), (0, 2, 20)] 2 256 (.h [] 438) (.h [] 440))
theorem run437 : run d ents 437 (ents.getD 437 []) pf437 = true := RestCut437.ok0
#print axioms run437
end Binary73.TypeBC.Data.C2
