import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut420
def start0 : List Nat := ents.getD 420 []
def cert0 : Tree d := (.s [SharedR5.p32, SharedR6.p30, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_21, AllArcs.a2_25, AllArcs.a15_3] 2 0x200000802040000000000000000 (.h [] 421) (.h [] 426))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 420 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 420 start0 tree0 = true := Prepared.sound d ents 420 cert0 _ fast0

end RestCut420

def pf420 : Pf := (.s [(1, 2, 4), (1, 2, 5), (0, 2, 15), (0, 2, 18), (0, 2, 21), (0, 2, 25), (0, 15, 3)] 2 40564828888228417706962028855296 (.h [] 421) (.h [] 426))
theorem run420 : run d ents 420 (ents.getD 420 []) pf420 = true := RestCut420.ok0
#print axioms run420
end Binary73.TypeBC.Data.C2
