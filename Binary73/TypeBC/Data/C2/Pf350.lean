import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut350
def start0 : List Nat := ents.getD 350 []
def cert0 : Tree d := (.s [SharedR5.p11, SharedR6.p23, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_21, AllArcs.a2_22, AllArcs.a2_25, AllArcs.a2_26, AllArcs.a15_3] 2 0x1000000000000000000 (.h [] 351) (.h [] 353))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 350 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 350 start0 tree0 = true := Prepared.sound d ents 350 cert0 _ fast0

end RestCut350

def pf350 : Pf := (.s [(1, 2, 4), (1, 2, 5), (0, 2, 15), (0, 2, 18), (0, 2, 21), (0, 2, 22), (0, 2, 25), (0, 2, 26), (0, 15, 3)] 2 4722366482869645213696 (.h [] 351) (.h [] 353))
theorem run350 : run d ents 350 (ents.getD 350 []) pf350 = true := RestCut350.ok0
#print axioms run350
end Binary73.TypeBC.Data.C2
