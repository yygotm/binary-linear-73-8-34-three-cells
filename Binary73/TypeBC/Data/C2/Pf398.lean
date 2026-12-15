import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut398
def start0 : List Nat := ents.getD 398 []
def cert0 : Tree d := (.s [SharedR6.p6, AllArcs.a2_15, AllArcs.a2_18] 2 0x10002000400000000000000000000 (.h [] 399) (.h [] 414))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 398 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 398 start0 tree0 = true := Prepared.sound d ents 398 cert0 _ fast0

end RestCut398

def pf398 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18)] 2 5192455319695559435664200115945472 (.h [] 399) (.h [] 414))
theorem run398 : run d ents 398 (ents.getD 398 []) pf398 = true := RestCut398.ok0
#print axioms run398
end Binary73.TypeBC.Data.C2
