import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut182
def start0 : List Nat := ents.getD 182 []
def cert0 : Tree d := (.s [SharedR0.p1, AllArcs.a0_15, AllArcs.a0_18, AllArcs.a0_22, AllArcs.a0_26] 0 0x1 (.h [] 183) (.h [] 226))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 182 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 182 start0 tree0 = true := Prepared.sound d ents 182 cert0 _ fast0

end RestCut182

def pf182 : Pf := (.s [(1, 0, 1), (0, 0, 15), (0, 0, 18), (0, 0, 22), (0, 0, 26)] 0 1 (.h [] 183) (.h [] 226))
theorem run182 : run d ents 182 (ents.getD 182 []) pf182 = true := RestCut182.ok0
#print axioms run182
end Binary73.TypeBC.Data.C2
