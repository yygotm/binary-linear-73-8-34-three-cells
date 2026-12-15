import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR2
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut191
def start0 : List Nat := ents.getD 191 []
def cert0 : Tree d := (.s [SharedR2.p20, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_26, AllArcs.a17_2, AllArcs.a19_2] 1 0x4 (.h [] 192) (.h [] 193))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 191 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 191 start0 tree0 = true := Prepared.sound d ents 191 cert0 _ fast0

end RestCut191

def pf191 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 17, 2), (0, 19, 2)] 1 4 (.h [] 192) (.h [] 193))
theorem run191 : run d ents 191 (ents.getD 191 []) pf191 = true := RestCut191.ok0
#print axioms run191
end Binary73.TypeBC.Data.C2
