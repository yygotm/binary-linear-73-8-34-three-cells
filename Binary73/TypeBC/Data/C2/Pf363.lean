import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut363
def start0 : List Nat := ents.getD 363 []
def cert0 : Tree d := (.s [SharedR5.p18, AllArcs.a2_15, AllArcs.a2_16, AllArcs.a2_18, AllArcs.a2_19, AllArcs.a2_21, AllArcs.a2_22, AllArcs.a2_23, AllArcs.a2_24, AllArcs.a2_25, AllArcs.a2_26, AllArcs.a2_27, AllArcs.a2_28] 2 0x100000000000000 (.h [] 364) (.h [] 366))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 363 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 363 start0 tree0 = true := Prepared.sound d ents 363 cert0 _ fast0

end RestCut363

def pf363 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 16), (0, 2, 18), (0, 2, 19), (0, 2, 21), (0, 2, 22), (0, 2, 23), (0, 2, 24), (0, 2, 25), (0, 2, 26), (0, 2, 27), (0, 2, 28)] 2 72057594037927936 (.h [] 364) (.h [] 366))
theorem run363 : run d ents 363 (ents.getD 363 []) pf363 = true := RestCut363.ok0
#print axioms run363
end Binary73.TypeBC.Data.C2
