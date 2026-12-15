import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR5
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut314
def start0 : List Nat := ents.getD 314 []
def cert0 : Tree d := (.s [SharedR5.p20, SharedR6.p27, AllArcs.a2_15, AllArcs.a2_16, AllArcs.a2_17, AllArcs.a2_18, AllArcs.a2_19, AllArcs.a2_20, AllArcs.a2_21, AllArcs.a2_23, AllArcs.a2_24, AllArcs.a2_25, AllArcs.a2_27, AllArcs.a2_28, AllArcs.a15_3] 2 0x200000000000000 (.h [] 315) (.h [] 316))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 314 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 314 start0 tree0 = true := Prepared.sound d ents 314 cert0 _ fast0

end RestCut314

def pf314 : Pf := (.s [(1, 2, 4), (1, 2, 5), (0, 2, 15), (0, 2, 16), (0, 2, 17), (0, 2, 18), (0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 23), (0, 2, 24), (0, 2, 25), (0, 2, 27), (0, 2, 28), (0, 15, 3)] 2 144115188075855872 (.h [] 315) (.h [] 316))
theorem run314 : run d ents 314 (ents.getD 314 []) pf314 = true := RestCut314.ok0
#print axioms run314
end Binary73.TypeBC.Data.C2
