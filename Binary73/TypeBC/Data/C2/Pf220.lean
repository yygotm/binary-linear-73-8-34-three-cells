import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared0
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut220
def start0 : List Nat := ents.getD 220 []
def cert0 : Tree d := (.s [Shared0.p10, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_26, AllArcs.a19_2] 1 0x4000000 (.e [AllArcs.a1_21, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a21_2, AllArcs.a24_2, AllArcs.a25_2] 2) (.h [] 221))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 220 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 220 start0 tree0 = true := Prepared.sound d ents 220 cert0 _ fast0

end RestCut220

def pf220 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 19, 2)] 1 67108864 (.e [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 21, 2), (0, 24, 2), (0, 25, 2)] 2) (.h [] 221))
theorem run220 : run d ents 220 (ents.getD 220 []) pf220 = true := RestCut220.ok0
#print axioms run220
end Binary73.TypeBC.Data.C2
