import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared4
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut410
def start0 : List Nat := ents.getD 410 []
def cert0 : Tree d := (.s [AllArcs.a4_21, AllArcs.a21_5] 4 0x50000000000040000050000040 (.e [Shared4.p6, AllArcs.a4_25, AllArcs.a4_26, AllArcs.a25_6, AllArcs.a26_6] 6) (.h [] 411))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 410 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 410 start0 tree0 = true := Prepared.sound d ents 410 cert0 _ fast0

end RestCut410

def pf410 : Pf := (.s [(0, 4, 21), (0, 21, 5)] 4 6338253001141165021883367686208 (.e [(1, 4, 6), (0, 4, 25), (0, 4, 26), (0, 25, 6), (0, 26, 6)] 6) (.h [] 411))
theorem run410 : run d ents 410 (ents.getD 410 []) pf410 = true := RestCut410.ok0
#print axioms run410
end Binary73.TypeBC.Data.C2
