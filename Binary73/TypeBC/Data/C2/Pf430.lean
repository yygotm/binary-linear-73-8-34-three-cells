import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared0
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut430
def start0 : List Nat := ents.getD 430 []
def cert0 : Tree d := (.s [Shared0.p10, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_26, AllArcs.a19_2] 1 0x4000000 (.h [] 431) (.h [] 435))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 430 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 430 start0 tree0 = true := Prepared.sound d ents 430 cert0 _ fast0

end RestCut430

def pf430 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 26), (0, 19, 2)] 1 67108864 (.h [] 431) (.h [] 435))
theorem run430 : run d ents 430 (ents.getD 430 []) pf430 = true := RestCut430.ok0
#print axioms run430
end Binary73.TypeBC.Data.C2
