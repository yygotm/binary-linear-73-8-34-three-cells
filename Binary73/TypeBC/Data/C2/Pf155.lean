import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR0
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut155
def start0 : List Nat := ents.getD 155 []
def cert0 : Tree d := (.s [SharedR0.p4, SharedR0.p16, SharedR0.p23, SharedR0.p29, SharedR1.p0, SharedR1.p3, SharedR1.p6, SharedR1.p10, AllArcs.a0_15, AllArcs.a0_17, AllArcs.a0_18, AllArcs.a0_20, AllArcs.a0_21, AllArcs.a0_22, AllArcs.a0_23, AllArcs.a0_24, AllArcs.a0_25, AllArcs.a0_26, AllArcs.a0_27, AllArcs.a0_28] 0 0x10000002 (.h [] 156) (.h [] 176))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 155 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 155 start0 tree0 = true := Prepared.sound d ents 155 cert0 _ fast0

end RestCut155

def pf155 : Pf := (.s [(1, 0, 1), (1, 0, 3), (1, 0, 4), (1, 0, 5), (1, 0, 7), (1, 0, 8), (1, 0, 9), (1, 0, 11), (0, 0, 15), (0, 0, 17), (0, 0, 18), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24), (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28)] 0 268435458 (.h [] 156) (.h [] 176))
theorem run155 : run d ents 155 (ents.getD 155 []) pf155 = true := RestCut155.ok0
#print axioms run155
end Binary73.TypeBC.Data.C2
