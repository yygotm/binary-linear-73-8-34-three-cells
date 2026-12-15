import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR0
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut449
def start0 : List Nat := ents.getD 449 []
def cert0 : Tree d := (.s [SharedR0.p5, SharedR0.p12, SharedR0.p17, SharedR0.p24, SharedR0.p30, SharedR0.p35, SharedR1.p1, SharedR1.p4, SharedR1.p7, SharedR1.p9, SharedR1.p11, SharedR1.p13, SharedR1.p14, SharedR1.p15, AllArcs.a0_18, AllArcs.a0_22, AllArcs.a0_26] 0 0x40 (.h [] 450) (.h [] 451))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 449 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 449 start0 tree0 = true := Prepared.sound d ents 449 cert0 _ fast0

end RestCut449

def pf449 : Pf := (.s [(1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 5), (1, 0, 6), (1, 0, 7), (1, 0, 8), (1, 0, 9), (1, 0, 10), (1, 0, 11), (1, 0, 12), (1, 0, 13), (1, 0, 14), (0, 0, 18), (0, 0, 22), (0, 0, 26)] 0 64 (.h [] 450) (.h [] 451))
theorem run449 : run d ents 449 (ents.getD 449 []) pf449 = true := RestCut449.ok0
#print axioms run449
end Binary73.TypeBC.Data.C2
