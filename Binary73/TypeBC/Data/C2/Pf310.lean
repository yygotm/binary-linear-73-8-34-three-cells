import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR2
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut310
def start0 : List Nat := ents.getD 310 []
def cert0 : Tree d := (.s [SharedR2.p24, AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_26, AllArcs.a1_28, AllArcs.a17_2, AllArcs.a19_2, AllArcs.a21_2] 1 0x400000000 (.h [] 311) (.s [AllArcs.a1_17, AllArcs.a17_2, AllArcs.a2_21, AllArcs.a2_24, AllArcs.a2_25, AllArcs.a2_28] 1 0x2000000000 (.e [AllArcs.a1_24, AllArcs.a1_25, AllArcs.a24_2, AllArcs.a25_2] 2) (.e [AllArcs.a1_21, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a28_2] 2)))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 310 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 310 start0 tree0 = true := Prepared.sound d ents 310 cert0 _ fast0

end RestCut310

def pf310 : Pf := (.s [(1, 1, 6), (0, 1, 15), (0, 1, 17), (0, 1, 19), (0, 1, 21), (0, 1, 23), (0, 1, 26), (0, 1, 28), (0, 17, 2), (0, 19, 2), (0, 21, 2)] 1 17179869184 (.h [] 311) (.s [(0, 1, 17), (0, 17, 2), (0, 2, 21), (0, 2, 24), (0, 2, 25), (0, 2, 28)] 1 137438953472 (.e [(0, 1, 24), (0, 1, 25), (0, 24, 2), (0, 25, 2)] 2) (.e [(0, 1, 21), (0, 1, 28), (0, 21, 2), (0, 28, 2)] 2)))
theorem run310 : run d ents 310 (ents.getD 310 []) pf310 = true := RestCut310.ok0
#print axioms run310
end Binary73.TypeBC.Data.C2
