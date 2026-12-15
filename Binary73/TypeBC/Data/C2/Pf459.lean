import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut459
def start0 : List Nat := ents.getD 459 []
def cert0 : Tree d := (.s [SharedR0.p8, SharedR0.p19, AllArcs.a0_15, AllArcs.a0_16, AllArcs.a0_18, AllArcs.a0_19, AllArcs.a0_21, AllArcs.a0_22, AllArcs.a0_23, AllArcs.a0_24, AllArcs.a0_25, AllArcs.a0_26, AllArcs.a0_27, AllArcs.a0_28] 1 0xa140cca00132a141320140cca1410000660000990000990000660000 (.h [] 460) (.h [] 468))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 459 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 459 start0 tree0 = true := Prepared.sound d ents 459 cert0 _ fast0

end RestCut459

def pf459 : Pf := (.s [(1, 0, 1), (1, 0, 3), (0, 0, 15), (0, 0, 16), (0, 0, 18), (0, 0, 19), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24), (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28)] 1 16981935851281522160678043003509108473037978616365846177293093175296 (.h [] 460) (.h [] 468))
theorem run459 : run d ents 459 (ents.getD 459 []) pf459 = true := RestCut459.ok0
#print axioms run459
end Binary73.TypeBC.Data.C2
