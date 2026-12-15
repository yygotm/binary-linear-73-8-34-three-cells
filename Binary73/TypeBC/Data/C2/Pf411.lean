import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared2
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut411
def start0 : List Nat := ents.getD 411 []
def cert0 : Tree d := (.s [Shared2.p39, AllArcs.a4_15, AllArcs.a4_21, AllArcs.a4_23, AllArcs.a4_26, AllArcs.a15_5, AllArcs.a21_3, AllArcs.a21_5, AllArcs.a21_6, AllArcs.a5_22, AllArcs.a3_25, AllArcs.a6_19, AllArcs.a6_25, AllArcs.a25_3, AllArcs.a3_19] 4 0x8000010000000000000000000000000000000000000000000000 (.e [AllArcs.a4_16, AllArcs.a4_17, AllArcs.a4_20, AllArcs.a4_24, AllArcs.a4_25, AllArcs.a16_5, AllArcs.a17_5, AllArcs.a20_5, AllArcs.a24_5, AllArcs.a25_5] 5) (.h [] 412))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 411 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 411 start0 tree0 = true := Prepared.sound d ents 411 cert0 _ fast0

end RestCut411

def pf411 : Pf := (.s [(1, 4, 3), (0, 4, 15), (0, 4, 21), (0, 4, 23), (0, 4, 26), (0, 15, 5), (0, 21, 3), (0, 21, 5), (0, 21, 6), (0, 5, 22), (0, 3, 25), (0, 6, 19), (0, 6, 25), (0, 25, 3), (0, 3, 19)] 4 205688094185079409123592881553221247527788921104023437856210944 (.e [(0, 4, 16), (0, 4, 17), (0, 4, 20), (0, 4, 24), (0, 4, 25), (0, 16, 5), (0, 17, 5), (0, 20, 5), (0, 24, 5), (0, 25, 5)] 5) (.h [] 412))
theorem run411 : run d ents 411 (ents.getD 411 []) pf411 = true := RestCut411.ok0
#print axioms run411
end Binary73.TypeBC.Data.C2
