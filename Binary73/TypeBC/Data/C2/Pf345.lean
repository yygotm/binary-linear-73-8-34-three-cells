import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.C2Shared2
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut345
def start0 : List Nat := ents.getD 345 []
def cert0 : Tree d := (.s [AllArcs.a4_16, AllArcs.a4_20, AllArcs.a4_24, AllArcs.a4_27, AllArcs.a16_3, AllArcs.a20_6, AllArcs.a24_6, AllArcs.a27_3] 4 0x2000000000000900000240008000100000000000008000002000400 (.h [] 346) (.s [AllArcs.a4_17, AllArcs.a4_24, AllArcs.a24_3, AllArcs.a24_5, AllArcs.a24_6, AllArcs.a3_20, AllArcs.a3_25, AllArcs.a20_5, AllArcs.a5_25] 4 0x240008000000000000000000000000000000000100000000000008 (.e [AllArcs.a4_25, AllArcs.a25_3, AllArcs.a25_5, AllArcs.a25_6, AllArcs.a3_17, AllArcs.a3_20, AllArcs.a3_21, AllArcs.a3_28, AllArcs.a6_21, AllArcs.a17_6, AllArcs.a20_5, AllArcs.a20_6, AllArcs.a21_4, AllArcs.a21_5, AllArcs.a28_5, AllArcs.a6_18, AllArcs.a6_22, AllArcs.a6_27, AllArcs.a6_28, AllArcs.a5_28, AllArcs.a4_15, AllArcs.a4_23, AllArcs.a4_28, AllArcs.a18_5, AllArcs.a27_5, AllArcs.a28_4, AllArcs.a15_5, AllArcs.a5_22, AllArcs.a5_23, AllArcs.a22_4, AllArcs.a23_4] 4) (.s [AllArcs.a4_19, AllArcs.a4_25, AllArcs.a19_3, AllArcs.a25_5, AllArcs.a25_6] 4 0x2000000000000100000000000000000000000000000 (.e [Shared2.p30, AllArcs.a4_21, AllArcs.a4_23, AllArcs.a4_28, AllArcs.a21_3, AllArcs.a23_3, AllArcs.a28_3] 3) (.s [AllArcs.a4_21, AllArcs.a4_28, AllArcs.a21_3, AllArcs.a21_5, AllArcs.a21_6, AllArcs.a28_3, AllArcs.a28_5, AllArcs.a3_17, AllArcs.a6_17, AllArcs.a17_5, AllArcs.a5_21] 4 0x400000000000000000000 (.e [AllArcs.a4_15, AllArcs.a4_21, AllArcs.a4_22, AllArcs.a4_23, AllArcs.a15_5, AllArcs.a22_5, AllArcs.a23_5, AllArcs.a23_6, AllArcs.a5_16, AllArcs.a5_21, AllArcs.a6_21, AllArcs.a16_6, AllArcs.a21_6] 6) (.e [AllArcs.a4_22, AllArcs.a4_27, AllArcs.a22_3, AllArcs.a22_5, AllArcs.a22_6, AllArcs.a27_5, AllArcs.a27_6, AllArcs.a3_15, AllArcs.a3_16, AllArcs.a5_15, AllArcs.a5_16, AllArcs.a15_6, AllArcs.a16_6] 6)))))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 345 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 345 start0 tree0 = true := Prepared.sound d ents 345 cert0 _ fast0

end RestCut345

def pf345 : Pf := (.s [(0, 4, 16), (0, 4, 20), (0, 4, 24), (0, 4, 27), (0, 16, 3), (0, 20, 6), (0, 24, 6), (0, 27, 3)] 4 210624583337114583852074967070288473585974311041138276368086205440 (.h [] 346) (.s [(0, 4, 17), (0, 4, 24), (0, 24, 3), (0, 24, 5), (0, 24, 6), (0, 3, 20), (0, 3, 25), (0, 20, 5), (0, 5, 25)] 4 14809591232704737472840833329331540206175951609617832076451512328 (.e [(0, 4, 25), (0, 25, 3), (0, 25, 5), (0, 25, 6), (0, 3, 17), (0, 3, 20), (0, 3, 21), (0, 3, 28), (0, 6, 21), (0, 17, 6), (0, 20, 5), (0, 20, 6), (0, 21, 4), (0, 21, 5), (0, 28, 5), (0, 6, 18), (0, 6, 22), (0, 6, 27), (0, 6, 28), (0, 5, 28), (0, 4, 15), (0, 4, 23), (0, 4, 28), (0, 18, 5), (0, 27, 5), (0, 28, 4), (0, 15, 5), (0, 5, 22), (0, 5, 23), (0, 22, 4), (0, 23, 4)] 4) (.s [(0, 4, 19), (0, 4, 25), (0, 19, 3), (0, 25, 5), (0, 25, 6)] 4 748288838313422377197036370907978962551778729525248 (.e [(1, 4, 3), (0, 4, 21), (0, 4, 23), (0, 4, 28), (0, 21, 3), (0, 23, 3), (0, 28, 3)] 3) (.s [(0, 4, 21), (0, 4, 28), (0, 21, 3), (0, 21, 5), (0, 21, 6), (0, 28, 3), (0, 28, 5), (0, 3, 17), (0, 6, 17), (0, 17, 5), (0, 5, 21)] 4 4835703278458516698824704 (.e [(0, 4, 15), (0, 4, 21), (0, 4, 22), (0, 4, 23), (0, 15, 5), (0, 22, 5), (0, 23, 5), (0, 23, 6), (0, 5, 16), (0, 5, 21), (0, 6, 21), (0, 16, 6), (0, 21, 6)] 6) (.e [(0, 4, 22), (0, 4, 27), (0, 22, 3), (0, 22, 5), (0, 22, 6), (0, 27, 5), (0, 27, 6), (0, 3, 15), (0, 3, 16), (0, 5, 15), (0, 5, 16), (0, 15, 6), (0, 16, 6)] 6)))))
theorem run345 : run d ents 345 (ents.getD 345 []) pf345 = true := RestCut345.ok0
#print axioms run345
end Binary73.TypeBC.Data.C2
