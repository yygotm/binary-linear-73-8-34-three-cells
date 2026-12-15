import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut306
def start0 : List Nat := ents.getD 306 []
def cert0 : Tree d := (.s [AllArcs.a1_16, AllArcs.a1_20, AllArcs.a16_2, AllArcs.a20_2] 1 0x20000080004020004000000080000021000000020084026621000084 (.h [] 307) (.s [AllArcs.a1_18, AllArcs.a18_2] 1 0x1080484420000000000004000201000000000000000 (.s [] 1 0x84000000000000004000201000000000000000 (.s [AllArcs.a1_22, AllArcs.a1_24, AllArcs.a22_2, AllArcs.a24_2, AllArcs.a2_17, AllArcs.a2_19, AllArcs.a2_21, AllArcs.a2_23, AllArcs.a2_28, AllArcs.a19_1, AllArcs.a21_1, AllArcs.a28_1, AllArcs.a1_17, AllArcs.a1_23] 1 0x4000000000000000000000 (.e [AllArcs.a1_15, AllArcs.a1_23, AllArcs.a15_2, AllArcs.a23_2] 2) (.e [AllArcs.a1_17, AllArcs.a1_19, AllArcs.a17_2, AllArcs.a19_2] 2)) (.s [AllArcs.a1_17, AllArcs.a1_24, AllArcs.a1_28, AllArcs.a28_2] 1 0x80400020000000000000000000000000000000000 (.e [AllArcs.a1_17, AllArcs.a1_19, AllArcs.a17_2, AllArcs.a19_2, AllArcs.a2_23, AllArcs.a2_28, AllArcs.a23_1, AllArcs.a28_1] 1) (.e [AllArcs.a1_15, AllArcs.a1_21, AllArcs.a1_24, AllArcs.a1_27, AllArcs.a15_2, AllArcs.a21_2, AllArcs.a24_2, AllArcs.a27_2] 2))) (.s [AllArcs.a1_20, AllArcs.a20_2] 1 0x48000000001000000000000000200000004000 (.e [AllArcs.a1_22, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a22_2, AllArcs.a24_2, AllArcs.a2_21, AllArcs.a2_25, AllArcs.a25_1, AllArcs.a1_19, AllArcs.a1_21, AllArcs.a19_2, AllArcs.a21_2] 2) (.s [AllArcs.a1_17, AllArcs.a1_24, AllArcs.a24_2] 1 0x20000000400000000000000080000000000000000000000000000 (.e [AllArcs.a1_17, AllArcs.a1_19, AllArcs.a17_2, AllArcs.a19_2, AllArcs.a2_24, AllArcs.a2_27, AllArcs.a24_1, AllArcs.a27_1] 1) (.e [AllArcs.a1_15, AllArcs.a1_21, AllArcs.a1_27, AllArcs.a15_2, AllArcs.a21_2, AllArcs.a27_2] 2)))))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 306 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 306 start0 tree0 = true := Prepared.sound d ents 306 cert0 _ fast0

end RestCut306

def pf306 : Pf := (.s [(0, 1, 16), (0, 1, 20), (0, 16, 2), (0, 20, 2)] 1 3369994136868994058978766636551506233106614965362452274121321480324 (.h [] 307) (.s [(0, 1, 18), (0, 18, 2)] 1 385862217666218743302300767176443169930353299161088 (.s [] 1 2943698366206042254760086655893651849283108864 (.s [(0, 1, 22), (0, 1, 24), (0, 22, 2), (0, 24, 2), (0, 2, 17), (0, 2, 19), (0, 2, 21), (0, 2, 23), (0, 2, 28), (0, 19, 1), (0, 21, 1), (0, 28, 1), (0, 1, 17), (0, 1, 23)] 1 77371252455336267181195264 (.e [(0, 1, 15), (0, 1, 23), (0, 15, 2), (0, 23, 2)] 2) (.e [(0, 1, 17), (0, 1, 19), (0, 17, 2), (0, 19, 2)] 2)) (.s [(0, 1, 17), (0, 1, 24), (0, 1, 28), (0, 28, 2)] 1 11714849235955090567246904530489255084494908555264 (.e [(0, 1, 17), (0, 1, 19), (0, 17, 2), (0, 19, 2), (0, 2, 23), (0, 2, 28), (0, 23, 1), (0, 28, 1)] 1) (.e [(0, 1, 15), (0, 1, 21), (0, 1, 24), (0, 1, 27), (0, 15, 2), (0, 21, 2), (0, 24, 2), (0, 27, 2)] 2))) (.s [(0, 1, 20), (0, 20, 2)] 1 1605653654294529384744230142357500368823271424 (.e [(0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 22, 2), (0, 24, 2), (0, 2, 21), (0, 2, 25), (0, 25, 1), (0, 1, 19), (0, 1, 21), (0, 19, 2), (0, 21, 2)] 2) (.s [(0, 1, 17), (0, 1, 24), (0, 24, 2)] 1 822752279043726906293956805909800384147223849749718682853965824 (.e [(0, 1, 17), (0, 1, 19), (0, 17, 2), (0, 19, 2), (0, 2, 24), (0, 2, 27), (0, 24, 1), (0, 27, 1)] 1) (.e [(0, 1, 15), (0, 1, 21), (0, 1, 27), (0, 15, 2), (0, 21, 2), (0, 27, 2)] 2)))))
theorem run306 : run d ents 306 (ents.getD 306 []) pf306 = true := RestCut306.ok0
#print axioms run306
end Binary73.TypeBC.Data.C2
