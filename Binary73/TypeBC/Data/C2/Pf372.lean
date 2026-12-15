import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut372
def start0 : List Nat := ents.getD 372 []
def cert0 : Tree d := (.s [AllArcs.a1_16, AllArcs.a16_2] 1 0x20000000000000002020000000000000000021001100010021 (.h [] 373) (.s [AllArcs.a1_18, AllArcs.a18_2] 1 0x400020000200400000000000000000000000100000 (.e [AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_26, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a23_2, AllArcs.a26_2, AllArcs.a28_2, AllArcs.a2_21, AllArcs.a2_22, AllArcs.a21_1, AllArcs.a1_22, AllArcs.a1_24, AllArcs.a22_2, AllArcs.a24_2] 2) (.s [AllArcs.a1_19, AllArcs.a1_21, AllArcs.a1_27, AllArcs.a19_2] 1 0x20002000000020000000000000000000000000000 (.s [AllArcs.a1_19, AllArcs.a1_22, AllArcs.a1_25, AllArcs.a19_2] 1 0x20000000000000000000000000000 (.e [AllArcs.a1_21, AllArcs.a1_24, AllArcs.a21_2, AllArcs.a24_2] 2) (.s [AllArcs.a1_21, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a1_28, AllArcs.a25_2, AllArcs.a28_2, AllArcs.a2_21, AllArcs.a2_24, AllArcs.a2_25] 1 0x2000000000000000000000000000000000000 (.e [AllArcs.a1_21, AllArcs.a1_22, AllArcs.a1_24, AllArcs.a21_2, AllArcs.a22_2, AllArcs.a24_2] 2) (.e [AllArcs.a1_21, AllArcs.a1_25, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a25_2, AllArcs.a28_2] 2))) (.e [AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_22, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a1_27, AllArcs.a15_2, AllArcs.a17_2, AllArcs.a22_2, AllArcs.a24_2, AllArcs.a25_2, AllArcs.a27_2] 2))))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 372 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 372 start0 tree0 = true := Prepared.sound d ents 372 cert0 _ fast0

end RestCut372

def pf372 : Pf := (.s [(0, 1, 16), (0, 16, 2)] 1 200867255532373784453676832579980473454036292775341904166945 (.h [] 373) (.s [(0, 1, 18), (0, 18, 2)] 1 93536818413705036785817181592721813172176481681408 (.e [(0, 1, 21), (0, 1, 23), (0, 1, 26), (0, 1, 28), (0, 21, 2), (0, 23, 2), (0, 26, 2), (0, 28, 2), (0, 2, 21), (0, 2, 22), (0, 21, 1), (0, 1, 22), (0, 1, 24), (0, 22, 2), (0, 24, 2)] 2) (.s [(0, 1, 19), (0, 1, 21), (0, 1, 27), (0, 19, 2)] 1 2923047876152213282247369806524368397027535486976 (.s [(0, 1, 19), (0, 1, 22), (0, 1, 25), (0, 19, 2)] 1 10384593717069655257060992658440192 (.e [(0, 1, 21), (0, 1, 24), (0, 21, 2), (0, 24, 2)] 2) (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 25, 2), (0, 28, 2), (0, 2, 21), (0, 2, 24), (0, 2, 25)] 1 44601490397061246283071436545296723011960832 (.e [(0, 1, 21), (0, 1, 22), (0, 1, 24), (0, 21, 2), (0, 22, 2), (0, 24, 2)] 2) (.e [(0, 1, 21), (0, 1, 25), (0, 1, 28), (0, 21, 2), (0, 25, 2), (0, 28, 2)] 2))) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 1, 25), (0, 1, 27), (0, 15, 2), (0, 17, 2), (0, 22, 2), (0, 24, 2), (0, 25, 2), (0, 27, 2)] 2))))
theorem run372 : run d ents 372 (ents.getD 372 []) pf372 = true := RestCut372.ok0
#print axioms run372
end Binary73.TypeBC.Data.C2
