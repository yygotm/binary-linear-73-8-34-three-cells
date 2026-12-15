import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut427
def start0 : List Nat := ents.getD 427 []
def cert0 : Tree d := (.s [AllArcs.a1_16, AllArcs.a16_2] 1 0x80002000000080000000000000000084010000000000008884000000 (.h [] 428) (.s [AllArcs.a1_18, AllArcs.a18_2] 1 0x1000200000000000101000000000000100000000000000000000000 (.s [AllArcs.a1_21, AllArcs.a1_23, AllArcs.a1_26, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a23_2, AllArcs.a26_2, AllArcs.a28_2, AllArcs.a2_17, AllArcs.a2_19, AllArcs.a2_22, AllArcs.a2_24, AllArcs.a19_1, AllArcs.a24_1, AllArcs.a1_17, AllArcs.a1_22] 1 0x1000000000000000000000000000000000000 (.e [AllArcs.a1_15, AllArcs.a1_17, AllArcs.a15_2, AllArcs.a17_2] 2) (.e [AllArcs.a1_22, AllArcs.a1_24, AllArcs.a22_2, AllArcs.a24_2] 2)) (.s [AllArcs.a1_19, AllArcs.a1_21] 1 0x80000000000000010080000000000000000000000000000000000 (.s [AllArcs.a1_19, AllArcs.a1_22, AllArcs.a1_25, AllArcs.a19_2] 1 0x80000000000000000000000000000000000 (.e [AllArcs.a1_21, AllArcs.a1_24, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a24_2, AllArcs.a28_2] 2) (.s [AllArcs.a1_21, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a1_28, AllArcs.a24_2, AllArcs.a25_2, AllArcs.a2_21, AllArcs.a2_25, AllArcs.a2_28] 1 0x10000000000000000000000000000000000000 (.e [AllArcs.a1_21, AllArcs.a1_22, AllArcs.a1_28, AllArcs.a21_2, AllArcs.a22_2, AllArcs.a28_2] 2) (.e [AllArcs.a1_21, AllArcs.a1_24, AllArcs.a1_25, AllArcs.a21_2, AllArcs.a24_2, AllArcs.a25_2] 2))) (.e [AllArcs.a1_15, AllArcs.a1_17, AllArcs.a1_22, AllArcs.a1_24, AllArcs.a15_2, AllArcs.a17_2, AllArcs.a22_2, AllArcs.a24_2] 2))))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 427 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 427 start0 tree0 = true := Prepared.sound d ents 427 cert0 _ fast0

end RestCut427

def pf427 : Pf := (.s [(0, 1, 16), (0, 16, 2)] 1 13480024755592784075507976945323593962824878305820789283522959376384 (.h [] 428) (.s [(0, 1, 18), (0, 18, 2)] 1 105315505544645704684200403123877484796426579559748826846615044096 (.s [(0, 1, 21), (0, 1, 23), (0, 1, 26), (0, 1, 28), (0, 21, 2), (0, 23, 2), (0, 26, 2), (0, 28, 2), (0, 2, 17), (0, 2, 19), (0, 2, 22), (0, 2, 24), (0, 19, 1), (0, 24, 1), (0, 1, 17), (0, 1, 22)] 1 22300745198530623141535718272648361505980416 (.e [(0, 1, 15), (0, 1, 17), (0, 15, 2), (0, 17, 2)] 2) (.e [(0, 1, 22), (0, 1, 24), (0, 22, 2), (0, 24, 2)] 2)) (.s [(0, 1, 19), (0, 1, 21)] 1 3291009114642412084667447186578645062203216214825553772089966592 (.s [(0, 1, 19), (0, 1, 22), (0, 1, 25), (0, 19, 2)] 1 696898287454081973172991196020261297061888 (.e [(0, 1, 21), (0, 1, 24), (0, 1, 28), (0, 21, 2), (0, 24, 2), (0, 28, 2)] 2) (.s [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 1, 28), (0, 24, 2), (0, 25, 2), (0, 2, 21), (0, 2, 25), (0, 2, 28)] 1 356811923176489970264571492362373784095686656 (.e [(0, 1, 21), (0, 1, 22), (0, 1, 28), (0, 21, 2), (0, 22, 2), (0, 28, 2)] 2) (.e [(0, 1, 21), (0, 1, 24), (0, 1, 25), (0, 21, 2), (0, 24, 2), (0, 25, 2)] 2))) (.e [(0, 1, 15), (0, 1, 17), (0, 1, 22), (0, 1, 24), (0, 15, 2), (0, 17, 2), (0, 22, 2), (0, 24, 2)] 2))))
theorem run427 : run d ents 427 (ents.getD 427 []) pf427 = true := RestCut427.ok0
#print axioms run427
end Binary73.TypeBC.Data.C2
