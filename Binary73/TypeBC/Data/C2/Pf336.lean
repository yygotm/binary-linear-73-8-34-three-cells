import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR6
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut336
def start0 : List Nat := ents.getD 336 []
def cert0 : Tree d := (.s [SharedR6.p4, AllArcs.a2_15, AllArcs.a2_18, AllArcs.a2_21, AllArcs.a2_25] 2 0x100000000000000000000 (.h [] 337) (.h [] 340))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 336 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 336 start0 tree0 = true := Prepared.sound d ents 336 cert0 _ fast0

end RestCut336

def pf336 : Pf := (.s [(1, 2, 4), (0, 2, 15), (0, 2, 18), (0, 2, 21), (0, 2, 25)] 2 1208925819614629174706176 (.h [] 337) (.h [] 340))
theorem run336 : run d ents 336 (ents.getD 336 []) pf336 = true := RestCut336.ok0
#print axioms run336
end Binary73.TypeBC.Data.C2
