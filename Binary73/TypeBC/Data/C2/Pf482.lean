import Binary73.TypeBC.Data.C2.Ents
import Binary73.TypeBC.Data.C2.HeavyDelivery.CheckedArc
import Binary73.TypeBC.Data.C2.HeavyDelivery2.C2SharedR0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Binary73.TypeBC.Data.C2
open Binary73.TypeBC.Replay Binary73.TypeBC.Replay.Prepared

namespace RestCut482
def start0 : List Nat := ents.getD 482 []
def cert0 : Tree d := (.s [SharedR0.p0, AllArcs.a0_15, AllArcs.a0_18, AllArcs.a0_22, AllArcs.a0_26] 1 0xab4cc0a01320ab53200b4cc0ab5055a66050099055a99005a66055a (.h [] 483) (.h [] 484))
def tree0 : Pf := erase cert0
theorem fast0 : Prepared.check d ents 482 cert0 start0 = true := by decide +kernel
theorem ok0 : run d ents 482 start0 tree0 = true := Prepared.sound d ents 482 cert0 _ fast0

end RestCut482

def pf482 : Pf := (.s [(1, 0, 1), (0, 0, 15), (0, 0, 18), (0, 0, 22), (0, 0, 26)] 1 1127498499926385310239685425282013847546029155107540498603709957466 (.h [] 483) (.h [] 484))
theorem run482 : run d ents 482 (ents.getD 482 []) pf482 = true := RestCut482.ok0
#print axioms run482
end Binary73.TypeBC.Data.C2
