import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf108 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 18), (0, 0, 19), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 25), (0, 0, 26)] 1 1127498499926385310239685425282013847546029155107540498603709957466 (.h [] 109) (.h [] 111))

theorem run108 : run d ents 108 (ents.getD 108 []) pf108 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
