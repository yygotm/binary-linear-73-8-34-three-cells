import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf227 : Pf := (.s [(0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24), (0, 0, 25), (0, 0, 26), (0, 0, 27), (0, 0, 28)] 1 1127498499926385310239685425282013847546029155107540498603709957466 (.h [] 228) (.h [] 236))

theorem run227 : run d ents 227 (ents.getD 227 []) pf227 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
