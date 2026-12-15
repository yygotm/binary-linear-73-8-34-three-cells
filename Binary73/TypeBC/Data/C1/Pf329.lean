import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf329 : Pf := (.s [(0, 0, 16), (0, 0, 17), (0, 0, 19), (0, 0, 21), (0, 0, 23), (0, 0, 26), (0, 0, 28)] 1 457091676494972824605442443313953521854768396202070682021436027419207330911133641525 (.h [] 330) (.h [] 351))

theorem run329 : run d ents 329 (ents.getD 329 []) pf329 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
