import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf485 : Pf := (.s [(0, 0, 15), (0, 0, 16), (0, 0, 17), (0, 0, 18), (0, 0, 19), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 24), (0, 0, 25), (0, 0, 26), (0, 0, 28)] 1 457091676494972824605442443313953521854768396202070682021436027419207330911133641525 (.h [] 486) (.h [] 507))

theorem run485 : run d ents 485 (ents.getD 485 []) pf485 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
