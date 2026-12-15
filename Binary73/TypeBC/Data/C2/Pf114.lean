import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf114 : Pf := (.s [(0, 1, 20), (0, 20, 2)] 1 365375409332725732086222408635529558062008369280 (.e [(0, 1, 22), (0, 1, 24), (0, 1, 27), (0, 22, 2), (0, 24, 2), (0, 27, 2)] 2) (.h [] 115))

theorem run114 : run d ents 114 (ents.getD 114 []) pf114 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
