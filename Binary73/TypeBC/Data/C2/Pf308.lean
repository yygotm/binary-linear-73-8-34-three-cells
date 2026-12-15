import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf308 : Pf := (.s [(0, 1, 20)] 1 365375409332725732086222408635529558062008369280 (.h [] 309) (.h [] 317))

theorem run308 : run d ents 308 (ents.getD 308 []) pf308 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
