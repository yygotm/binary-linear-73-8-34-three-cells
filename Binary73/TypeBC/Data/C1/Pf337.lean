import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf337 : Pf := (.s [(0, 2, 19), (0, 2, 20), (0, 2, 21), (0, 2, 22), (0, 2, 27), (0, 2, 28), (0, 22, 0), (0, 22, 1)] 2 205688069665150755291671894347427437001053731522174004301398016 (.h [] 338) (.e [(0, 2, 15), (0, 2, 16), (0, 2, 23), (0, 2, 24), (0, 15, 1), (0, 16, 1), (0, 23, 0), (0, 24, 0), (0, 1, 21), (0, 0, 21)] 21))

theorem run337 : run d ents 337 (ents.getD 337 []) pf337 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
