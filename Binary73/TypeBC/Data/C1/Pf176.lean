import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf176 : Pf := (.s [(0, 1, 15), (0, 1, 17), (0, 1, 20), (0, 1, 22), (0, 1, 25), (0, 20, 2), (0, 22, 2)] 1 122365403507170234999708083397185713280174120418266478020770465883587357483756158976 (.h [] 177) (.e [(0, 1, 16), (0, 1, 17), (0, 1, 26), (0, 1, 28), (0, 16, 2), (0, 17, 2), (0, 26, 2), (0, 28, 2)] 2))

theorem run176 : run d ents 176 (ents.getD 176 []) pf176 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
