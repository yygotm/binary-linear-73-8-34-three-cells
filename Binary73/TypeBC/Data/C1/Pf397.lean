import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf397 : Pf := (.s [(0, 0, 22), (0, 0, 26)] 0 3450873173395284958708459662916229442919608786703560515059506479104000 (.h [] 398) (.h [] 399))

theorem run397 : run d ents 397 (ents.getD 397 []) pf397 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
