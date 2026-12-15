import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf409 : Pf := (.s [(0, 0, 15), (0, 0, 18), (0, 0, 19), (0, 0, 21), (0, 0, 24), (0, 0, 25), (0, 0, 28)] 1 778579361482287818663338317564909345675323857776559418241627492292004991894813051749 (.h [] 410) (.h [] 451))

theorem run409 : run d ents 409 (ents.getD 409 []) pf409 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
