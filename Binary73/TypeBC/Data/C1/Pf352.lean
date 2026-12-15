import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf352 : Pf := (.s [(0, 1, 18), (0, 1, 28)] 1 15206747143014026560729234116945269152624361534509248871141989654270481863153828994 (.h [] 353) (.h [] 365))

theorem run352 : run d ents 352 (ents.getD 352 []) pf352 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
