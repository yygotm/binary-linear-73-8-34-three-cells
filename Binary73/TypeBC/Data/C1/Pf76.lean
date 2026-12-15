import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf76 : Pf := (.s [(0, 0, 15)] 0 1766847064778384329589283811449425894180446189950424853370116900989239296 (.h [] 77) (.h [] 80))

theorem run76 : run d ents 76 (ents.getD 76 []) pf76 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
