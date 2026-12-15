import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf264 : Pf := (.s [] 1 21267647932558653966460912964485513216 (.h [] 265) (.h [] 267))

theorem run264 : run d ents 264 (ents.getD 264 []) pf264 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
