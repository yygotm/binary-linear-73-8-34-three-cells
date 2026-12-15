import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf451 : Pf := (.s [(0, 1, 16), (0, 16, 2)] 1 1164072856447379563172703934892300515571872968559746432667509583336666372273588954258 (.h [] 452) (.h [] 469))

theorem run451 : run d ents 451 (ents.getD 451 []) pf451 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
