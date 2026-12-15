import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf122 : Pf := (.s [(0, 1, 18), (0, 1, 24), (0, 18, 2), (0, 24, 2)] 1 250966907588829723467659528273954654730974564852385105670949812087531076935498084376 (.h [] 123) (.h [] 132))

theorem run122 : run d ents 122 (ents.getD 122 []) pf122 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
