import Binary73.TypeBC.Data.C2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

def pf230 : Pf := (.s [(0, 1, 21), (0, 1, 22), (0, 1, 25), (0, 21, 2), (0, 22, 2), (0, 25, 2), (0, 2, 26), (0, 26, 1), (0, 1, 15), (0, 1, 21), (0, 15, 2), (0, 15, 3), (0, 15, 4), (0, 15, 7), (0, 15, 8), (0, 15, 9), (0, 15, 10), (0, 15, 11), (0, 15, 12), (0, 15, 13), (0, 15, 14), (0, 2, 18), (0, 2, 21), (0, 2, 25)] 1 212270138111250234204301994412815060547569164787446558015711347720 (.h [] 231) (.h [] 234))

theorem run230 : run d ents 230 (ents.getD 230 []) pf230 = true := by decide +kernel

end Binary73.TypeBC.Data.C2
