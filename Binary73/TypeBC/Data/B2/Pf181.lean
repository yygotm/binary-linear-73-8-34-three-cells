import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf181 : Pf := (.s [(0, 4, 16), (0, 4, 17), (0, 4, 24), (0, 4, 28), (0, 16, 6), (0, 17, 6), (0, 24, 6), (0, 28, 6), (0, 6, 15), (2, 15, 18), (0, 15, 0)] 4 8421376 (.s [(0, 4, 19), (0, 4, 21), (0, 4, 22), (0, 4, 23), (0, 4, 25), (0, 4, 26), (0, 4, 27), (0, 19, 6), (0, 23, 6), (0, 27, 6)] 4 32768 (.e [(0, 4, 23), (0, 4, 24), (0, 4, 25), (0, 4, 26), (0, 23, 6), (0, 24, 6), (0, 25, 6), (0, 26, 6)] 6) (.e [(0, 4, 21), (0, 4, 22), (0, 21, 6), (0, 22, 6)] 6)) (.h [] 182))

theorem run181 : run d ents 181 (ents.getD 181 []) pf181 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
