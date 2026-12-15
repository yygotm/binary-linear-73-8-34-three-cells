import Binary73.TypeBC.Data.B2.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay

def pf19 : Pf := (.s [(0, 4, 16), (0, 4, 17), (0, 4, 24), (0, 4, 28), (0, 16, 6), (0, 24, 6), (0, 28, 6), (0, 6, 17)] 4 8421376 (.s [(0, 4, 18), (0, 4, 21), (0, 4, 22), (0, 4, 23), (0, 4, 25), (0, 4, 26), (0, 4, 27), (0, 18, 6), (0, 21, 6), (0, 25, 6)] 4 32768 (.e [(0, 4, 21), (0, 4, 24), (0, 4, 25), (0, 4, 26), (0, 4, 27), (0, 21, 6), (0, 24, 6), (0, 25, 6), (0, 26, 6), (0, 27, 6)] 6) (.e [(0, 4, 21), (0, 4, 22), (0, 4, 23), (0, 21, 6), (0, 22, 6), (0, 23, 6)] 6)) (.h [] 20))

theorem run19 : run d ents 19 (ents.getD 19 []) pf19 = true := by decide +kernel

end Binary73.TypeBC.Data.B2
