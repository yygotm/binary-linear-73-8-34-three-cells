import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf529 : Pf := (.s [(0, 1, 18), (0, 1, 28), (0, 18, 2), (0, 28, 2)] 1 980890551943992803110123030937479537777110097558857297831342844078790110295275638856 (.h [] 530) (.h [] 539))

theorem run529 : run d ents 529 (ents.getD 529 []) pf529 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
