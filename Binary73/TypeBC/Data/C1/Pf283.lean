import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf283 : Pf := (.s [(0, 2, 18)] 2 1254789849872112696429938335917940901960185474021849790992016366143590873737723951196 (.h [] 284) (.h [] 286))

theorem run283 : run d ents 283 (ents.getD 283 []) pf283 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
