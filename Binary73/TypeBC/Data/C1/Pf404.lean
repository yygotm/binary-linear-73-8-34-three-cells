import Binary73.TypeBC.Data.C1.Ents

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

def pf404 : Pf := (.s [(0, 0, 18), (0, 0, 26)] 0 3533694129556768708206452309194280499122072662561131792042864312460509184 (.h [] 405) (.h [] 406))

theorem run404 : run d ents 404 (ents.getD 404 []) pf404 = true := by decide +kernel

end Binary73.TypeBC.Data.C1
