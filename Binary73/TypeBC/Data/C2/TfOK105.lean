import Binary73.TypeBC.Data.C2.Prm

set_option maxRecDepth 200000
set_option maxHeartbeats 0

set_option synthInstance.maxHeartbeats 0

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay Sym

theorem tfok_105 : TfOK KK (tfs.getD 105 ⟨[], [], 0⟩) := by unfold TfOK; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Binary73.TypeBC.Data.C2
