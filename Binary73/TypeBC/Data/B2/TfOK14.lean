import Binary73.TypeBC.Data.B2.Prm

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

namespace Binary73.TypeBC.Data.B2
open Model Refine Vec RowTab Replay Sym

theorem tfok_14 : TfOK KK (tfs.getD 14 ⟨[], [], 0⟩) := by unfold TfOK; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Binary73.TypeBC.Data.B2
