import Binary73.TypeBC.Data.B1.D

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

theorem aC_11 : ∀ k < 14, aC d 11 k = (List.range 8).map (fun a => maskOf (fun P => tval P (zOf d k) == a) (colL d 11)) := by decide +kernel

end Binary73.TypeBC.Data.B1
