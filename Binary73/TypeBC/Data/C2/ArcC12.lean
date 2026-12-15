import Binary73.TypeBC.Data.C2.D

namespace Binary73.TypeBC.Data.C2
open Model Refine Vec RowTab Replay

theorem aC_12 : ∀ k < 14, aC d 12 k = (List.range 8).map (fun a => maskOf (fun P => tval P (zOf d k) == a) (colL d 12)) := by decide +kernel

end Binary73.TypeBC.Data.C2
