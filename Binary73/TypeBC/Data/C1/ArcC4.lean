import Binary73.TypeBC.Data.C1.D

namespace Binary73.TypeBC.Data.C1
open Model Refine Vec RowTab Replay

theorem aC_4 : ∀ k < 14, aC d 4 k = (List.range 8).map (fun a => maskOf (fun P => tval P (zOf d k) == a) (colL d 4)) := by decide +kernel

end Binary73.TypeBC.Data.C1
