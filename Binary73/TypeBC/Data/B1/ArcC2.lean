import Binary73.TypeBC.Data.B1.D

namespace Binary73.TypeBC.Data.B1
open Model Refine Vec RowTab Replay

theorem aC_2 : ∀ k < 14, aC d 2 k = (List.range 8).map (fun a => maskOf (fun P => tval P (zOf d k) == a) (colL d 2)) := by decide +kernel

end Binary73.TypeBC.Data.B1
