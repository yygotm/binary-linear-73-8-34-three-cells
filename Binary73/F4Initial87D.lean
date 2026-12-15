import Binary73.F4Reps87

namespace Binary73.F4Initial87D
open F4Blocks84 F4Reps87

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Indices in f_rows and masksBC, including one e-side test. -/
def part : List Address := tile 27 [29] [0,1,2,3]

theorem part_ok : batchOK part = true := by decide +kernel

theorem part_clear : BlockClear part := batch_sound part_ok

theorem four (d : Fin 32) (hd : d ∈ [0,1,2,3]) : Clear ⟨27,29,d⟩ :=
  part_clear ⟨27,29,d⟩ (in_tile ⟨27,29,d⟩ (bs := [29]) (ds := [0,1,2,3])
    List.mem_cons_self hd)

#check part_ok
#check part_clear
#check four
#print axioms part_ok
#print axioms part_clear
#print axioms four

end Binary73.F4Initial87D
