import Binary73.F1Book114
import Binary73.F1Rows115
import Binary73.F1Bands115
import Binary73.F2Rows101
import Binary73.F1TableA115
import Binary73.F1TableB115
import Binary73.F1TableC115
import Binary73.F1TableD115
import Binary73.F1TableE115

namespace Binary73.F1E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def blocks : List (List Binary73.F2E2.Line) := [es123,es124,es125,es135,es246]

theorem e_exact :
    (Binary73.F1E3.triples.map fun q => byBands q.1 q.2.1 q.2.2) = blocks := by
  change [byBands 1 2 3,
    byBands 1 2 4,
    byBands 1 2 5,
    byBands 1 3 5,
    byBands 2 4 6] = blocks
  rw [e123_exact,e124_exact,e125_exact,e135_exact,e246_exact] <;> rfl

theorem e_mem {s h w : Fin 8} (sh : (s,h,w) ∈ Binary73.F1E3.triples) {e : Binary73.F2E2.Line}
    (he : e ∈ eList s h w) : e ∈ blocks.flatten := by
  rw [← e_exact]
  exact List.mem_flatten.mpr ⟨byBands s h w,
    List.mem_map.mpr ⟨(s,h,w),sh,rfl⟩,in_bands he⟩

#check Binary73.F1E4.blocks
#check Binary73.F1E4.e_exact
#check Binary73.F1E4.e_mem

#print axioms Binary73.F1E4.blocks
#print axioms Binary73.F1E4.e_exact
#print axioms Binary73.F1E4.e_mem

end Binary73.F1E4
