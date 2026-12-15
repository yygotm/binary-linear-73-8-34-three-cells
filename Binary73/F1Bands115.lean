import Binary73.F1Rows115
import Binary73.F1Tables113
import Binary73.F2Rows101
import Binary73.F2Rows102
import Binary73.F3Outer93

namespace Binary73.F1E4
set_option maxHeartbeats 13000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

/-- A band of four B masks. Only rows passing the physical e weight bound survive. -/
def piece (s h w : Fin 8) (bs : List (Fin 256)) : List Binary73.F2E2.Line :=
  (bs.flatMap fun b => Binary73.F2E2.rowsAt 20 (-1) b (signsE s h w b)).filter
    Binary73.F2E3.passes

def byBands (s h w : Fin 8) : List Binary73.F2E2.Line :=
  (Binary73.F1E7.bands.map (piece s h w)).flatten

theorem in_bands {s h w : Fin 8} {e : Binary73.F2E2.Line}
    (he : e ∈ eList s h w) : e ∈ byBands s h w := by
  unfold eList Binary73.F2E2.signatures at he
  obtain ⟨hm,cap⟩ := List.mem_filter.mp he
  obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp hm
  rw [Binary73.F1E7.b_exact] at hb
  obtain ⟨bs,mem,hit⟩ := List.mem_flatten.mp hb
  unfold byBands
  refine List.mem_flatten.mpr ⟨piece s h w bs, List.mem_map.mpr ⟨bs,mem,rfl⟩, ?_⟩
  unfold piece
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b,hit,inside⟩,cap⟩

#check Binary73.F1E4.piece
#check Binary73.F1E4.byBands
#check Binary73.F1E4.in_bands

#print axioms Binary73.F1E4.piece
#print axioms Binary73.F1E4.byBands
#print axioms Binary73.F1E4.in_bands

end Binary73.F1E4
