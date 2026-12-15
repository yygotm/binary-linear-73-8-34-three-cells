import Binary73.E6Bands119
import Binary73.E5Rows118
import Binary73.F1Bands117
import Binary73.F1Tables113
import Binary73.F2Rows101
import Binary73.E7TableA120
import Binary73.E7TableB120
import Binary73.E7TableC120
import Binary73.E7TableD120
import Binary73.E7TableE120
import Binary73.E7TableF120
import Binary73.E7TableG120
import Binary73.E7TableH120

namespace Binary73.E7T1
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def blocks : List (List Binary73.F2E2.Line) := [es0,es1,es2,es3,es4,es5,es6,es7]

theorem e_mem {e : Binary73.F2E2.Line} (he : e ∈ Binary73.E5T3.eList 0 0 0) : e ∈ blocks.flatten := by
  obtain ⟨bs,mem,hit⟩ := Binary73.E6T2.in_bands (s := 0) he
  simp only [Binary73.F1E7.bands,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [table0] at hit
    exact List.mem_flatten.mpr ⟨es0,List.mem_cons.mpr (.inl rfl),hit⟩
  · rw [table1] at hit
    exact List.mem_flatten.mpr ⟨es1,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hit⟩
  · rw [table2] at hit
    exact List.mem_flatten.mpr ⟨es2,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hit⟩
  · rw [table3] at hit
    exact List.mem_flatten.mpr ⟨es3,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hit⟩
  · rw [table4] at hit
    exact List.mem_flatten.mpr ⟨es4,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),hit⟩
  · rw [table5] at hit
    exact List.mem_flatten.mpr ⟨es5,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),hit⟩
  · rw [table6] at hit
    exact List.mem_flatten.mpr ⟨es6,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))))),hit⟩
  · rw [table7] at hit
    exact List.mem_flatten.mpr ⟨es7,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))))))),hit⟩

#check Binary73.E7T1.blocks
#check Binary73.E7T1.e_mem

#print axioms Binary73.E7T1.blocks
#print axioms Binary73.E7T1.e_mem

end Binary73.E7T1
