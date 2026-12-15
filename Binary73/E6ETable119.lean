import Binary73.F2Chart103
import Binary73.E5Rows118
import Binary73.E6Bands119
import Binary73.F1Tables113
import Binary73.F2Rows101
import Binary73.E6TableA119
import Binary73.E6TableB119
import Binary73.E6TableC119
import Binary73.E6TableD119
import Binary73.E6TableE119
import Binary73.E6TableF119
import Binary73.E6TableG119
import Binary73.E6TableH119

namespace Binary73.E6T2
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def blocks : List (List Binary73.F2E2.Line) := [es1a,es1b,es1c,es1d,es2a,es2b,es2c,es2d]

theorem e_mem {s : Fin 8} (sh : Binary73.F2E6.Shape s) {e : Binary73.F2E2.Line}
    (he : e ∈ Binary73.E5T3.eList 0 s s) : e ∈ blocks.flatten := by
  obtain ⟨bs,hbs,hr⟩ := Binary73.E6T2.in_bands he
  simp only [Binary73.F1E7.bands,List.mem_cons,List.not_mem_nil,or_false] at hbs
  rcases sh with rfl|rfl
  · rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [band1_0] at hr
      refine List.mem_flatten.mpr ⟨es1a,List.mem_cons.mpr (.inl rfl),?_⟩
      unfold es1a
      exact List.mem_flatten.mpr ⟨es1_0,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band1_1] at hr
      refine List.mem_flatten.mpr ⟨es1a,List.mem_cons.mpr (.inl rfl),?_⟩
      unfold es1a
      exact List.mem_flatten.mpr ⟨es1_1,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band1_2] at hr
      refine List.mem_flatten.mpr ⟨es1b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),?_⟩
      unfold es1b
      exact List.mem_flatten.mpr ⟨es1_2,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band1_3] at hr
      refine List.mem_flatten.mpr ⟨es1b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),?_⟩
      unfold es1b
      exact List.mem_flatten.mpr ⟨es1_3,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band1_4] at hr
      refine List.mem_flatten.mpr ⟨es1c,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),?_⟩
      unfold es1c
      exact List.mem_flatten.mpr ⟨es1_4,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band1_5] at hr
      refine List.mem_flatten.mpr ⟨es1c,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),?_⟩
      unfold es1c
      exact List.mem_flatten.mpr ⟨es1_5,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band1_6] at hr
      refine List.mem_flatten.mpr ⟨es1d,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),?_⟩
      unfold es1d
      exact List.mem_flatten.mpr ⟨es1_6,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band1_7] at hr
      refine List.mem_flatten.mpr ⟨es1d,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),?_⟩
      unfold es1d
      exact List.mem_flatten.mpr ⟨es1_7,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
  · rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [band2_0] at hr
      refine List.mem_flatten.mpr ⟨es2a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),?_⟩
      unfold es2a
      exact List.mem_flatten.mpr ⟨es2_0,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band2_1] at hr
      refine List.mem_flatten.mpr ⟨es2a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),?_⟩
      unfold es2a
      exact List.mem_flatten.mpr ⟨es2_1,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band2_2] at hr
      refine List.mem_flatten.mpr ⟨es2b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),?_⟩
      unfold es2b
      exact List.mem_flatten.mpr ⟨es2_2,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band2_3] at hr
      refine List.mem_flatten.mpr ⟨es2b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),?_⟩
      unfold es2b
      exact List.mem_flatten.mpr ⟨es2_3,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band2_4] at hr
      refine List.mem_flatten.mpr ⟨es2c,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))))),?_⟩
      unfold es2c
      exact List.mem_flatten.mpr ⟨es2_4,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band2_5] at hr
      refine List.mem_flatten.mpr ⟨es2c,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))))),?_⟩
      unfold es2c
      exact List.mem_flatten.mpr ⟨es2_5,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band2_6] at hr
      refine List.mem_flatten.mpr ⟨es2d,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))))))),?_⟩
      unfold es2d
      exact List.mem_flatten.mpr ⟨es2_6,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band2_7] at hr
      refine List.mem_flatten.mpr ⟨es2d,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))))))),?_⟩
      unfold es2d
      exact List.mem_flatten.mpr ⟨es2_7,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩

#check Binary73.E6T2.blocks
#check Binary73.E6T2.e_mem

#print axioms Binary73.E6T2.blocks
#print axioms Binary73.E6T2.e_mem

end Binary73.E6T2
