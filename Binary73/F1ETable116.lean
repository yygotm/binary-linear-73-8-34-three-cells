import Binary73.F1Book116
import Binary73.F1Rows116
import Binary73.F1Bands116
import Binary73.F1Tables113
import Binary73.F2Rows101
import Binary73.F1TableA116
import Binary73.F1TableB116
import Binary73.F1TableC116
import Binary73.F1TableD116
import Binary73.F1TableE116
import Binary73.F1TableF116

namespace Binary73.F1E5
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

def blocks : List (List Binary73.F2E2.Line) := [es12a,es12b,es13a,es13b,es24a,es24b]

theorem e_mem {s h : Fin 8} (sh : (s,h) ∈ Binary73.F1E5.pairs) {e : Binary73.F2E2.Line}
    (he : e ∈ eList s h) : e ∈ blocks.flatten := by
  have hit := in_bands he
  unfold byBands at hit
  obtain ⟨rows,hm,hr⟩ := List.mem_flatten.mp hit
  obtain ⟨bs,hbs,eq⟩ := List.mem_map.mp hm
  rw [← eq] at hr
  simp only [Binary73.F1E7.bands,List.mem_cons,List.not_mem_nil,or_false] at hbs
  simp only [Binary73.F1E5.pairs,List.mem_cons,List.not_mem_nil,or_false] at sh
  rcases sh with hq|hq|hq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [band12_0] at hr
      refine List.mem_flatten.mpr ⟨es12a,List.mem_cons.mpr (.inl rfl),?_⟩
      unfold es12a
      exact List.mem_flatten.mpr ⟨es12_0,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band12_1] at hr
      refine List.mem_flatten.mpr ⟨es12a,List.mem_cons.mpr (.inl rfl),?_⟩
      unfold es12a
      exact List.mem_flatten.mpr ⟨es12_1,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band12_2] at hr
      refine List.mem_flatten.mpr ⟨es12a,List.mem_cons.mpr (.inl rfl),?_⟩
      unfold es12a
      exact List.mem_flatten.mpr ⟨es12_2,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hr⟩
    · rw [band12_3] at hr
      refine List.mem_flatten.mpr ⟨es12a,List.mem_cons.mpr (.inl rfl),?_⟩
      unfold es12a
      exact List.mem_flatten.mpr ⟨es12_3,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hr⟩
    · rw [band12_4] at hr
      refine List.mem_flatten.mpr ⟨es12b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),?_⟩
      unfold es12b
      exact List.mem_flatten.mpr ⟨es12_4,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band12_5] at hr
      refine List.mem_flatten.mpr ⟨es12b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),?_⟩
      unfold es12b
      exact List.mem_flatten.mpr ⟨es12_5,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band12_6] at hr
      refine List.mem_flatten.mpr ⟨es12b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),?_⟩
      unfold es12b
      exact List.mem_flatten.mpr ⟨es12_6,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hr⟩
    · rw [band12_7] at hr
      refine List.mem_flatten.mpr ⟨es12b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),?_⟩
      unfold es12b
      exact List.mem_flatten.mpr ⟨es12_7,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hr⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [band13_0] at hr
      refine List.mem_flatten.mpr ⟨es13a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),?_⟩
      unfold es13a
      exact List.mem_flatten.mpr ⟨es13_0,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band13_1] at hr
      refine List.mem_flatten.mpr ⟨es13a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),?_⟩
      unfold es13a
      exact List.mem_flatten.mpr ⟨es13_1,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band13_2] at hr
      refine List.mem_flatten.mpr ⟨es13a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),?_⟩
      unfold es13a
      exact List.mem_flatten.mpr ⟨es13_2,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hr⟩
    · rw [band13_3] at hr
      refine List.mem_flatten.mpr ⟨es13a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),?_⟩
      unfold es13a
      exact List.mem_flatten.mpr ⟨es13_3,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hr⟩
    · rw [band13_4] at hr
      refine List.mem_flatten.mpr ⟨es13b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),?_⟩
      unfold es13b
      exact List.mem_flatten.mpr ⟨es13_4,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band13_5] at hr
      refine List.mem_flatten.mpr ⟨es13b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),?_⟩
      unfold es13b
      exact List.mem_flatten.mpr ⟨es13_5,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band13_6] at hr
      refine List.mem_flatten.mpr ⟨es13b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),?_⟩
      unfold es13b
      exact List.mem_flatten.mpr ⟨es13_6,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hr⟩
    · rw [band13_7] at hr
      refine List.mem_flatten.mpr ⟨es13b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),?_⟩
      unfold es13b
      exact List.mem_flatten.mpr ⟨es13_7,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hr⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    rcases hbs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [band24_0] at hr
      refine List.mem_flatten.mpr ⟨es24a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),?_⟩
      unfold es24a
      exact List.mem_flatten.mpr ⟨es24_0,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band24_1] at hr
      refine List.mem_flatten.mpr ⟨es24a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),?_⟩
      unfold es24a
      exact List.mem_flatten.mpr ⟨es24_1,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band24_2] at hr
      refine List.mem_flatten.mpr ⟨es24a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),?_⟩
      unfold es24a
      exact List.mem_flatten.mpr ⟨es24_2,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hr⟩
    · rw [band24_3] at hr
      refine List.mem_flatten.mpr ⟨es24a,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))),?_⟩
      unfold es24a
      exact List.mem_flatten.mpr ⟨es24_3,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hr⟩
    · rw [band24_4] at hr
      refine List.mem_flatten.mpr ⟨es24b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),?_⟩
      unfold es24b
      exact List.mem_flatten.mpr ⟨es24_4,List.mem_cons.mpr (.inl rfl),hr⟩
    · rw [band24_5] at hr
      refine List.mem_flatten.mpr ⟨es24b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),?_⟩
      unfold es24b
      exact List.mem_flatten.mpr ⟨es24_5,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))),hr⟩
    · rw [band24_6] at hr
      refine List.mem_flatten.mpr ⟨es24b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),?_⟩
      unfold es24b
      exact List.mem_flatten.mpr ⟨es24_6,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))),hr⟩
    · rw [band24_7] at hr
      refine List.mem_flatten.mpr ⟨es24b,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))))))),?_⟩
      unfold es24b
      exact List.mem_flatten.mpr ⟨es24_7,List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))),hr⟩

#check Binary73.F1E5.blocks
#check Binary73.F1E5.e_mem

#print axioms Binary73.F1E5.blocks
#print axioms Binary73.F1E5.e_mem

end Binary73.F1E5
