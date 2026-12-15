import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysC119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem roots356 : ∀ s : Fin 7, Binary73.E6T2.test q356 (Binary73.F2E2.boxFor q356) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots357 : ∀ s : Fin 7, Binary73.E6T2.test q357 (Binary73.F2E2.boxFor q357) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots358 : ∀ s : Fin 7, Binary73.E6T2.test q358 (Binary73.F2E2.boxFor q358) s
    ((![(2,1,7),(0,0,7),(0,0,7),(0,0,7),(2,2,7),(0,0,7),(2,1,7)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass17 (q : Binary73.F2E2.Key) (hq : q ∈ block17) : Pass q := by
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact Or.inr (Or.inl (fun s => ⟨_,roots356 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots357 s⟩))
  · exact Or.inr (Or.inl (fun s => ⟨_,roots358 s⟩))

#check Binary73.E6T2.roots356
#check Binary73.E6T2.roots357
#check Binary73.E6T2.roots358
#check Binary73.E6T2.pass17

#print axioms Binary73.E6T2.roots356
#print axioms Binary73.E6T2.roots357
#print axioms Binary73.E6T2.roots358
#print axioms Binary73.E6T2.pass17

end Binary73.E6T2
