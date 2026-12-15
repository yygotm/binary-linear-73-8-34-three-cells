import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices331 : Binary73.F2E6.choices q331 = [[3,1,2,2,3,1,2],[2,1,3,2,2,1,3],[3,2,3,1,2,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots331a : ∀ s : Fin 7, Binary73.E6T2.test q331 (Binary73.F2E6.pinned q331 [3,1,2,2,3,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots331b : ∀ s : Fin 7, Binary73.E6T2.test q331 (Binary73.F2E6.pinned q331 [2,1,3,2,2,1,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots331c : ∀ s : Fin 7, Binary73.E6T2.test q331 (Binary73.F2E6.pinned q331 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots331d : ∀ s : Fin 7, Binary73.E6T2.test q331 (Binary73.F2E6.pinned q331 [2,2,2,1,3,1,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices332 : Binary73.F2E6.choices q332 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,0,1,1,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots332a : ∀ s : Fin 7, Binary73.E6T2.test q332 (Binary73.F2E6.pinned q332 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots332b : ∀ s : Fin 7, Binary73.E6T2.test q332 (Binary73.F2E6.pinned q332 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots332c : ∀ s : Fin 7, Binary73.E6T2.test q332 (Binary73.F2E6.pinned q332 [3,1,2,0,1,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots332d : ∀ s : Fin 7, Binary73.E6T2.test q332 (Binary73.F2E6.pinned q332 [2,1,3,0,2,1,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices333 : Binary73.F2E6.choices q333 = [[3,1,2,2,3,1,2],[2,1,3,2,2,1,3],[3,2,3,1,2,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots333a : ∀ s : Fin 7, Binary73.E6T2.test q333 (Binary73.F2E6.pinned q333 [3,1,2,2,3,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots333b : ∀ s : Fin 7, Binary73.E6T2.test q333 (Binary73.F2E6.pinned q333 [2,1,3,2,2,1,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots333c : ∀ s : Fin 7, Binary73.E6T2.test q333 (Binary73.F2E6.pinned q333 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots333d : ∀ s : Fin 7, Binary73.E6T2.test q333 (Binary73.F2E6.pinned q333 [2,2,2,1,3,1,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass39 (q : Binary73.F2E2.Key) (hq : q ∈ block39) : Pass q := by
  simp only [block39,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices331] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots331a s⟩
    · exact fun s => ⟨_,roots331b s⟩
    · exact fun s => ⟨_,roots331c s⟩
    · exact fun s => ⟨_,roots331d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices332] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots332a s⟩
    · exact fun s => ⟨_,roots332b s⟩
    · exact fun s => ⟨_,roots332c s⟩
    · exact fun s => ⟨_,roots332d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices333] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots333a s⟩
    · exact fun s => ⟨_,roots333b s⟩
    · exact fun s => ⟨_,roots333c s⟩
    · exact fun s => ⟨_,roots333d s⟩

#check Binary73.E6T2.choices331
#check Binary73.E6T2.roots331a
#check Binary73.E6T2.roots331b
#check Binary73.E6T2.roots331c
#check Binary73.E6T2.roots331d
#check Binary73.E6T2.choices332
#check Binary73.E6T2.roots332a
#check Binary73.E6T2.roots332b
#check Binary73.E6T2.roots332c
#check Binary73.E6T2.roots332d
#check Binary73.E6T2.choices333
#check Binary73.E6T2.roots333a
#check Binary73.E6T2.roots333b
#check Binary73.E6T2.roots333c
#check Binary73.E6T2.roots333d
#check Binary73.E6T2.pass39

#print axioms Binary73.E6T2.choices331
#print axioms Binary73.E6T2.roots331a
#print axioms Binary73.E6T2.roots331b
#print axioms Binary73.E6T2.roots331c
#print axioms Binary73.E6T2.roots331d
#print axioms Binary73.E6T2.choices332
#print axioms Binary73.E6T2.roots332a
#print axioms Binary73.E6T2.roots332b
#print axioms Binary73.E6T2.roots332c
#print axioms Binary73.E6T2.roots332d
#print axioms Binary73.E6T2.choices333
#print axioms Binary73.E6T2.roots333a
#print axioms Binary73.E6T2.roots333b
#print axioms Binary73.E6T2.roots333c
#print axioms Binary73.E6T2.roots333d
#print axioms Binary73.E6T2.pass39

end Binary73.E6T2
