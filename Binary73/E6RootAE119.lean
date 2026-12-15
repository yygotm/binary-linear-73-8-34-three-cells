import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices80 : Binary73.F2E6.choices q80 = [[2,1,1,1,1,2,2],[2,0,2,1,1,1,3],[2,1,1,0,2,1,3],[2,0,2,0,2,2,2]] := by decide +kernel
theorem roots80a : ∀ s : Fin 7, Binary73.E6T2.test q80 (Binary73.F2E6.pinned q80 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots80b : ∀ s : Fin 7, Binary73.E6T2.test q80 (Binary73.F2E6.pinned q80 [2,0,2,1,1,1,3]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots80c : ∀ s : Fin 7, Binary73.E6T2.test q80 (Binary73.F2E6.pinned q80 [2,1,1,0,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots80d : ∀ s : Fin 7, Binary73.E6T2.test q80 (Binary73.F2E6.pinned q80 [2,0,2,0,2,2,2]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices81 : Binary73.F2E6.choices q81 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots81a : ∀ s : Fin 7, Binary73.E6T2.test q81 (Binary73.F2E6.pinned q81 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots81b : ∀ s : Fin 7, Binary73.E6T2.test q81 (Binary73.F2E6.pinned q81 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots81c : ∀ s : Fin 7, Binary73.E6T2.test q81 (Binary73.F2E6.pinned q81 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots81d : ∀ s : Fin 7, Binary73.E6T2.test q81 (Binary73.F2E6.pinned q81 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices82 : Binary73.F2E6.choices q82 = [[2,1,1,1,1,2,2],[2,0,2,1,1,1,3],[2,1,1,0,2,1,3],[2,0,2,0,2,2,2]] := by decide +kernel
theorem roots82a : ∀ s : Fin 7, Binary73.E6T2.test q82 (Binary73.F2E6.pinned q82 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots82b : ∀ s : Fin 7, Binary73.E6T2.test q82 (Binary73.F2E6.pinned q82 [2,0,2,1,1,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots82c : ∀ s : Fin 7, Binary73.E6T2.test q82 (Binary73.F2E6.pinned q82 [2,1,1,0,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots82d : ∀ s : Fin 7, Binary73.E6T2.test q82 (Binary73.F2E6.pinned q82 [2,0,2,0,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass30 (q : Binary73.F2E2.Key) (hq : q ∈ block30) : Pass q := by
  simp only [block30,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices80] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots80a s⟩
    · exact fun s => ⟨_,roots80b s⟩
    · exact fun s => ⟨_,roots80c s⟩
    · exact fun s => ⟨_,roots80d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices81] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots81a s⟩
    · exact fun s => ⟨_,roots81b s⟩
    · exact fun s => ⟨_,roots81c s⟩
    · exact fun s => ⟨_,roots81d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices82] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots82a s⟩
    · exact fun s => ⟨_,roots82b s⟩
    · exact fun s => ⟨_,roots82c s⟩
    · exact fun s => ⟨_,roots82d s⟩

#check Binary73.E6T2.choices80
#check Binary73.E6T2.roots80a
#check Binary73.E6T2.roots80b
#check Binary73.E6T2.roots80c
#check Binary73.E6T2.roots80d
#check Binary73.E6T2.choices81
#check Binary73.E6T2.roots81a
#check Binary73.E6T2.roots81b
#check Binary73.E6T2.roots81c
#check Binary73.E6T2.roots81d
#check Binary73.E6T2.choices82
#check Binary73.E6T2.roots82a
#check Binary73.E6T2.roots82b
#check Binary73.E6T2.roots82c
#check Binary73.E6T2.roots82d
#check Binary73.E6T2.pass30

#print axioms Binary73.E6T2.choices80
#print axioms Binary73.E6T2.roots80a
#print axioms Binary73.E6T2.roots80b
#print axioms Binary73.E6T2.roots80c
#print axioms Binary73.E6T2.roots80d
#print axioms Binary73.E6T2.choices81
#print axioms Binary73.E6T2.roots81a
#print axioms Binary73.E6T2.roots81b
#print axioms Binary73.E6T2.roots81c
#print axioms Binary73.E6T2.roots81d
#print axioms Binary73.E6T2.choices82
#print axioms Binary73.E6T2.roots82a
#print axioms Binary73.E6T2.roots82b
#print axioms Binary73.E6T2.roots82c
#print axioms Binary73.E6T2.roots82d
#print axioms Binary73.E6T2.pass30

end Binary73.E6T2
