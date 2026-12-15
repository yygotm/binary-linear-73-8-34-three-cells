import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices3 : Binary73.F2E6.choices q3 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots3a : ∀ s : Fin 7, Binary73.E6T2.test q3 (Binary73.F2E6.pinned q3 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots3b : ∀ s : Fin 7, Binary73.E6T2.test q3 (Binary73.F2E6.pinned q3 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots3c : ∀ s : Fin 7, Binary73.E6T2.test q3 (Binary73.F2E6.pinned q3 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots3d : ∀ s : Fin 7, Binary73.E6T2.test q3 (Binary73.F2E6.pinned q3 [2,1,3,1,3,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices4 : Binary73.F2E6.choices q4 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[3,2,3,1,2,1,2],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots4a : ∀ s : Fin 7, Binary73.E6T2.test q4 (Binary73.F2E6.pinned q4 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots4b : ∀ s : Fin 7, Binary73.E6T2.test q4 (Binary73.F2E6.pinned q4 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots4c : ∀ s : Fin 7, Binary73.E6T2.test q4 (Binary73.F2E6.pinned q4 [3,2,3,1,2,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots4d : ∀ s : Fin 7, Binary73.E6T2.test q4 (Binary73.F2E6.pinned q4 [3,1,2,1,2,2,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices5 : Binary73.F2E6.choices q5 = [[2,2,2,2,2,2,2],[3,1,2,2,3,1,2],[2,2,2,1,3,1,3],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots5a : ∀ s : Fin 7, Binary73.E6T2.test q5 (Binary73.F2E6.pinned q5 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots5b : ∀ s : Fin 7, Binary73.E6T2.test q5 (Binary73.F2E6.pinned q5 [3,1,2,2,3,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots5c : ∀ s : Fin 7, Binary73.E6T2.test q5 (Binary73.F2E6.pinned q5 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots5d : ∀ s : Fin 7, Binary73.E6T2.test q5 (Binary73.F2E6.pinned q5 [3,1,2,1,2,2,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass27 (q : Binary73.F2E2.Key) (hq : q ∈ block27) : Pass q := by
  simp only [block27,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices3] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots3a s⟩
    · exact fun s => ⟨_,roots3b s⟩
    · exact fun s => ⟨_,roots3c s⟩
    · exact fun s => ⟨_,roots3d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices4] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots4a s⟩
    · exact fun s => ⟨_,roots4b s⟩
    · exact fun s => ⟨_,roots4c s⟩
    · exact fun s => ⟨_,roots4d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices5] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots5a s⟩
    · exact fun s => ⟨_,roots5b s⟩
    · exact fun s => ⟨_,roots5c s⟩
    · exact fun s => ⟨_,roots5d s⟩

#check Binary73.E6T2.choices3
#check Binary73.E6T2.roots3a
#check Binary73.E6T2.roots3b
#check Binary73.E6T2.roots3c
#check Binary73.E6T2.roots3d
#check Binary73.E6T2.choices4
#check Binary73.E6T2.roots4a
#check Binary73.E6T2.roots4b
#check Binary73.E6T2.roots4c
#check Binary73.E6T2.roots4d
#check Binary73.E6T2.choices5
#check Binary73.E6T2.roots5a
#check Binary73.E6T2.roots5b
#check Binary73.E6T2.roots5c
#check Binary73.E6T2.roots5d
#check Binary73.E6T2.pass27

#print axioms Binary73.E6T2.choices3
#print axioms Binary73.E6T2.roots3a
#print axioms Binary73.E6T2.roots3b
#print axioms Binary73.E6T2.roots3c
#print axioms Binary73.E6T2.roots3d
#print axioms Binary73.E6T2.choices4
#print axioms Binary73.E6T2.roots4a
#print axioms Binary73.E6T2.roots4b
#print axioms Binary73.E6T2.roots4c
#print axioms Binary73.E6T2.roots4d
#print axioms Binary73.E6T2.choices5
#print axioms Binary73.E6T2.roots5a
#print axioms Binary73.E6T2.roots5b
#print axioms Binary73.E6T2.roots5c
#print axioms Binary73.E6T2.roots5d
#print axioms Binary73.E6T2.pass27

end Binary73.E6T2
