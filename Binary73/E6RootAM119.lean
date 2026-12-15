import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices324 : Binary73.F2E6.choices q324 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,0,1,1,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots324a : ∀ s : Fin 7, Binary73.E6T2.test q324 (Binary73.F2E6.pinned q324 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots324b : ∀ s : Fin 7, Binary73.E6T2.test q324 (Binary73.F2E6.pinned q324 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots324c : ∀ s : Fin 7, Binary73.E6T2.test q324 (Binary73.F2E6.pinned q324 [3,1,2,0,1,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots324d : ∀ s : Fin 7, Binary73.E6T2.test q324 (Binary73.F2E6.pinned q324 [2,1,3,0,2,1,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices325 : Binary73.F2E6.choices q325 = [[3,1,2,2,3,1,2],[2,1,3,2,2,1,3],[3,2,3,1,2,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots325a : ∀ s : Fin 7, Binary73.E6T2.test q325 (Binary73.F2E6.pinned q325 [3,1,2,2,3,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots325b : ∀ s : Fin 7, Binary73.E6T2.test q325 (Binary73.F2E6.pinned q325 [2,1,3,2,2,1,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots325c : ∀ s : Fin 7, Binary73.E6T2.test q325 (Binary73.F2E6.pinned q325 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots325d : ∀ s : Fin 7, Binary73.E6T2.test q325 (Binary73.F2E6.pinned q325 [2,2,2,1,3,1,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices326 : Binary73.F2E6.choices q326 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,0,1,1,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots326a : ∀ s : Fin 7, Binary73.E6T2.test q326 (Binary73.F2E6.pinned q326 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots326b : ∀ s : Fin 7, Binary73.E6T2.test q326 (Binary73.F2E6.pinned q326 [2,2,2,1,1,1,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots326c : ∀ s : Fin 7, Binary73.E6T2.test q326 (Binary73.F2E6.pinned q326 [3,1,2,0,1,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots326d : ∀ s : Fin 7, Binary73.E6T2.test q326 (Binary73.F2E6.pinned q326 [2,1,3,0,2,1,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,4,11),(3,4,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass38 (q : Binary73.F2E2.Key) (hq : q ∈ block38) : Pass q := by
  simp only [block38,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices324] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots324a s⟩
    · exact fun s => ⟨_,roots324b s⟩
    · exact fun s => ⟨_,roots324c s⟩
    · exact fun s => ⟨_,roots324d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices325] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots325a s⟩
    · exact fun s => ⟨_,roots325b s⟩
    · exact fun s => ⟨_,roots325c s⟩
    · exact fun s => ⟨_,roots325d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices326] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots326a s⟩
    · exact fun s => ⟨_,roots326b s⟩
    · exact fun s => ⟨_,roots326c s⟩
    · exact fun s => ⟨_,roots326d s⟩

#check Binary73.E6T2.choices324
#check Binary73.E6T2.roots324a
#check Binary73.E6T2.roots324b
#check Binary73.E6T2.roots324c
#check Binary73.E6T2.roots324d
#check Binary73.E6T2.choices325
#check Binary73.E6T2.roots325a
#check Binary73.E6T2.roots325b
#check Binary73.E6T2.roots325c
#check Binary73.E6T2.roots325d
#check Binary73.E6T2.choices326
#check Binary73.E6T2.roots326a
#check Binary73.E6T2.roots326b
#check Binary73.E6T2.roots326c
#check Binary73.E6T2.roots326d
#check Binary73.E6T2.pass38

#print axioms Binary73.E6T2.choices324
#print axioms Binary73.E6T2.roots324a
#print axioms Binary73.E6T2.roots324b
#print axioms Binary73.E6T2.roots324c
#print axioms Binary73.E6T2.roots324d
#print axioms Binary73.E6T2.choices325
#print axioms Binary73.E6T2.roots325a
#print axioms Binary73.E6T2.roots325b
#print axioms Binary73.E6T2.roots325c
#print axioms Binary73.E6T2.roots325d
#print axioms Binary73.E6T2.choices326
#print axioms Binary73.E6T2.roots326a
#print axioms Binary73.E6T2.roots326b
#print axioms Binary73.E6T2.roots326c
#print axioms Binary73.E6T2.roots326d
#print axioms Binary73.E6T2.pass38

end Binary73.E6T2
