import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices6 : Binary73.F2E6.choices q6 = [[2,2,2,2,2,2,2],[3,1,2,2,3,1,2],[3,2,3,1,2,1,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots6a : ∀ s : Fin 7, Binary73.E6T2.test q6 (Binary73.F2E6.pinned q6 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots6b : ∀ s : Fin 7, Binary73.E6T2.test q6 (Binary73.F2E6.pinned q6 [3,1,2,2,3,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots6c : ∀ s : Fin 7, Binary73.E6T2.test q6 (Binary73.F2E6.pinned q6 [3,2,3,1,2,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots6d : ∀ s : Fin 7, Binary73.E6T2.test q6 (Binary73.F2E6.pinned q6 [2,1,3,1,3,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices7 : Binary73.F2E6.choices q7 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots7a : ∀ s : Fin 7, Binary73.E6T2.test q7 (Binary73.F2E6.pinned q7 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots7b : ∀ s : Fin 7, Binary73.E6T2.test q7 (Binary73.F2E6.pinned q7 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots7c : ∀ s : Fin 7, Binary73.E6T2.test q7 (Binary73.F2E6.pinned q7 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots7d : ∀ s : Fin 7, Binary73.E6T2.test q7 (Binary73.F2E6.pinned q7 [2,1,3,1,3,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices8 : Binary73.F2E6.choices q8 = [[2,2,2,2,2,2,2],[3,1,2,2,3,1,2],[2,2,2,1,3,1,3],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots8a : ∀ s : Fin 7, Binary73.E6T2.test q8 (Binary73.F2E6.pinned q8 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots8b : ∀ s : Fin 7, Binary73.E6T2.test q8 (Binary73.F2E6.pinned q8 [3,1,2,2,3,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots8c : ∀ s : Fin 7, Binary73.E6T2.test q8 (Binary73.F2E6.pinned q8 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots8d : ∀ s : Fin 7, Binary73.E6T2.test q8 (Binary73.F2E6.pinned q8 [3,1,2,1,2,2,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass28 (q : Binary73.F2E2.Key) (hq : q ∈ block28) : Pass q := by
  simp only [block28,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices6] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots6a s⟩
    · exact fun s => ⟨_,roots6b s⟩
    · exact fun s => ⟨_,roots6c s⟩
    · exact fun s => ⟨_,roots6d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices7] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots7a s⟩
    · exact fun s => ⟨_,roots7b s⟩
    · exact fun s => ⟨_,roots7c s⟩
    · exact fun s => ⟨_,roots7d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices8] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots8a s⟩
    · exact fun s => ⟨_,roots8b s⟩
    · exact fun s => ⟨_,roots8c s⟩
    · exact fun s => ⟨_,roots8d s⟩

#check Binary73.E6T2.choices6
#check Binary73.E6T2.roots6a
#check Binary73.E6T2.roots6b
#check Binary73.E6T2.roots6c
#check Binary73.E6T2.roots6d
#check Binary73.E6T2.choices7
#check Binary73.E6T2.roots7a
#check Binary73.E6T2.roots7b
#check Binary73.E6T2.roots7c
#check Binary73.E6T2.roots7d
#check Binary73.E6T2.choices8
#check Binary73.E6T2.roots8a
#check Binary73.E6T2.roots8b
#check Binary73.E6T2.roots8c
#check Binary73.E6T2.roots8d
#check Binary73.E6T2.pass28

#print axioms Binary73.E6T2.choices6
#print axioms Binary73.E6T2.roots6a
#print axioms Binary73.E6T2.roots6b
#print axioms Binary73.E6T2.roots6c
#print axioms Binary73.E6T2.roots6d
#print axioms Binary73.E6T2.choices7
#print axioms Binary73.E6T2.roots7a
#print axioms Binary73.E6T2.roots7b
#print axioms Binary73.E6T2.roots7c
#print axioms Binary73.E6T2.roots7d
#print axioms Binary73.E6T2.choices8
#print axioms Binary73.E6T2.roots8a
#print axioms Binary73.E6T2.roots8b
#print axioms Binary73.E6T2.roots8c
#print axioms Binary73.E6T2.roots8d
#print axioms Binary73.E6T2.pass28

end Binary73.E6T2
