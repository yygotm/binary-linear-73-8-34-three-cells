import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices345 : Binary73.F2E6.choices q345 = [[3,2,3,1,2,1,2],[2,2,2,1,3,1,3],[3,1,2,1,2,2,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots345a : ∀ s : Fin 7, Binary73.E6T2.test q345 (Binary73.F2E6.pinned q345 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots345b : ∀ s : Fin 7, Binary73.E6T2.test q345 (Binary73.F2E6.pinned q345 [2,2,2,1,3,1,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots345c : ∀ s : Fin 7, Binary73.E6T2.test q345 (Binary73.F2E6.pinned q345 [3,1,2,1,2,2,3]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots345d : ∀ s : Fin 7, Binary73.E6T2.test q345 (Binary73.F2E6.pinned q345 [2,1,3,1,3,2,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices346 : Binary73.F2E6.choices q346 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,1,2,0,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots346a : ∀ s : Fin 7, Binary73.E6T2.test q346 (Binary73.F2E6.pinned q346 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots346b : ∀ s : Fin 7, Binary73.E6T2.test q346 (Binary73.F2E6.pinned q346 [2,2,2,1,1,1,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots346c : ∀ s : Fin 7, Binary73.E6T2.test q346 (Binary73.F2E6.pinned q346 [3,1,2,1,2,0,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots346d : ∀ s : Fin 7, Binary73.E6T2.test q346 (Binary73.F2E6.pinned q346 [2,1,3,1,1,0,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,12,11),(3,12,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices347 : Binary73.F2E6.choices q347 = [[3,2,3,1,2,1,2],[2,2,2,1,3,1,3],[3,1,2,1,2,2,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots347a : ∀ s : Fin 7, Binary73.E6T2.test q347 (Binary73.F2E6.pinned q347 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots347b : ∀ s : Fin 7, Binary73.E6T2.test q347 (Binary73.F2E6.pinned q347 [2,2,2,1,3,1,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots347c : ∀ s : Fin 7, Binary73.E6T2.test q347 (Binary73.F2E6.pinned q347 [3,1,2,1,2,2,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots347d : ∀ s : Fin 7, Binary73.E6T2.test q347 (Binary73.F2E6.pinned q347 [2,1,3,1,3,2,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass41 (q : Binary73.F2E2.Key) (hq : q ∈ block41) : Pass q := by
  simp only [block41,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices345] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots345a s⟩
    · exact fun s => ⟨_,roots345b s⟩
    · exact fun s => ⟨_,roots345c s⟩
    · exact fun s => ⟨_,roots345d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices346] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots346a s⟩
    · exact fun s => ⟨_,roots346b s⟩
    · exact fun s => ⟨_,roots346c s⟩
    · exact fun s => ⟨_,roots346d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices347] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots347a s⟩
    · exact fun s => ⟨_,roots347b s⟩
    · exact fun s => ⟨_,roots347c s⟩
    · exact fun s => ⟨_,roots347d s⟩

#check Binary73.E6T2.choices345
#check Binary73.E6T2.roots345a
#check Binary73.E6T2.roots345b
#check Binary73.E6T2.roots345c
#check Binary73.E6T2.roots345d
#check Binary73.E6T2.choices346
#check Binary73.E6T2.roots346a
#check Binary73.E6T2.roots346b
#check Binary73.E6T2.roots346c
#check Binary73.E6T2.roots346d
#check Binary73.E6T2.choices347
#check Binary73.E6T2.roots347a
#check Binary73.E6T2.roots347b
#check Binary73.E6T2.roots347c
#check Binary73.E6T2.roots347d
#check Binary73.E6T2.pass41

#print axioms Binary73.E6T2.choices345
#print axioms Binary73.E6T2.roots345a
#print axioms Binary73.E6T2.roots345b
#print axioms Binary73.E6T2.roots345c
#print axioms Binary73.E6T2.roots345d
#print axioms Binary73.E6T2.choices346
#print axioms Binary73.E6T2.roots346a
#print axioms Binary73.E6T2.roots346b
#print axioms Binary73.E6T2.roots346c
#print axioms Binary73.E6T2.roots346d
#print axioms Binary73.E6T2.choices347
#print axioms Binary73.E6T2.roots347a
#print axioms Binary73.E6T2.roots347b
#print axioms Binary73.E6T2.roots347c
#print axioms Binary73.E6T2.roots347d
#print axioms Binary73.E6T2.pass41

end Binary73.E6T2
