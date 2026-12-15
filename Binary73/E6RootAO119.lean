import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices334 : Binary73.F2E6.choices q334 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,0,1,1,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots334a : ∀ s : Fin 7, Binary73.E6T2.test q334 (Binary73.F2E6.pinned q334 [3,2,3,1,2,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots334b : ∀ s : Fin 7, Binary73.E6T2.test q334 (Binary73.F2E6.pinned q334 [2,2,2,1,1,1,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots334c : ∀ s : Fin 7, Binary73.E6T2.test q334 (Binary73.F2E6.pinned q334 [3,1,2,0,1,1,2]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots334d : ∀ s : Fin 7, Binary73.E6T2.test q334 (Binary73.F2E6.pinned q334 [2,1,3,0,2,1,1]) s
    ((![(0,0,11),(0,0,11),(0,0,11),(2,1,11),(2,1,11),(3,6,11),(3,6,11)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices343 : Binary73.F2E6.choices q343 = [[3,2,3,1,2,1,2],[2,2,2,1,3,1,3],[3,1,2,1,2,2,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots343a : ∀ s : Fin 7, Binary73.E6T2.test q343 (Binary73.F2E6.pinned q343 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots343b : ∀ s : Fin 7, Binary73.E6T2.test q343 (Binary73.F2E6.pinned q343 [2,2,2,1,3,1,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots343c : ∀ s : Fin 7, Binary73.E6T2.test q343 (Binary73.F2E6.pinned q343 [3,1,2,1,2,2,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots343d : ∀ s : Fin 7, Binary73.E6T2.test q343 (Binary73.F2E6.pinned q343 [2,1,3,1,3,2,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices344 : Binary73.F2E6.choices q344 = [[3,2,3,1,2,1,2],[2,2,2,1,1,1,1],[3,1,2,1,2,0,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots344a : ∀ s : Fin 7, Binary73.E6T2.test q344 (Binary73.F2E6.pinned q344 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots344b : ∀ s : Fin 7, Binary73.E6T2.test q344 (Binary73.F2E6.pinned q344 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots344c : ∀ s : Fin 7, Binary73.E6T2.test q344 (Binary73.F2E6.pinned q344 [3,1,2,1,2,0,1]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots344d : ∀ s : Fin 7, Binary73.E6T2.test q344 (Binary73.F2E6.pinned q344 [2,1,3,1,1,0,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass40 (q : Binary73.F2E2.Key) (hq : q ∈ block40) : Pass q := by
  simp only [block40,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices334] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots334a s⟩
    · exact fun s => ⟨_,roots334b s⟩
    · exact fun s => ⟨_,roots334c s⟩
    · exact fun s => ⟨_,roots334d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices343] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots343a s⟩
    · exact fun s => ⟨_,roots343b s⟩
    · exact fun s => ⟨_,roots343c s⟩
    · exact fun s => ⟨_,roots343d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices344] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots344a s⟩
    · exact fun s => ⟨_,roots344b s⟩
    · exact fun s => ⟨_,roots344c s⟩
    · exact fun s => ⟨_,roots344d s⟩

#check Binary73.E6T2.choices334
#check Binary73.E6T2.roots334a
#check Binary73.E6T2.roots334b
#check Binary73.E6T2.roots334c
#check Binary73.E6T2.roots334d
#check Binary73.E6T2.choices343
#check Binary73.E6T2.roots343a
#check Binary73.E6T2.roots343b
#check Binary73.E6T2.roots343c
#check Binary73.E6T2.roots343d
#check Binary73.E6T2.choices344
#check Binary73.E6T2.roots344a
#check Binary73.E6T2.roots344b
#check Binary73.E6T2.roots344c
#check Binary73.E6T2.roots344d
#check Binary73.E6T2.pass40

#print axioms Binary73.E6T2.choices334
#print axioms Binary73.E6T2.roots334a
#print axioms Binary73.E6T2.roots334b
#print axioms Binary73.E6T2.roots334c
#print axioms Binary73.E6T2.roots334d
#print axioms Binary73.E6T2.choices343
#print axioms Binary73.E6T2.roots343a
#print axioms Binary73.E6T2.roots343b
#print axioms Binary73.E6T2.roots343c
#print axioms Binary73.E6T2.roots343d
#print axioms Binary73.E6T2.choices344
#print axioms Binary73.E6T2.roots344a
#print axioms Binary73.E6T2.roots344b
#print axioms Binary73.E6T2.roots344c
#print axioms Binary73.E6T2.roots344d
#print axioms Binary73.E6T2.pass40

end Binary73.E6T2
