import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices9 : Binary73.F2E6.choices q9 = [[2,2,2,2,2,2,2],[3,1,2,2,3,1,2],[3,2,3,1,2,1,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots9a : ∀ s : Fin 7, Binary73.E6T2.test q9 (Binary73.F2E6.pinned q9 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots9b : ∀ s : Fin 7, Binary73.E6T2.test q9 (Binary73.F2E6.pinned q9 [3,1,2,2,3,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots9c : ∀ s : Fin 7, Binary73.E6T2.test q9 (Binary73.F2E6.pinned q9 [3,2,3,1,2,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots9d : ∀ s : Fin 7, Binary73.E6T2.test q9 (Binary73.F2E6.pinned q9 [2,1,3,1,3,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices10 : Binary73.F2E6.choices q10 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[3,2,3,1,2,1,2],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots10a : ∀ s : Fin 7, Binary73.E6T2.test q10 (Binary73.F2E6.pinned q10 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots10b : ∀ s : Fin 7, Binary73.E6T2.test q10 (Binary73.F2E6.pinned q10 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots10c : ∀ s : Fin 7, Binary73.E6T2.test q10 (Binary73.F2E6.pinned q10 [3,2,3,1,2,1,2]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots10d : ∀ s : Fin 7, Binary73.E6T2.test q10 (Binary73.F2E6.pinned q10 [3,1,2,1,2,2,3]) s
    ((![(2,1,9),(0,0,9),(2,2,9),(2,2,9),(0,0,9),(2,1,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices79 : Binary73.F2E6.choices q79 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots79a : ∀ s : Fin 7, Binary73.E6T2.test q79 (Binary73.F2E6.pinned q79 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots79b : ∀ s : Fin 7, Binary73.E6T2.test q79 (Binary73.F2E6.pinned q79 [2,1,3,2,2,1,3]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots79c : ∀ s : Fin 7, Binary73.E6T2.test q79 (Binary73.F2E6.pinned q79 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots79d : ∀ s : Fin 7, Binary73.E6T2.test q79 (Binary73.F2E6.pinned q79 [2,1,3,1,3,2,2]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass29 (q : Binary73.F2E2.Key) (hq : q ∈ block29) : Pass q := by
  simp only [block29,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices9] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots9a s⟩
    · exact fun s => ⟨_,roots9b s⟩
    · exact fun s => ⟨_,roots9c s⟩
    · exact fun s => ⟨_,roots9d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices10] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots10a s⟩
    · exact fun s => ⟨_,roots10b s⟩
    · exact fun s => ⟨_,roots10c s⟩
    · exact fun s => ⟨_,roots10d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices79] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots79a s⟩
    · exact fun s => ⟨_,roots79b s⟩
    · exact fun s => ⟨_,roots79c s⟩
    · exact fun s => ⟨_,roots79d s⟩

#check Binary73.E6T2.choices9
#check Binary73.E6T2.roots9a
#check Binary73.E6T2.roots9b
#check Binary73.E6T2.roots9c
#check Binary73.E6T2.roots9d
#check Binary73.E6T2.choices10
#check Binary73.E6T2.roots10a
#check Binary73.E6T2.roots10b
#check Binary73.E6T2.roots10c
#check Binary73.E6T2.roots10d
#check Binary73.E6T2.choices79
#check Binary73.E6T2.roots79a
#check Binary73.E6T2.roots79b
#check Binary73.E6T2.roots79c
#check Binary73.E6T2.roots79d
#check Binary73.E6T2.pass29

#print axioms Binary73.E6T2.choices9
#print axioms Binary73.E6T2.roots9a
#print axioms Binary73.E6T2.roots9b
#print axioms Binary73.E6T2.roots9c
#print axioms Binary73.E6T2.roots9d
#print axioms Binary73.E6T2.choices10
#print axioms Binary73.E6T2.roots10a
#print axioms Binary73.E6T2.roots10b
#print axioms Binary73.E6T2.roots10c
#print axioms Binary73.E6T2.roots10d
#print axioms Binary73.E6T2.choices79
#print axioms Binary73.E6T2.roots79a
#print axioms Binary73.E6T2.roots79b
#print axioms Binary73.E6T2.roots79c
#print axioms Binary73.E6T2.roots79d
#print axioms Binary73.E6T2.pass29

end Binary73.E6T2
