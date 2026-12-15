import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices98 : Binary73.F2E6.choices q98 = [[2,1,1,1,1,2,2],[2,0,2,1,1,1,3],[2,1,1,0,2,1,3],[2,0,2,0,2,2,2]] := by decide +kernel
theorem roots98a : ∀ s : Fin 7, Binary73.E6T2.test q98 (Binary73.F2E6.pinned q98 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots98b : ∀ s : Fin 7, Binary73.E6T2.test q98 (Binary73.F2E6.pinned q98 [2,0,2,1,1,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots98c : ∀ s : Fin 7, Binary73.E6T2.test q98 (Binary73.F2E6.pinned q98 [2,1,1,0,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots98d : ∀ s : Fin 7, Binary73.E6T2.test q98 (Binary73.F2E6.pinned q98 [2,0,2,0,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices175 : Binary73.F2E6.choices q175 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots175a : ∀ s : Fin 7, Binary73.E6T2.test q175 (Binary73.F2E6.pinned q175 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots175b : ∀ s : Fin 7, Binary73.E6T2.test q175 (Binary73.F2E6.pinned q175 [2,1,3,2,2,1,3]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots175c : ∀ s : Fin 7, Binary73.E6T2.test q175 (Binary73.F2E6.pinned q175 [2,2,2,1,3,1,3]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots175d : ∀ s : Fin 7, Binary73.E6T2.test q175 (Binary73.F2E6.pinned q175 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices176 : Binary73.F2E6.choices q176 = [[2,1,1,2,2,1,1],[2,0,2,2,2,0,2],[2,1,1,1,3,0,2],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots176a : ∀ s : Fin 7, Binary73.E6T2.test q176 (Binary73.F2E6.pinned q176 [2,1,1,2,2,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots176b : ∀ s : Fin 7, Binary73.E6T2.test q176 (Binary73.F2E6.pinned q176 [2,0,2,2,2,0,2]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots176c : ∀ s : Fin 7, Binary73.E6T2.test q176 (Binary73.F2E6.pinned q176 [2,1,1,1,3,0,2]) s
    ((![(0,0,13),(0,0,5),(0,0,13),(0,0,13),(0,0,13),(0,0,13),(0,0,13)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots176d : ∀ s : Fin 7, Binary73.E6T2.test q176 (Binary73.F2E6.pinned q176 [2,0,2,1,3,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass32 (q : Binary73.F2E2.Key) (hq : q ∈ block32) : Pass q := by
  simp only [block32,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices98] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots98a s⟩
    · exact fun s => ⟨_,roots98b s⟩
    · exact fun s => ⟨_,roots98c s⟩
    · exact fun s => ⟨_,roots98d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices175] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots175a s⟩
    · exact fun s => ⟨_,roots175b s⟩
    · exact fun s => ⟨_,roots175c s⟩
    · exact fun s => ⟨_,roots175d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices176] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots176a s⟩
    · exact fun s => ⟨_,roots176b s⟩
    · exact fun s => ⟨_,roots176c s⟩
    · exact fun s => ⟨_,roots176d s⟩

#check Binary73.E6T2.choices98
#check Binary73.E6T2.roots98a
#check Binary73.E6T2.roots98b
#check Binary73.E6T2.roots98c
#check Binary73.E6T2.roots98d
#check Binary73.E6T2.choices175
#check Binary73.E6T2.roots175a
#check Binary73.E6T2.roots175b
#check Binary73.E6T2.roots175c
#check Binary73.E6T2.roots175d
#check Binary73.E6T2.choices176
#check Binary73.E6T2.roots176a
#check Binary73.E6T2.roots176b
#check Binary73.E6T2.roots176c
#check Binary73.E6T2.roots176d
#check Binary73.E6T2.pass32

#print axioms Binary73.E6T2.choices98
#print axioms Binary73.E6T2.roots98a
#print axioms Binary73.E6T2.roots98b
#print axioms Binary73.E6T2.roots98c
#print axioms Binary73.E6T2.roots98d
#print axioms Binary73.E6T2.choices175
#print axioms Binary73.E6T2.roots175a
#print axioms Binary73.E6T2.roots175b
#print axioms Binary73.E6T2.roots175c
#print axioms Binary73.E6T2.roots175d
#print axioms Binary73.E6T2.choices176
#print axioms Binary73.E6T2.roots176a
#print axioms Binary73.E6T2.roots176b
#print axioms Binary73.E6T2.roots176c
#print axioms Binary73.E6T2.roots176d
#print axioms Binary73.E6T2.pass32

end Binary73.E6T2
