import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices95 : Binary73.F2E6.choices q95 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots95a : ∀ s : Fin 7, Binary73.E6T2.test q95 (Binary73.F2E6.pinned q95 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots95b : ∀ s : Fin 7, Binary73.E6T2.test q95 (Binary73.F2E6.pinned q95 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots95c : ∀ s : Fin 7, Binary73.E6T2.test q95 (Binary73.F2E6.pinned q95 [2,2,2,1,3,1,3]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots95d : ∀ s : Fin 7, Binary73.E6T2.test q95 (Binary73.F2E6.pinned q95 [2,1,3,1,3,2,2]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices96 : Binary73.F2E6.choices q96 = [[2,1,1,1,1,2,2],[2,0,2,1,1,1,3],[2,1,1,0,2,1,3],[2,0,2,0,2,2,2]] := by decide +kernel
theorem roots96a : ∀ s : Fin 7, Binary73.E6T2.test q96 (Binary73.F2E6.pinned q96 [2,1,1,1,1,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots96b : ∀ s : Fin 7, Binary73.E6T2.test q96 (Binary73.F2E6.pinned q96 [2,0,2,1,1,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots96c : ∀ s : Fin 7, Binary73.E6T2.test q96 (Binary73.F2E6.pinned q96 [2,1,1,0,2,1,3]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots96d : ∀ s : Fin 7, Binary73.E6T2.test q96 (Binary73.F2E6.pinned q96 [2,0,2,0,2,2,2]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices97 : Binary73.F2E6.choices q97 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots97a : ∀ s : Fin 7, Binary73.E6T2.test q97 (Binary73.F2E6.pinned q97 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots97b : ∀ s : Fin 7, Binary73.E6T2.test q97 (Binary73.F2E6.pinned q97 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots97c : ∀ s : Fin 7, Binary73.E6T2.test q97 (Binary73.F2E6.pinned q97 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots97d : ∀ s : Fin 7, Binary73.E6T2.test q97 (Binary73.F2E6.pinned q97 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass31 (q : Binary73.F2E2.Key) (hq : q ∈ block31) : Pass q := by
  simp only [block31,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices95] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots95a s⟩
    · exact fun s => ⟨_,roots95b s⟩
    · exact fun s => ⟨_,roots95c s⟩
    · exact fun s => ⟨_,roots95d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices96] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots96a s⟩
    · exact fun s => ⟨_,roots96b s⟩
    · exact fun s => ⟨_,roots96c s⟩
    · exact fun s => ⟨_,roots96d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices97] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots97a s⟩
    · exact fun s => ⟨_,roots97b s⟩
    · exact fun s => ⟨_,roots97c s⟩
    · exact fun s => ⟨_,roots97d s⟩

#check Binary73.E6T2.choices95
#check Binary73.E6T2.roots95a
#check Binary73.E6T2.roots95b
#check Binary73.E6T2.roots95c
#check Binary73.E6T2.roots95d
#check Binary73.E6T2.choices96
#check Binary73.E6T2.roots96a
#check Binary73.E6T2.roots96b
#check Binary73.E6T2.roots96c
#check Binary73.E6T2.roots96d
#check Binary73.E6T2.choices97
#check Binary73.E6T2.roots97a
#check Binary73.E6T2.roots97b
#check Binary73.E6T2.roots97c
#check Binary73.E6T2.roots97d
#check Binary73.E6T2.pass31

#print axioms Binary73.E6T2.choices95
#print axioms Binary73.E6T2.roots95a
#print axioms Binary73.E6T2.roots95b
#print axioms Binary73.E6T2.roots95c
#print axioms Binary73.E6T2.roots95d
#print axioms Binary73.E6T2.choices96
#print axioms Binary73.E6T2.roots96a
#print axioms Binary73.E6T2.roots96b
#print axioms Binary73.E6T2.roots96c
#print axioms Binary73.E6T2.roots96d
#print axioms Binary73.E6T2.choices97
#print axioms Binary73.E6T2.roots97a
#print axioms Binary73.E6T2.roots97b
#print axioms Binary73.E6T2.roots97c
#print axioms Binary73.E6T2.roots97d
#print axioms Binary73.E6T2.pass31

end Binary73.E6T2
