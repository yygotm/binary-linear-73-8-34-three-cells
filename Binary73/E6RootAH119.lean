import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices177 : Binary73.F2E6.choices q177 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots177a : ∀ s : Fin 7, Binary73.E6T2.test q177 (Binary73.F2E6.pinned q177 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots177b : ∀ s : Fin 7, Binary73.E6T2.test q177 (Binary73.F2E6.pinned q177 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots177c : ∀ s : Fin 7, Binary73.E6T2.test q177 (Binary73.F2E6.pinned q177 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots177d : ∀ s : Fin 7, Binary73.E6T2.test q177 (Binary73.F2E6.pinned q177 [2,1,3,1,3,2,2]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices178 : Binary73.F2E6.choices q178 = [[2,1,1,2,2,1,1],[2,0,2,2,2,0,2],[2,1,1,1,3,0,2],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots178a : ∀ s : Fin 7, Binary73.E6T2.test q178 (Binary73.F2E6.pinned q178 [2,1,1,2,2,1,1]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots178b : ∀ s : Fin 7, Binary73.E6T2.test q178 (Binary73.F2E6.pinned q178 [2,0,2,2,2,0,2]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots178c : ∀ s : Fin 7, Binary73.E6T2.test q178 (Binary73.F2E6.pinned q178 [2,1,1,1,3,0,2]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots178d : ∀ s : Fin 7, Binary73.E6T2.test q178 (Binary73.F2E6.pinned q178 [2,0,2,1,3,1,1]) s
    ((![(2,1,9),(0,0,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices179 : Binary73.F2E6.choices q179 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots179a : ∀ s : Fin 7, Binary73.E6T2.test q179 (Binary73.F2E6.pinned q179 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots179b : ∀ s : Fin 7, Binary73.E6T2.test q179 (Binary73.F2E6.pinned q179 [2,1,3,2,2,1,3]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots179c : ∀ s : Fin 7, Binary73.E6T2.test q179 (Binary73.F2E6.pinned q179 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots179d : ∀ s : Fin 7, Binary73.E6T2.test q179 (Binary73.F2E6.pinned q179 [2,1,3,1,3,2,2]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass33 (q : Binary73.F2E2.Key) (hq : q ∈ block33) : Pass q := by
  simp only [block33,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices177] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots177a s⟩
    · exact fun s => ⟨_,roots177b s⟩
    · exact fun s => ⟨_,roots177c s⟩
    · exact fun s => ⟨_,roots177d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices178] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots178a s⟩
    · exact fun s => ⟨_,roots178b s⟩
    · exact fun s => ⟨_,roots178c s⟩
    · exact fun s => ⟨_,roots178d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices179] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots179a s⟩
    · exact fun s => ⟨_,roots179b s⟩
    · exact fun s => ⟨_,roots179c s⟩
    · exact fun s => ⟨_,roots179d s⟩

#check Binary73.E6T2.choices177
#check Binary73.E6T2.roots177a
#check Binary73.E6T2.roots177b
#check Binary73.E6T2.roots177c
#check Binary73.E6T2.roots177d
#check Binary73.E6T2.choices178
#check Binary73.E6T2.roots178a
#check Binary73.E6T2.roots178b
#check Binary73.E6T2.roots178c
#check Binary73.E6T2.roots178d
#check Binary73.E6T2.choices179
#check Binary73.E6T2.roots179a
#check Binary73.E6T2.roots179b
#check Binary73.E6T2.roots179c
#check Binary73.E6T2.roots179d
#check Binary73.E6T2.pass33

#print axioms Binary73.E6T2.choices177
#print axioms Binary73.E6T2.roots177a
#print axioms Binary73.E6T2.roots177b
#print axioms Binary73.E6T2.roots177c
#print axioms Binary73.E6T2.roots177d
#print axioms Binary73.E6T2.choices178
#print axioms Binary73.E6T2.roots178a
#print axioms Binary73.E6T2.roots178b
#print axioms Binary73.E6T2.roots178c
#print axioms Binary73.E6T2.roots178d
#print axioms Binary73.E6T2.choices179
#print axioms Binary73.E6T2.roots179a
#print axioms Binary73.E6T2.roots179b
#print axioms Binary73.E6T2.roots179c
#print axioms Binary73.E6T2.roots179d
#print axioms Binary73.E6T2.pass33

end Binary73.E6T2
