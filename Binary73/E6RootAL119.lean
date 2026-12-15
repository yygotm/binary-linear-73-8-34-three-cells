import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices293 : Binary73.F2E6.choices q293 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots293a : ∀ s : Fin 7, Binary73.E6T2.test q293 (Binary73.F2E6.pinned q293 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots293b : ∀ s : Fin 7, Binary73.E6T2.test q293 (Binary73.F2E6.pinned q293 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots293c : ∀ s : Fin 7, Binary73.E6T2.test q293 (Binary73.F2E6.pinned q293 [2,2,2,1,3,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots293d : ∀ s : Fin 7, Binary73.E6T2.test q293 (Binary73.F2E6.pinned q293 [2,1,3,1,3,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices294 : Binary73.F2E6.choices q294 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2],[2,2,2,0,2,0,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots294a : ∀ s : Fin 7, Binary73.E6T2.test q294 (Binary73.F2E6.pinned q294 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots294b : ∀ s : Fin 7, Binary73.E6T2.test q294 (Binary73.F2E6.pinned q294 [2,1,3,1,1,0,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots294c : ∀ s : Fin 7, Binary73.E6T2.test q294 (Binary73.F2E6.pinned q294 [2,2,2,0,2,0,2]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots294d : ∀ s : Fin 7, Binary73.E6T2.test q294 (Binary73.F2E6.pinned q294 [2,1,3,0,2,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,13),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices323 : Binary73.F2E6.choices q323 = [[3,1,2,2,3,1,2],[2,1,3,2,2,1,3],[3,2,3,1,2,1,2],[2,2,2,1,3,1,3]] := by decide +kernel
theorem roots323a : ∀ s : Fin 7, Binary73.E6T2.test q323 (Binary73.F2E6.pinned q323 [3,1,2,2,3,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots323b : ∀ s : Fin 7, Binary73.E6T2.test q323 (Binary73.F2E6.pinned q323 [2,1,3,2,2,1,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots323c : ∀ s : Fin 7, Binary73.E6T2.test q323 (Binary73.F2E6.pinned q323 [3,2,3,1,2,1,2]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots323d : ∀ s : Fin 7, Binary73.E6T2.test q323 (Binary73.F2E6.pinned q323 [2,2,2,1,3,1,3]) s
    ((![(2,1,3),(2,2,3),(2,2,3),(2,1,3),(2,1,3),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass37 (q : Binary73.F2E2.Key) (hq : q ∈ block37) : Pass q := by
  simp only [block37,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices293] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots293a s⟩
    · exact fun s => ⟨_,roots293b s⟩
    · exact fun s => ⟨_,roots293c s⟩
    · exact fun s => ⟨_,roots293d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices294] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots294a s⟩
    · exact fun s => ⟨_,roots294b s⟩
    · exact fun s => ⟨_,roots294c s⟩
    · exact fun s => ⟨_,roots294d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices323] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots323a s⟩
    · exact fun s => ⟨_,roots323b s⟩
    · exact fun s => ⟨_,roots323c s⟩
    · exact fun s => ⟨_,roots323d s⟩

#check Binary73.E6T2.choices293
#check Binary73.E6T2.roots293a
#check Binary73.E6T2.roots293b
#check Binary73.E6T2.roots293c
#check Binary73.E6T2.roots293d
#check Binary73.E6T2.choices294
#check Binary73.E6T2.roots294a
#check Binary73.E6T2.roots294b
#check Binary73.E6T2.roots294c
#check Binary73.E6T2.roots294d
#check Binary73.E6T2.choices323
#check Binary73.E6T2.roots323a
#check Binary73.E6T2.roots323b
#check Binary73.E6T2.roots323c
#check Binary73.E6T2.roots323d
#check Binary73.E6T2.pass37

#print axioms Binary73.E6T2.choices293
#print axioms Binary73.E6T2.roots293a
#print axioms Binary73.E6T2.roots293b
#print axioms Binary73.E6T2.roots293c
#print axioms Binary73.E6T2.roots293d
#print axioms Binary73.E6T2.choices294
#print axioms Binary73.E6T2.roots294a
#print axioms Binary73.E6T2.roots294b
#print axioms Binary73.E6T2.roots294c
#print axioms Binary73.E6T2.roots294d
#print axioms Binary73.E6T2.choices323
#print axioms Binary73.E6T2.roots323a
#print axioms Binary73.E6T2.roots323b
#print axioms Binary73.E6T2.roots323c
#print axioms Binary73.E6T2.roots323d
#print axioms Binary73.E6T2.pass37

end Binary73.E6T2
