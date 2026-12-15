import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices315 : Binary73.F2E6.choices q315 = [[2,2,2,2,2,2,2],[3,1,2,1,2,2,3]] := by decide +kernel
theorem roots315a : ∀ s : Fin 7, Binary73.E6T2.test q315 (Binary73.F2E6.pinned q315 [2,2,2,2,2,2,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots315b : ∀ s : Fin 7, Binary73.E6T2.test q315 (Binary73.F2E6.pinned q315 [3,1,2,1,2,2,3]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices316 : Binary73.F2E6.choices q316 = [[3,2,3,1,2,1,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots316a : ∀ s : Fin 7, Binary73.E6T2.test q316 (Binary73.F2E6.pinned q316 [3,2,3,1,2,1,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots316b : ∀ s : Fin 7, Binary73.E6T2.test q316 (Binary73.F2E6.pinned q316 [2,1,3,0,2,1,1]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices317 : Binary73.F2E6.choices q317 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots317a : ∀ s : Fin 7, Binary73.E6T2.test q317 (Binary73.F2E6.pinned q317 [2,2,2,2,2,2,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots317b : ∀ s : Fin 7, Binary73.E6T2.test q317 (Binary73.F2E6.pinned q317 [2,1,3,1,3,2,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices318 : Binary73.F2E6.choices q318 = [[3,2,3,1,2,1,2],[3,1,2,0,1,1,2]] := by decide +kernel
theorem roots318a : ∀ s : Fin 7, Binary73.E6T2.test q318 (Binary73.F2E6.pinned q318 [3,2,3,1,2,1,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots318b : ∀ s : Fin 7, Binary73.E6T2.test q318 (Binary73.F2E6.pinned q318 [3,1,2,0,1,1,2]) s
    ((![(2,1,1),(3,2,1),(0,0,11),(2,1,8),(2,1,8),(2,1,1),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass26 (q : Binary73.F2E2.Key) (hq : q ∈ block26) : Pass q := by
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices315] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots315a s⟩
    · exact fun s => ⟨_,roots315b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices316] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots316a s⟩
    · exact fun s => ⟨_,roots316b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices317] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots317a s⟩
    · exact fun s => ⟨_,roots317b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices318] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots318a s⟩
    · exact fun s => ⟨_,roots318b s⟩

#check Binary73.E6T2.choices315
#check Binary73.E6T2.roots315a
#check Binary73.E6T2.roots315b
#check Binary73.E6T2.choices316
#check Binary73.E6T2.roots316a
#check Binary73.E6T2.roots316b
#check Binary73.E6T2.choices317
#check Binary73.E6T2.roots317a
#check Binary73.E6T2.roots317b
#check Binary73.E6T2.choices318
#check Binary73.E6T2.roots318a
#check Binary73.E6T2.roots318b
#check Binary73.E6T2.pass26

#print axioms Binary73.E6T2.choices315
#print axioms Binary73.E6T2.roots315a
#print axioms Binary73.E6T2.roots315b
#print axioms Binary73.E6T2.choices316
#print axioms Binary73.E6T2.roots316a
#print axioms Binary73.E6T2.roots316b
#print axioms Binary73.E6T2.choices317
#print axioms Binary73.E6T2.roots317a
#print axioms Binary73.E6T2.roots317b
#print axioms Binary73.E6T2.choices318
#print axioms Binary73.E6T2.roots318a
#print axioms Binary73.E6T2.roots318b
#print axioms Binary73.E6T2.pass26

end Binary73.E6T2
