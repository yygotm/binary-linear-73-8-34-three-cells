import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysF119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices274 : Binary73.F2E6.choices q274 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2],[2,2,2,0,2,0,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots274a : ∀ s : Fin 7, Binary73.E6T2.test q274 (Binary73.F2E6.pinned q274 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots274b : ∀ s : Fin 7, Binary73.E6T2.test q274 (Binary73.F2E6.pinned q274 [2,1,3,1,1,0,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots274c : ∀ s : Fin 7, Binary73.E6T2.test q274 (Binary73.F2E6.pinned q274 [2,2,2,0,2,0,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots274d : ∀ s : Fin 7, Binary73.E6T2.test q274 (Binary73.F2E6.pinned q274 [2,1,3,0,2,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices291 : Binary73.F2E6.choices q291 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots291a : ∀ s : Fin 7, Binary73.E6T2.test q291 (Binary73.F2E6.pinned q291 [2,2,2,2,2,2,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots291b : ∀ s : Fin 7, Binary73.E6T2.test q291 (Binary73.F2E6.pinned q291 [2,1,3,2,2,1,3]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots291c : ∀ s : Fin 7, Binary73.E6T2.test q291 (Binary73.F2E6.pinned q291 [2,2,2,1,3,1,3]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots291d : ∀ s : Fin 7, Binary73.E6T2.test q291 (Binary73.F2E6.pinned q291 [2,1,3,1,3,2,2]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices292 : Binary73.F2E6.choices q292 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2],[2,2,2,0,2,0,2],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots292a : ∀ s : Fin 7, Binary73.E6T2.test q292 (Binary73.F2E6.pinned q292 [2,2,2,1,1,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots292b : ∀ s : Fin 7, Binary73.E6T2.test q292 (Binary73.F2E6.pinned q292 [2,1,3,1,1,0,2]) s
    ((![(2,1,5),(0,0,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots292c : ∀ s : Fin 7, Binary73.E6T2.test q292 (Binary73.F2E6.pinned q292 [2,2,2,0,2,0,2]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots292d : ∀ s : Fin 7, Binary73.E6T2.test q292 (Binary73.F2E6.pinned q292 [2,1,3,0,2,1,1]) s
    ((![(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5),(0,0,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass36 (q : Binary73.F2E2.Key) (hq : q ∈ block36) : Pass q := by
  simp only [block36,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices274] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots274a s⟩
    · exact fun s => ⟨_,roots274b s⟩
    · exact fun s => ⟨_,roots274c s⟩
    · exact fun s => ⟨_,roots274d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices291] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots291a s⟩
    · exact fun s => ⟨_,roots291b s⟩
    · exact fun s => ⟨_,roots291c s⟩
    · exact fun s => ⟨_,roots291d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices292] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots292a s⟩
    · exact fun s => ⟨_,roots292b s⟩
    · exact fun s => ⟨_,roots292c s⟩
    · exact fun s => ⟨_,roots292d s⟩

#check Binary73.E6T2.choices274
#check Binary73.E6T2.roots274a
#check Binary73.E6T2.roots274b
#check Binary73.E6T2.roots274c
#check Binary73.E6T2.roots274d
#check Binary73.E6T2.choices291
#check Binary73.E6T2.roots291a
#check Binary73.E6T2.roots291b
#check Binary73.E6T2.roots291c
#check Binary73.E6T2.roots291d
#check Binary73.E6T2.choices292
#check Binary73.E6T2.roots292a
#check Binary73.E6T2.roots292b
#check Binary73.E6T2.roots292c
#check Binary73.E6T2.roots292d
#check Binary73.E6T2.pass36

#print axioms Binary73.E6T2.choices274
#print axioms Binary73.E6T2.roots274a
#print axioms Binary73.E6T2.roots274b
#print axioms Binary73.E6T2.roots274c
#print axioms Binary73.E6T2.roots274d
#print axioms Binary73.E6T2.choices291
#print axioms Binary73.E6T2.roots291a
#print axioms Binary73.E6T2.roots291b
#print axioms Binary73.E6T2.roots291c
#print axioms Binary73.E6T2.roots291d
#print axioms Binary73.E6T2.choices292
#print axioms Binary73.E6T2.roots292a
#print axioms Binary73.E6T2.roots292b
#print axioms Binary73.E6T2.roots292c
#print axioms Binary73.E6T2.roots292d
#print axioms Binary73.E6T2.pass36

end Binary73.E6T2
