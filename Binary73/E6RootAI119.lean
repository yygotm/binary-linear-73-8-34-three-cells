import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysE119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices180 : Binary73.F2E6.choices q180 = [[2,1,1,2,2,1,1],[2,0,2,2,2,0,2],[2,1,1,1,3,0,2],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots180a : ∀ s : Fin 7, Binary73.E6T2.test q180 (Binary73.F2E6.pinned q180 [2,1,1,2,2,1,1]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots180b : ∀ s : Fin 7, Binary73.E6T2.test q180 (Binary73.F2E6.pinned q180 [2,0,2,2,2,0,2]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots180c : ∀ s : Fin 7, Binary73.E6T2.test q180 (Binary73.F2E6.pinned q180 [2,1,1,1,3,0,2]) s
    ((![(2,1,5),(0,0,5),(2,1,9),(2,1,9),(2,1,5),(2,1,9),(2,1,5)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots180d : ∀ s : Fin 7, Binary73.E6T2.test q180 (Binary73.F2E6.pinned q180 [2,0,2,1,3,1,1]) s
    ((![(0,0,9),(0,0,5),(0,0,9),(0,0,9),(0,0,9),(0,0,9),(0,0,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices181 : Binary73.F2E6.choices q181 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3],[2,2,2,1,3,1,3],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots181a : ∀ s : Fin 7, Binary73.E6T2.test q181 (Binary73.F2E6.pinned q181 [2,2,2,2,2,2,2]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots181b : ∀ s : Fin 7, Binary73.E6T2.test q181 (Binary73.F2E6.pinned q181 [2,1,3,2,2,1,3]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots181c : ∀ s : Fin 7, Binary73.E6T2.test q181 (Binary73.F2E6.pinned q181 [2,2,2,1,3,1,3]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots181d : ∀ s : Fin 7, Binary73.E6T2.test q181 (Binary73.F2E6.pinned q181 [2,1,3,1,3,2,2]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices182 : Binary73.F2E6.choices q182 = [[2,1,1,2,2,1,1],[2,0,2,2,2,0,2],[2,1,1,1,3,0,2],[2,0,2,1,3,1,1]] := by decide +kernel
theorem roots182a : ∀ s : Fin 7, Binary73.E6T2.test q182 (Binary73.F2E6.pinned q182 [2,1,1,2,2,1,1]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots182b : ∀ s : Fin 7, Binary73.E6T2.test q182 (Binary73.F2E6.pinned q182 [2,0,2,2,2,0,2]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots182c : ∀ s : Fin 7, Binary73.E6T2.test q182 (Binary73.F2E6.pinned q182 [2,1,1,1,3,0,2]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots182d : ∀ s : Fin 7, Binary73.E6T2.test q182 (Binary73.F2E6.pinned q182 [2,0,2,1,3,1,1]) s
    ((![(2,1,9),(0,0,9),(2,1,13),(2,1,9),(2,1,9),(2,1,9),(2,1,9)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass34 (q : Binary73.F2E2.Key) (hq : q ∈ block34) : Pass q := by
  simp only [block34,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices180] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots180a s⟩
    · exact fun s => ⟨_,roots180b s⟩
    · exact fun s => ⟨_,roots180c s⟩
    · exact fun s => ⟨_,roots180d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices181] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots181a s⟩
    · exact fun s => ⟨_,roots181b s⟩
    · exact fun s => ⟨_,roots181c s⟩
    · exact fun s => ⟨_,roots181d s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices182] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact fun s => ⟨_,roots182a s⟩
    · exact fun s => ⟨_,roots182b s⟩
    · exact fun s => ⟨_,roots182c s⟩
    · exact fun s => ⟨_,roots182d s⟩

#check Binary73.E6T2.choices180
#check Binary73.E6T2.roots180a
#check Binary73.E6T2.roots180b
#check Binary73.E6T2.roots180c
#check Binary73.E6T2.roots180d
#check Binary73.E6T2.choices181
#check Binary73.E6T2.roots181a
#check Binary73.E6T2.roots181b
#check Binary73.E6T2.roots181c
#check Binary73.E6T2.roots181d
#check Binary73.E6T2.choices182
#check Binary73.E6T2.roots182a
#check Binary73.E6T2.roots182b
#check Binary73.E6T2.roots182c
#check Binary73.E6T2.roots182d
#check Binary73.E6T2.pass34

#print axioms Binary73.E6T2.choices180
#print axioms Binary73.E6T2.roots180a
#print axioms Binary73.E6T2.roots180b
#print axioms Binary73.E6T2.roots180c
#print axioms Binary73.E6T2.roots180d
#print axioms Binary73.E6T2.choices181
#print axioms Binary73.E6T2.roots181a
#print axioms Binary73.E6T2.roots181b
#print axioms Binary73.E6T2.roots181c
#print axioms Binary73.E6T2.roots181d
#print axioms Binary73.E6T2.choices182
#print axioms Binary73.E6T2.roots182a
#print axioms Binary73.E6T2.roots182b
#print axioms Binary73.E6T2.roots182c
#print axioms Binary73.E6T2.roots182d
#print axioms Binary73.E6T2.pass34

end Binary73.E6T2
