import Binary73.E6Test119
import Binary73.F2Check101
import Binary73.F2Roots101
import Binary73.F2Pin103
import Binary73.E6KeysD119

namespace Binary73.E6T2
set_option maxHeartbeats 45000000
set_option maxRecDepth 65536
set_option backward.isDefEq.respectTransparency false

theorem choices252 : Binary73.F2E6.choices q252 = [[2,2,2,2,2,2,2],[2,1,3,1,3,2,2]] := by decide +kernel
theorem roots252a : ∀ s : Fin 7, Binary73.E6T2.test q252 (Binary73.F2E6.pinned q252 [2,2,2,2,2,2,2]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots252b : ∀ s : Fin 7, Binary73.E6T2.test q252 (Binary73.F2E6.pinned q252 [2,1,3,1,3,2,2]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices254 : Binary73.F2E6.choices q254 = [[2,2,2,1,1,1,1],[2,1,3,0,2,1,1]] := by decide +kernel
theorem roots254a : ∀ s : Fin 7, Binary73.E6T2.test q254 (Binary73.F2E6.pinned q254 [2,2,2,1,1,1,1]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots254b : ∀ s : Fin 7, Binary73.E6T2.test q254 (Binary73.F2E6.pinned q254 [2,1,3,0,2,1,1]) s
    ((![(2,8,1),(2,1,1),(2,1,5),(2,1,5),(2,1,1),(2,1,5),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices255 : Binary73.F2E6.choices q255 = [[2,2,2,2,2,2,2],[2,1,3,2,2,1,3]] := by decide +kernel
theorem roots255a : ∀ s : Fin 7, Binary73.E6T2.test q255 (Binary73.F2E6.pinned q255 [2,2,2,2,2,2,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots255b : ∀ s : Fin 7, Binary73.E6T2.test q255 (Binary73.F2E6.pinned q255 [2,1,3,2,2,1,3]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices256 : Binary73.F2E6.choices q256 = [[2,2,2,1,1,1,1],[2,1,3,1,1,0,2]] := by decide +kernel
theorem roots256a : ∀ s : Fin 7, Binary73.E6T2.test q256 (Binary73.F2E6.pinned q256 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots256b : ∀ s : Fin 7, Binary73.E6T2.test q256 (Binary73.F2E6.pinned q256 [2,1,3,1,1,0,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices265 : Binary73.F2E6.choices q265 = [[2,2,2,2,2,2,2],[3,1,2,2,3,1,2]] := by decide +kernel
theorem roots265a : ∀ s : Fin 7, Binary73.E6T2.test q265 (Binary73.F2E6.pinned q265 [2,2,2,2,2,2,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots265b : ∀ s : Fin 7, Binary73.E6T2.test q265 (Binary73.F2E6.pinned q265 [3,1,2,2,3,1,2]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem choices269 : Binary73.F2E6.choices q269 = [[2,2,2,1,1,1,1],[3,1,2,1,2,0,1]] := by decide +kernel
theorem roots269a : ∀ s : Fin 7, Binary73.E6T2.test q269 (Binary73.F2E6.pinned q269 [2,2,2,1,1,1,1]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel
theorem roots269b : ∀ s : Fin 7, Binary73.E6T2.test q269 (Binary73.F2E6.pinned q269 [3,1,2,1,2,0,1]) s
    ((![(2,1,3),(0,0,11),(3,0,1),(2,1,8),(2,1,8),(2,1,3),(2,1,1)] : Fin 7 → Binary73.E6T2.Route) s) = true := by decide +kernel

theorem pass23 (q : Binary73.F2E2.Key) (hq : q ∈ block23) : Pass q := by
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices252] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots252a s⟩
    · exact fun s => ⟨_,roots252b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices254] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots254a s⟩
    · exact fun s => ⟨_,roots254b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices255] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots255a s⟩
    · exact fun s => ⟨_,roots255b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices256] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots256a s⟩
    · exact fun s => ⟨_,roots256b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices265] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots265a s⟩
    · exact fun s => ⟨_,roots265b s⟩
  · refine Or.inr (Or.inr ?_)
    intro ns mem
    rw [choices269] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun s => ⟨_,roots269a s⟩
    · exact fun s => ⟨_,roots269b s⟩

#check Binary73.E6T2.choices252
#check Binary73.E6T2.roots252a
#check Binary73.E6T2.roots252b
#check Binary73.E6T2.choices254
#check Binary73.E6T2.roots254a
#check Binary73.E6T2.roots254b
#check Binary73.E6T2.choices255
#check Binary73.E6T2.roots255a
#check Binary73.E6T2.roots255b
#check Binary73.E6T2.choices256
#check Binary73.E6T2.roots256a
#check Binary73.E6T2.roots256b
#check Binary73.E6T2.choices265
#check Binary73.E6T2.roots265a
#check Binary73.E6T2.roots265b
#check Binary73.E6T2.choices269
#check Binary73.E6T2.roots269a
#check Binary73.E6T2.roots269b
#check Binary73.E6T2.pass23

#print axioms Binary73.E6T2.choices252
#print axioms Binary73.E6T2.roots252a
#print axioms Binary73.E6T2.roots252b
#print axioms Binary73.E6T2.choices254
#print axioms Binary73.E6T2.roots254a
#print axioms Binary73.E6T2.roots254b
#print axioms Binary73.E6T2.choices255
#print axioms Binary73.E6T2.roots255a
#print axioms Binary73.E6T2.roots255b
#print axioms Binary73.E6T2.choices256
#print axioms Binary73.E6T2.roots256a
#print axioms Binary73.E6T2.roots256b
#print axioms Binary73.E6T2.choices265
#print axioms Binary73.E6T2.roots265a
#print axioms Binary73.E6T2.roots265b
#print axioms Binary73.E6T2.choices269
#print axioms Binary73.E6T2.roots269a
#print axioms Binary73.E6T2.roots269b
#print axioms Binary73.E6T2.pass23

end Binary73.E6T2
